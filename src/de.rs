use bumpalo::Bump;
use serde::de::{DeserializeSeed, Visitor};
use serde_json::value::RawValue;

use crate::value::Number;

/// A type that can be used as a [`DeserializeSeed`] to deserialize strings that are
/// either allocated into a [`Bump`] or reference the source data.
pub struct BumpStrSeed<'bump>(pub &'bump Bump);

impl<'de, 'bump: 'de> DeserializeSeed<'de> for BumpStrSeed<'bump> {
    type Value = DeOrBumpStr<'de, 'bump>;

    #[inline]
    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        deserializer.deserialize_str(StrVisitor(self.0))
    }
}

/// A string that references either the deserialized data or a bumpalo-allocated string.
///
/// String in JSON can reference directly the underlying data, unless they contain escaped characters,
/// in which case they require an allocation on deserialization
pub enum DeOrBumpStr<'de, 'bump: 'de> {
    /// Lifetime of the deserializer
    De(&'de str),
    /// Lifetime of the allocator
    Bump(&'bump str),
}

impl<'de, 'bump: 'de> DeOrBumpStr<'de, 'bump> {
    /// Returns a `&'bump str`, possibly allocating to extend its lifetime.
    pub fn to_bump(&self, bump: &'bump Bump) -> &'bump str {
        match self {
            DeOrBumpStr::De(de) => bump.alloc_str(de),
            DeOrBumpStr::Bump(bump) => bump,
        }
    }

    /// Returns a `&'de str`.
    ///
    /// This function never allocates because `'bump: 'de`.
    pub fn to_de(&self) -> &'de str {
        match self {
            DeOrBumpStr::De(de) => de,
            DeOrBumpStr::Bump(bump) => bump,
        }
    }
}

/// Trait to use to deserialize a raw value as a specific type known at compile-time.
///
/// If the raw value can be of any type, prefer using [`crate::value::Value`].
pub trait RawValueExt<'de> {
    /// If the [`RawValue`] is a string, returns it, otherwise returns the deserialization error.
    fn as_str<'a>(&self, bump: &'a Bump) -> Result<DeOrBumpStr<'de, 'a>, serde_json::Error>;
    /// If the [`RawValue`] is a number, returns it, otherwise returns the deserialization error.
    fn as_number(&self) -> Result<Number, serde_json::Error>;
    /// If the [`RawValue`] is a boolean, returns it, otherwise returns the deserialization error.
    fn as_bool(&self) -> Result<bool, serde_json::Error>;

    /// If the [`RawValue`] is null, returns `()`, otherwise returns the deserialization error.
    fn as_null(&self) -> Result<(), serde_json::Error>;

    /// If the [`RawValue`] is an array, calls `visitor` on each element of the array, otherwise returns the deserialization error.
    ///
    /// If `visitor` returns an error, **interrupts parsing**. If you need recoverable errors, use [`Self::visit_as_array`] and capture the error in the environment.
    fn try_visit_as_array<F>(&self, visitor: F) -> Result<(), serde_json::Error>
    where
        F: FnMut(Self) -> Result<(), serde_json::Error>,
        Self: Sized;

    /// If the [`RawValue`] is an array, calls `visitor` on each element of the array, otherwise returns the deserialization error.
    fn visit_as_array<F>(&self, mut visitor: F) -> Result<(), serde_json::Error>
    where
        F: FnMut(Self),
        Self: Sized,
    {
        self.try_visit_as_array(|v| {
            visitor(v);
            Ok(())
        })
    }

    /// If the [`RawValue`] is a map, calls `visitor` on each key, value pair of the map, otherwise returns the deserialization error.
    ///
    /// If `visitor` returns an error, **interrupts parsing**. If you need recoverable errors, use [`Self::visit_as_map`] and capture the error in the environment.
    fn try_visit_as_map<'a: 'de, F>(
        &self,
        bump: &'a Bump,
        visitor: F,
    ) -> Result<(), serde_json::Error>
    where
        F: FnMut(DeOrBumpStr<'de, 'a>, Self) -> Result<(), serde_json::Error>,
        Self: Sized;

    /// If the [`RawValue`] is a map, calls `visitor` on each key, value pair of the map, otherwise returns the deserialization error.
    fn visit_as_map<'a: 'de, F>(
        &self,
        bump: &'a Bump,
        mut visitor: F,
    ) -> Result<(), serde_json::Error>
    where
        F: FnMut(DeOrBumpStr<'de, 'a>, Self),
        Self: Sized,
    {
        self.try_visit_as_map(bump, |k, v| {
            visitor(k, v);
            Ok(())
        })
    }
}

impl<'de> RawValueExt<'de> for &'de RawValue {
    fn as_str<'a>(&self, bump: &'a Bump) -> Result<DeOrBumpStr<'de, 'a>, serde_json::Error> {
        serde::Deserializer::deserialize_str(*self, StrVisitor(bump))
    }

    fn as_number(&self) -> Result<Number, serde_json::Error> {
        serde::Deserializer::deserialize_any(*self, NumberVisitor)
    }

    fn as_bool(&self) -> Result<bool, serde_json::Error> {
        serde::Deserializer::deserialize_bool(*self, BoolVisitor)
    }

    fn as_null(&self) -> Result<(), serde_json::Error> {
        serde::Deserializer::deserialize_any(*self, NullVisitor)
    }

    fn try_visit_as_array<F>(&self, visitor: F) -> Result<(), serde_json::Error>
    where
        F: FnMut(&'de RawValue) -> Result<(), serde_json::Error>,
        Self: Sized,
    {
        serde::Deserializer::deserialize_seq(*self, ArrayVisitor(visitor)).flatten()
    }

    fn try_visit_as_map<'a: 'de, F>(
        &self,
        bump: &'a Bump,
        visitor: F,
    ) -> Result<(), serde_json::Error>
    where
        F: FnMut(DeOrBumpStr<'de, 'a>, &'de RawValue) -> Result<(), serde_json::Error>,
        Self: Sized,
    {
        serde::Deserializer::deserialize_map(*self, MapVisitor { bump, f: visitor }).flatten()
    }
}

struct MapVisitor<'a, F> {
    f: F,
    bump: &'a Bump,
}

impl<'de, 'a: 'de, F> Visitor<'de> for MapVisitor<'a, F>
where
    F: FnMut(DeOrBumpStr<'de, 'a>, &'de RawValue) -> Result<(), serde_json::Error>,
{
    type Value = Result<(), serde_json::Error>;

    fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(formatter, "a map")
    }

    fn visit_map<A>(mut self, mut map: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::MapAccess<'de>,
    {
        while let Some(key) = map.next_key_seed(BumpStrSeed(self.bump))? {
            let value = map.next_value()?;
            if let Err(err) = (self.f)(key, value) {
                return Ok(Err(err));
            }
        }
        Ok(Ok(()))
    }
}

struct ArrayVisitor<F>(F);

impl<'de, F> Visitor<'de> for ArrayVisitor<F>
where
    F: FnMut(&'de RawValue) -> Result<(), serde_json::Error>,
{
    type Value = Result<(), serde_json::Error>;

    fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(formatter, "an array")
    }

    fn visit_seq<A>(mut self, mut seq: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::SeqAccess<'de>,
    {
        while let Some(next) = seq.next_element()? {
            if let Err(err) = (self.0)(next) {
                return Ok(Err(err));
            }
        }
        Ok(Ok(()))
    }
}

struct StrVisitor<'a>(&'a Bump);

impl<'de, 'a: 'de> Visitor<'de> for StrVisitor<'a> {
    type Value = DeOrBumpStr<'de, 'a>;

    fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(formatter, "a string")
    }

    fn visit_str<E>(self, v: &str) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        Ok(DeOrBumpStr::Bump(self.0.alloc_str(v)))
    }

    fn visit_borrowed_str<E>(self, v: &'de str) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        Ok(DeOrBumpStr::De(v))
    }
}

struct NumberVisitor;

impl<'de> Visitor<'de> for NumberVisitor {
    type Value = Number;

    fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(formatter, "a finite number")
    }

    fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        Ok(Number::NegInt(v))
    }

    fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        Ok(Number::PosInt(v))
    }

    fn visit_f64<E>(self, v: f64) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        if v.is_finite() {
            Ok(Number::Finite(v))
        } else {
            Err(E::invalid_value(
                serde::de::Unexpected::Float(v),
                &"finite value" as &dyn serde::de::Expected,
            ))
        }
    }
}

struct BoolVisitor;
impl<'de> Visitor<'de> for BoolVisitor {
    type Value = bool;

    fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(formatter, "a boolean")
    }

    fn visit_bool<E>(self, v: bool) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        Ok(v)
    }
}

struct NullVisitor;
impl<'de> Visitor<'de> for NullVisitor {
    type Value = ();

    fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(formatter, "null")
    }

    fn visit_none<E>(self) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        Ok(())
    }

    fn visit_unit<E>(self) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        Ok(())
    }
}

/// Declares a module containing a struct that can host named fields deserialized from a [`RawValue`] that contains a map.
///
/// The resulting module contains:
///
/// - A `Value` type that can be obtained from a `&RawValue` that is a map with the appropriate required and optional fields
/// - A `Fields` type that contain the name of the fields as strings, such that it can be destructured for serialization.
/// - A `try_from_map(&RawValue, &Bump) -> Result<Value, serde_json::Error>` function that attempts to deserialize a raw value as a map.
/// - A `fields()` function that returns a populated instance of the field names.
/// - A `field_count() -> usize` function that returns the number of fields.
///
/// The fields in the `Value` struct are all deserialized as [`RawValue`] (or `Option<RawValue>` for optional fields) for further parsing.
///
/// ```rust
/// bumparaw_collections::make_struct!(
///     /// An object field
///     pub mod object_field {
///         required: {
///             weights: "weights",
///         }
///         optional: {
///             /// name of the index
///             index_uid: "indexUid",
///             target_facet: "targetFacet",
///             log_count: "logCount"
///         }
///     }
/// );
/// ```
///
#[macro_export]
macro_rules! make_struct {
    (
        $(#[$meta:meta])*
        $vis:vis mod $modname:ident {
        required: {
            $(
                $(#[$rmeta:meta])*
                $rfield:ident: $rname:literal
            ),*
            $(,)?
        }
        optional: {
            $(
                $(#[$ometa:meta])*
                $ofield:ident: $oname:literal
            ),*
            $(,)?
        }
    }) => {

        $(#[$meta])*
        $vis mod $modname {
            use bumpalo::Bump;

            use serde_json::value::RawValue;
            use serde_json::Error;

            /// A value deserialized from a map like `RawValue`
            #[derive(Debug, Clone, Copy)]
            pub struct Value<'a> {
                $(
                    $(#[$rmeta])*
                    pub(super) $rfield : &'a RawValue,
                )*
                $(
                    $(#[$ometa])*
                    pub(super) $ofield : Option<&'a RawValue>,
                )*
            }

            /// Meta information about the fields making up the structure
            pub struct Fields {
                $(
                    /// Field name
                    pub $rfield : &'static str,
                )*
                $(
                    /// Field name
                    pub $ofield : &'static str,
                )*
            }

            /// Meta information about the fields of this value
            pub fn fields() -> Fields {
                Fields {
                    $($rfield: $rname,)*
                    $($ofield: $oname,)*
                }
            }

            /// Number of fields of this value
            pub const fn field_count() -> usize {
                [
                    $($rname,)*
                    $($oname,)*
                ].len()
            }

            /// Deserialize the fields from `map`, visited as JSON object.
            pub fn try_from_map<'de, 'a: 'de>(map: &'de RawValue, bump: &'a bumpalo::Bump) -> Result<Value<'de>, Error> {
                $(let mut $rfield: Option<&RawValue> = None;)*
                $(let mut $ofield: Option<&RawValue> = None;)*
                $crate::de::RawValueExt::try_visit_as_map(&map, bump, |k, v| {
                    match k.to_de() {
                        $($rname => {
                            $rfield = Some(v);
                        })*
                        $($oname => {
                            $ofield = Some(v);
                        })*
                        field => {
                            return Err(<Error as serde::de::Error>::unknown_field(field, &[
                            $($rname,)*
                            $($oname,)*
                            ]));
                        }
                    }
                    Ok(())
                })?;
                $(let Some($rfield) = $rfield else {
                    return Err(<Error as serde::de::Error>::missing_field($rname));
                };)*
                Ok(Value {
                    $($rfield,)*
                    $($ofield,)*
                })
            }
        }
    };
}
