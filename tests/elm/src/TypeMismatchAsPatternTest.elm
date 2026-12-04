module TypeMismatchAsPatternTest exposing (..)

{-| A layered pattern whose variable is used at a type other than the matched value is rejected with a
TYPE MISMATCH error.

Rule s-pat-as gives the variable after `as` the type of the whole pattern, here a pair, so
`f (( a, b ) as p) = p + 1` does not elaborate.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, s-pat-as, df:function-binding
-- COMPILE-ERROR: TYPE MISMATCH, as variable used at another type
-- CHECK: -- TYPE MISMATCH -

f (( a, b ) as p) =
    p + 1


testValue =
    f ( 1, 2 )
