module TypeMismatchEmptyRecordPatternInTupleTest exposing (..)

{-| A function whose parameter is the pattern `( {}, x )`, applied to `( 5, "OK" )`, is rejected with
a TYPE MISMATCH error.

By rule s-atpat-record the pattern `{}` has a record type, and `5` is a number, so the program does
not elaborate. Elm 0.19.4 accepts it. Here the `{}` is nested in a tuple pattern.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, s-atpat-record, s-atpat-tuple, df:function-binding
-- COMPILE-ERROR: TYPE MISMATCH, empty record pattern nested in a tuple
-- CHECK: -- TYPE MISMATCH -

f ( {}, x ) =
    x


testValue =
    f ( 5, "OK" )
