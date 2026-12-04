module TypeMismatchEmptyRecordPatternLetFunArgTest exposing (..)

{-| A `let` function whose parameter is the record pattern `{}`, applied to `5`, is rejected with a
TYPE MISMATCH error.

By rule s-atpat-record the pattern `{}` has a record type, and `5` is a number, so the program does
not elaborate. Elm 0.19.4 accepts it. Here `let g {} = "OK" in g 5`.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, s-atpat-record, df:function-binding
-- COMPILE-ERROR: TYPE MISMATCH, empty record pattern on a number in a let
-- CHECK: -- TYPE MISMATCH -

testValue =
    let
        g {} =
            "OK"
    in
    g 5
