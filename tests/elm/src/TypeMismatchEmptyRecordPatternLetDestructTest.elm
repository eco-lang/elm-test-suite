module TypeMismatchEmptyRecordPatternLetDestructTest exposing (..)

{-| A `let` that destructures `5` with the record pattern `{}` is rejected with a TYPE MISMATCH
error.

By rule s-atpat-record the pattern `{}` has a record type, and `5` is a number, so the program does
not elaborate. Elm 0.19.4 accepts it. Here `let {} = 5 in "OK"`.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, s-atpat-record, s-valbind-pat
-- COMPILE-ERROR: TYPE MISMATCH, empty record pattern on a number in a let destructure
-- CHECK: -- TYPE MISMATCH -

testValue =
    let
        {} =
            5
    in
    "OK"
