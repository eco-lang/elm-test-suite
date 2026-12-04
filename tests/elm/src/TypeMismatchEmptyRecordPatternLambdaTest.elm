module TypeMismatchEmptyRecordPatternLambdaTest exposing (..)

{-| A lambda whose parameter is the record pattern `{}`, applied to `5`, is rejected with a
TYPE MISMATCH error.

By rule s-atpat-record the pattern `{}` has a record type, and `5` is a number, so the program does
not elaborate. Elm 0.19.4 accepts it. Here `(\{} -> "OK") 5`.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, s-atpat-record, s-exp-lambda
-- COMPILE-ERROR: TYPE MISMATCH, empty record pattern on a number in a lambda
-- CHECK: -- TYPE MISMATCH -

testValue =
    (\{} -> "OK") 5
