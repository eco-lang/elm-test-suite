module TypeMismatchEmptyRecordTypeWiderRecordTest exposing (..)

{-| A function annotated `{} -> Int`, applied to `{ a = 2 }`, is rejected with a TYPE MISMATCH error.

The type `{}` is the closed record type with no fields (rule s-ty-record), so a record with the field
`a` is not of that type, though the pattern `{}` alone would accept it
(StandardEmptyRecordPatternWiderRecordTest).

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, s-ty-record, s-atpat-record, s-valbind-var
-- COMPILE-ERROR: TYPE MISMATCH, closed empty record type against a wider record
-- CHECK: -- TYPE MISMATCH -

f : {} -> Int
f {} =
    1


testValue =
    f { a = 2 }
