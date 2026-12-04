module TypeMismatchRecordPatternUnannotatedTest exposing (..)

{-| A function whose parameter is the record pattern `{ a }`, applied to `5`, with no annotation, is
rejected with a TYPE MISMATCH error.

By rule s-atpat-record the pattern `{ a }` has a record type with a field `a`, and `5` is a number.
Unlike TypeMismatchRecordPatternTest, no annotation states the parameter type.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, s-atpat-record, s-patrow, df:function-binding
-- COMPILE-ERROR: TYPE MISMATCH, record pattern on a number, unannotated
-- CHECK: -- TYPE MISMATCH -

f { a } =
    a


testValue =
    f 5
