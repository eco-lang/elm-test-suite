module TypeMismatchCharConstantPatternTest exposing (..)

{-| A `case` on a `String` with the pattern `'a'` is rejected with a TYPE MISMATCH error.

Rule s-atpat-scon gives the pattern `'a'` the type `Char`, which is not the `String` of the scrutinee.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, s-atpat-scon, s-exp-case
-- COMPILE-ERROR: TYPE MISMATCH, Char pattern on a String
-- CHECK: -- TYPE MISMATCH -

testValue =
    case "s" of
        'a' ->
            1

        _ ->
            0
