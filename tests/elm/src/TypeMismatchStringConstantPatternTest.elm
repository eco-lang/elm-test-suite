module TypeMismatchStringConstantPatternTest exposing (..)

{-| A `case` on an `Int` with the pattern `"a"` is rejected with a TYPE MISMATCH error.

Rule s-atpat-scon gives the pattern `"a"` the type `String`, which is not the `Int` of the scrutinee.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, s-atpat-scon, s-exp-case
-- COMPILE-ERROR: TYPE MISMATCH, String pattern on an Int
-- CHECK: -- TYPE MISMATCH -

testValue =
    case 1 of
        "a" ->
            1

        _ ->
            0
