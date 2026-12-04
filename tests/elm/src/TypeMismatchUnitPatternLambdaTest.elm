module TypeMismatchUnitPatternLambdaTest exposing (..)

{-| A lambda whose parameter is the unit pattern `()`, applied to `5`, is rejected with a TYPE MISMATCH
error.

Rule s-atpat-unit gives `()` the unit type, and `5` is a number: `(\() -> 1) 5`.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, s-atpat-unit, s-exp-lambda
-- COMPILE-ERROR: TYPE MISMATCH, unit pattern in a lambda on a number
-- CHECK: -- TYPE MISMATCH -

testValue =
    (\() -> 1) 5
