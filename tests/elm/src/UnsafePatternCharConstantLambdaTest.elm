module UnsafePatternCharConstantLambdaTest exposing (..)

{-| A lambda whose parameter is the constant pattern `'a'` is rejected with an UNSAFE PATTERN error.

Restriction core-exhaustiveness requires the pattern of a lambda, of a destructuring binding and of
each parameter of a function definition to cover every value of its type; no set of
constants covers `Char`, so `\'a' -> 1` is rejected.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, core-exhaustiveness, s-atpat-scon, s-exp-lambda
-- COMPILE-ERROR: UNSAFE PATTERN, Char constant in a lambda
-- CHECK: -- UNSAFE PATTERN -

testValue =
    (\'a' -> 1) 'a'
