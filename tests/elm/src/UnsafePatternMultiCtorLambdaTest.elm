module UnsafePatternMultiCtorLambdaTest exposing (..)

{-| A lambda whose parameter is the pattern `(Just x)` is rejected with an UNSAFE PATTERN error.

Restriction core-exhaustiveness requires the pattern of a lambda, of a destructuring binding and of
each parameter of a function definition to cover every value of its type; `Just x`
does not cover `Nothing`, so `\(Just x) -> x` is rejected.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, core-exhaustiveness, s-pat-con, s-exp-lambda
-- COMPILE-ERROR: UNSAFE PATTERN, Just in a lambda
-- CHECK: -- UNSAFE PATTERN -

testValue =
    (\(Just x) -> x) (Just 1)
