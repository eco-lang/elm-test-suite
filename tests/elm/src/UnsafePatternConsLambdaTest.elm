module UnsafePatternConsLambdaTest exposing (..)

{-| A lambda whose parameter is the pattern `(h :: _)` is rejected with an UNSAFE PATTERN error.

Restriction core-exhaustiveness requires the pattern of a lambda, of a destructuring binding and of
each parameter of a function definition to cover every value of its type; `h :: _`
does not cover the empty list, so `\(h :: _) -> h` is rejected.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, core-exhaustiveness, s-pat-cons, s-exp-lambda
-- COMPILE-ERROR: UNSAFE PATTERN, cons pattern in a lambda
-- CHECK: -- UNSAFE PATTERN -

testValue =
    (\(h :: _) -> h) [ 1 ]
