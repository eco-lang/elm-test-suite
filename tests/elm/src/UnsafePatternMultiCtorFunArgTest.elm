module UnsafePatternMultiCtorFunArgTest exposing (..)

{-| A function whose parameter is the pattern `(Just x)` is rejected with an UNSAFE PATTERN error.

Restriction core-exhaustiveness requires the pattern of a lambda, of a destructuring binding and of
each parameter of a function definition to cover every value of its type; `Just x`
does not cover `Nothing`, so `f (Just x) = x` is rejected.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, core-exhaustiveness, s-pat-con, df:function-binding
-- COMPILE-ERROR: UNSAFE PATTERN, Just as a parameter
-- CHECK: -- UNSAFE PATTERN -

f (Just x) =
    x


testValue =
    f (Just 1)
