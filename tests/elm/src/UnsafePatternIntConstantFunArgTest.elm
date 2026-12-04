module UnsafePatternIntConstantFunArgTest exposing (..)

{-| A function whose parameter is the constant pattern `0` is rejected with an UNSAFE PATTERN error.

Restriction core-exhaustiveness requires the pattern of a lambda, of a destructuring binding and of
each parameter of a function definition to cover every value of its type; no set of
constants covers `Int`, so `f 0 = 1` is rejected.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, core-exhaustiveness, s-atpat-scon, df:function-binding
-- COMPILE-ERROR: UNSAFE PATTERN, Int constant as a parameter
-- CHECK: -- UNSAFE PATTERN -

f 0 =
    1


testValue =
    f 0
