module UnsafePatternNilFunArgTest exposing (..)

{-| A function whose parameter is the pattern `[]` is rejected with an UNSAFE PATTERN error.

Restriction core-exhaustiveness requires the pattern of a lambda, of a destructuring binding and of
each parameter of a function definition to cover every value of its type; `[]` does not
cover non-empty lists, so `f [] = 0` is rejected.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, core-exhaustiveness, s-atpat-nil, df:function-binding
-- COMPILE-ERROR: UNSAFE PATTERN, empty list as a parameter
-- CHECK: -- UNSAFE PATTERN -

f [] =
    0


testValue =
    f []
