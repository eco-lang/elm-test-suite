module UnsafePatternNilLetFunArgTest exposing (..)

{-| A `let` function whose parameter is the pattern `[]` is rejected with an UNSAFE PATTERN error.

Restriction core-exhaustiveness requires the pattern of a lambda, of a destructuring binding and of
each parameter of a function definition to cover every value of its type; `[]` does not
cover non-empty lists, so `let g [] = 0` is rejected.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, core-exhaustiveness, s-atpat-nil, df:function-binding
-- COMPILE-ERROR: UNSAFE PATTERN, empty list as a let function parameter
-- CHECK: -- UNSAFE PATTERN -

testValue =
    let
        g [] =
            0
    in
    g []
