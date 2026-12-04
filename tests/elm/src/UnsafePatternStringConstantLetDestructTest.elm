module UnsafePatternStringConstantLetDestructTest exposing (..)

{-| A `let` that destructures with the constant pattern `"a"` is rejected with an UNSAFE PATTERN error.

Restriction core-exhaustiveness requires the pattern of a lambda, of a destructuring binding and of
each parameter of a function definition to cover every value of its type; no set of
constants covers `String`, so `let "a" = "a"` is rejected.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, core-exhaustiveness, s-atpat-scon, s-valbind-pat
-- COMPILE-ERROR: UNSAFE PATTERN, String constant in a let destructure
-- CHECK: -- UNSAFE PATTERN -

testValue =
    let
        "a" =
            "a"
    in
    1
