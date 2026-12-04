module UnsafePatternMultiCtorNullaryLetDestructTest exposing (..)

{-| A `let` that destructures with the pattern `Nothing` is rejected with an UNSAFE PATTERN error.

Restriction core-exhaustiveness requires the pattern of a lambda, of a destructuring binding and of
each parameter of a function definition to cover every value of its type; `Nothing`
does not cover `Just`, so `let Nothing = m` is rejected.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, core-exhaustiveness, s-atpat-con, s-valbind-pat
-- COMPILE-ERROR: UNSAFE PATTERN, Nothing in a let destructure
-- CHECK: -- UNSAFE PATTERN -

m : Maybe Int
m =
    Nothing


testValue =
    let
        Nothing =
            m
    in
    1
