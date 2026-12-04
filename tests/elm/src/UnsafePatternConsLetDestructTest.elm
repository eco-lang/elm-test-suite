module UnsafePatternConsLetDestructTest exposing (..)

{-| A `let` that destructures with the pattern `(h :: _)` is rejected with an UNSAFE PATTERN error.

Restriction core-exhaustiveness requires the pattern of a lambda, of a destructuring binding and of
each parameter of a function definition to cover every value of its type; `h :: _`
does not cover the empty list, so `let (h :: _) = [ 1 ]` is rejected.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, core-exhaustiveness, s-pat-cons, s-valbind-pat
-- COMPILE-ERROR: UNSAFE PATTERN, cons pattern in a let destructure
-- CHECK: -- UNSAFE PATTERN -

testValue =
    let
        (h :: _) =
            [ 1 ]
    in
    h
