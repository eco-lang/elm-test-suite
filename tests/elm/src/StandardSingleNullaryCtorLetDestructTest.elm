module StandardSingleNullaryCtorLetDestructTest exposing (main)

{-| A `let` that destructures with the constructor pattern of a one-constructor type succeeds.

`type U = U` has one value, so the constructor pattern `U` (rule s-atpat-con) is exhaustive
as a destructuring binding: `let U = U in 1`.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-con>

-}

-- TAGS: elm-spec, s-atpat-con, d-atpat-con, core-exhaustiveness, s-valbind-pat, d-valbind-pat
-- CHECK: testValue: 1

import Html exposing (text)


type U
    = U


testValue =
    let
        U =
            U
    in
    1


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
