module StandardSingleNullaryCtorLetFunArgTest exposing (main)

{-| A function defined in a `let` whose parameter is the constructor pattern of a one-constructor type
accepts that value.

`type U = U` has one value, so the constructor pattern `U` (rule s-atpat-con) is exhaustive:
`let g U = 1 in g U`.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-con>

-}

-- TAGS: elm-spec, s-atpat-con, d-atpat-con, core-exhaustiveness, df:function-binding
-- CHECK: testValue: 1

import Html exposing (text)


type U
    = U


testValue =
    let
        g U =
            1
    in
    g U


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
