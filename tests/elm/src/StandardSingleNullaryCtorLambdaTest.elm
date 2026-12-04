module StandardSingleNullaryCtorLambdaTest exposing (main)

{-| A lambda whose parameter is the constructor pattern of a one-constructor type accepts that value.

`type U = U` has one value, so the constructor pattern `U` (rule s-atpat-con) is exhaustive:
`(\U -> 1) U`.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-con>

-}

-- TAGS: elm-spec, s-atpat-con, d-atpat-con, core-exhaustiveness, s-exp-lambda, d-exp-lambda
-- CHECK: testValue: 1

import Html exposing (text)


type U
    = U


testValue =
    (\U -> 1) U


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
