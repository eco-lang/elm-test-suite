module StandardSingleNullaryCtorFunArgTest exposing (main)

{-| A function whose parameter is the constructor pattern of a one-constructor type accepts that value.

`type U = U` has one value, so the constructor pattern `U` (rule s-atpat-con) is exhaustive
and may be a parameter: `f U = 1`.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-con>

-}

-- TAGS: elm-spec, s-atpat-con, d-atpat-con, core-exhaustiveness, df:function-binding
-- CHECK: testValue: 1

import Html exposing (text)


type U
    = U


f U =
    1


testValue =
    f U


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
