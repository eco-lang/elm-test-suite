module StandardSingleNullaryCtorCaseTest exposing (main)

{-| A `case` whose only branch is the constructor of a one-constructor type is exhaustive.

`type U = U` has one value, so the constructor pattern `U` (rule s-atpat-con) is exhaustive:
`case U of U -> 1`.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-con>

-}

-- TAGS: elm-spec, s-atpat-con, d-atpat-con, core-exhaustiveness, d-mrule-match
-- CHECK: testValue: 1

import Html exposing (text)


type U
    = U


testValue =
    case U of
        U ->
            1


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
