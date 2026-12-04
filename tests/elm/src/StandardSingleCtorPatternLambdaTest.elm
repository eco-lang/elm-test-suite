module StandardSingleCtorPatternLambdaTest exposing (main)

{-| A lambda whose parameter is a constructed pattern of a one-constructor type binds its argument.

Rule s-pat-con; `type Box = Box Int` has one constructor, so `\(Box x) -> x` is exhaustive:
`(\(Box x) -> x) (Box 7)` is 7.
<https://elm-test-suite.netlify.app/standard/rules/s-pat-con>

-}

-- TAGS: elm-spec, s-pat-con, d-pat-con, core-exhaustiveness, s-exp-lambda, d-exp-lambda
-- CHECK: testValue: 7

import Html exposing (text)


type Box
    = Box Int


testValue =
    (\(Box x) -> x) (Box 7)


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
