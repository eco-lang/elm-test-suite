module StandardAsPatternLambdaTest exposing (main)

{-| A lambda whose parameter is a layered pattern binds both the parts and the whole.

Rule s-pat-as binds the variable after `as` to the whole value the pattern matches:
`(\(( a, b ) as p) -> a + b + Tuple.first p) ( 1, 2 )` is 4.
<https://elm-test-suite.netlify.app/standard/rules/s-pat-as>

-}

-- TAGS: elm-spec, s-pat-as, d-pat-as, s-exp-lambda, d-exp-lambda
-- CHECK: testValue: 4

import Html exposing (text)


testValue =
    (\(( a, b ) as p) -> a + b + Tuple.first p) ( 1, 2 )


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
