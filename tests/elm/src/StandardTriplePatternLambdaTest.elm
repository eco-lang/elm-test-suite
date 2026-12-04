module StandardTriplePatternLambdaTest exposing (main)

{-| A lambda whose parameter is a triple pattern binds all three components.

Rule s-atpat-tuple with k = 3: `(\( a, b, c ) -> a + b + c) ( 1, 2, 3 )` is 6.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-tuple>

-}

-- TAGS: elm-spec, s-atpat-tuple, d-atpat-tuple, s-exp-lambda, d-exp-lambda
-- CHECK: testValue: 6

import Html exposing (text)


testValue =
    (\( a, b, c ) -> a + b + c) ( 1, 2, 3 )


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
