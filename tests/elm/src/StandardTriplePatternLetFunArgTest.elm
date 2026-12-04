module StandardTriplePatternLetFunArgTest exposing (main)

{-| A function defined in a `let` whose parameter is a triple pattern binds all three components.

Rule s-atpat-tuple with k = 3: `let g ( a, b, c ) = a + b + c in g ( 1, 2, 3 )` is 6.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-tuple>

-}

-- TAGS: elm-spec, s-atpat-tuple, d-atpat-tuple, df:function-binding
-- CHECK: testValue: 6

import Html exposing (text)


testValue =
    let
        g ( a, b, c ) =
            a + b + c
    in
    g ( 1, 2, 3 )


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
