module StandardTuplePatternLetFunArgTest exposing (main)

{-| A function defined in a `let` whose parameter is a pair pattern binds both components.

Rule s-atpat-tuple: `let g ( a, b ) = a + b in g ( 1, 2 )` is 3.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-tuple>

-}

-- TAGS: elm-spec, s-atpat-tuple, d-atpat-tuple, df:function-binding
-- CHECK: testValue: 3

import Html exposing (text)


testValue =
    let
        g ( a, b ) =
            a + b
    in
    g ( 1, 2 )


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
