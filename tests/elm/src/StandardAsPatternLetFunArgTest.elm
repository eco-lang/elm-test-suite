module StandardAsPatternLetFunArgTest exposing (main)

{-| A function defined in a `let` whose parameter is a layered pattern binds both the parts and the whole.

Rule s-pat-as binds the variable after `as` to the whole value the pattern matches:
`let g (( a, b ) as p) = a + b + Tuple.second p in g ( 1, 2 )` is 5.
<https://elm-test-suite.netlify.app/standard/rules/s-pat-as>

-}

-- TAGS: elm-spec, s-pat-as, d-pat-as, df:function-binding
-- CHECK: testValue: 5

import Html exposing (text)


testValue =
    let
        g (( a, b ) as p) =
            a + b + Tuple.second p
    in
    g ( 1, 2 )


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
