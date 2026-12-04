module StandardUnitPatternLetFunArgTest exposing (main)

{-| A function defined in a `let` whose parameter is the unit pattern `()` accepts `()`.

Rule s-atpat-unit gives `()` the unit type, which has one value: `let g () = 1 in g ()`.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-unit>

-}

-- TAGS: elm-spec, s-atpat-unit, d-atpat-unit, df:function-binding
-- CHECK: testValue: 1

import Html exposing (text)


testValue =
    let
        g () =
            1
    in
    g ()


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
