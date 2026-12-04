module StandardUnitPatternFunArgTest exposing (main)

{-| A function whose parameter is the unit pattern `()` accepts `()`.

Rule s-atpat-unit gives `()` the unit type, which has one value, so the pattern is exhaustive and
may be a parameter: `f () = 1`.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-unit>

-}

-- TAGS: elm-spec, s-atpat-unit, d-atpat-unit, df:function-binding
-- CHECK: testValue: 1

import Html exposing (text)


f () =
    1


testValue =
    f ()


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
