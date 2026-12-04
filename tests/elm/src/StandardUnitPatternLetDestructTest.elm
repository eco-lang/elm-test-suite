module StandardUnitPatternLetDestructTest exposing (main)

{-| A `let` that destructures `()` with the unit pattern succeeds.

Rule s-atpat-unit gives `()` the unit type, so `let () = () in 1` is an exhaustive destructuring
binding.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-unit>

-}

-- TAGS: elm-spec, s-atpat-unit, d-atpat-unit, s-valbind-pat, d-valbind-pat
-- CHECK: testValue: 1

import Html exposing (text)


testValue =
    let
        () =
            ()
    in
    1


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
