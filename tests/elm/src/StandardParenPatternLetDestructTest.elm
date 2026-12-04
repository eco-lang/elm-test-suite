module StandardParenPatternLetDestructTest exposing (main)

{-| A `let` that destructures with a parenthesised variable pattern binds the variable.

Rule s-atpat-paren gives `( x )` the type and bindings of `x`: `let (x) = 1 in x + 1` is 2.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-paren>

-}

-- TAGS: elm-spec, s-atpat-paren, d-atpat-paren, s-valbind-pat, d-valbind-pat
-- CHECK: testValue: 2

import Html exposing (text)


testValue =
    let
        (x) =
            1
    in
    x + 1


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
