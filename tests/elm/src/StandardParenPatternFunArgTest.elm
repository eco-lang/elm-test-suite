module StandardParenPatternFunArgTest exposing (main)

{-| A function whose parameter is a parenthesised variable pattern binds the variable.

Rule s-atpat-paren gives `( x )` the type and bindings of `x`: `f (x) = x + 1` applied to 1 is 2.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-paren>

-}

-- TAGS: elm-spec, s-atpat-paren, d-atpat-paren, df:function-binding
-- CHECK: testValue: 2

import Html exposing (text)


f (x) =
    x + 1


testValue =
    f 1


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
