module StandardEmptyRecordPatternLetDestructTest exposing (main)

{-| A `let` that destructures a record with the pattern `{}` binds nothing and succeeds.

The record pattern `{}` names no fields, so by rule s-atpat-record it matches every record: the
rule asks only that its type be a record type, and the fields named, none here, be among its fields. Here `let {} = { a = 2 } in 1`.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-record>

-}

-- TAGS: elm-spec, s-atpat-record, d-atpat-record, s-valbind-pat, d-valbind-pat
-- CHECK: testValue: 1

import Html exposing (text)


testValue =
    let
        {} =
            { a = 2 }
    in
    1


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
