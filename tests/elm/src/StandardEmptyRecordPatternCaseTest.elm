module StandardEmptyRecordPatternCaseTest exposing (main)

{-| A `case` branch with the record pattern `{}` matches a record.

The record pattern `{}` names no fields, so by rule s-atpat-record it matches every record: the
rule asks only that its type be a record type, and the fields named, none here, be among its fields. Here `case { a = 2 } of {} -> 1`.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-record>

-}

-- TAGS: elm-spec, s-atpat-record, d-atpat-record, d-mrule-match
-- CHECK: testValue: 1

import Html exposing (text)


testValue =
    case { a = 2 } of
        {} ->
            1


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
