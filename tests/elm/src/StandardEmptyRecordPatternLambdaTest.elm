module StandardEmptyRecordPatternLambdaTest exposing (main)

{-| A lambda whose parameter is the record pattern `{}` accepts a record.

The record pattern `{}` names no fields, so by rule s-atpat-record it matches every record: the
rule asks only that its type be a record type, and the fields named, none here, be among its fields. Here `(\{} -> 1) {}`.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-record>

-}

-- TAGS: elm-spec, s-atpat-record, d-atpat-record, s-exp-lambda, d-exp-lambda
-- CHECK: testValue: 1

import Html exposing (text)


testValue =
    (\{} -> 1) {}


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
