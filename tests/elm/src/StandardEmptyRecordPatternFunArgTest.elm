module StandardEmptyRecordPatternFunArgTest exposing (main)

{-| A function whose parameter is the record pattern `{}` accepts the empty record.

The record pattern `{}` names no fields, so by rule s-atpat-record it matches every record: the
rule asks only that its type be a record type, and the fields named, none here, be among its fields. Here `f {} = 1` is applied to `{}`.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-record>

-}

-- TAGS: elm-spec, s-atpat-record, d-atpat-record, df:function-binding
-- CHECK: testValue: 1

import Html exposing (text)


f {} =
    1


testValue =
    f {}


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
