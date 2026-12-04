module StandardEmptyRecordPatternWiderRecordTest exposing (main)

{-| A function whose parameter is the record pattern `{}` accepts a record with fields.

The record pattern `{}` names no fields, so by rule s-atpat-record it matches every record: the
rule asks only that its type be a record type, and the fields named, none here, be among its fields. The record type may have fields besides those the pattern names, so `f {} = 1` applied to
`{ a = 2 }` is 1. (A type annotation `{}` would close the type; the pattern alone does not.)
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-record>

-}

-- TAGS: elm-spec, s-atpat-record, d-atpat-record, df:function-binding
-- CHECK: testValue: 1

import Html exposing (text)


f {} =
    1


testValue =
    f { a = 2 }


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
