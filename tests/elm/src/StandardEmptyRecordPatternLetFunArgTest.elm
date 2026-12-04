module StandardEmptyRecordPatternLetFunArgTest exposing (main)

{-| A function defined in a `let` whose parameter is the record pattern `{}` accepts a record.

The record pattern `{}` names no fields, so by rule s-atpat-record it matches every record: the
rule asks only that its type be a record type, and the fields named, none here, be among its fields. Here `let g {} = 1 in g { a = 2 }`.
<https://elm-test-suite.netlify.app/standard/rules/s-atpat-record>

-}

-- TAGS: elm-spec, s-atpat-record, d-atpat-record, df:function-binding
-- CHECK: testValue: 1

import Html exposing (text)


testValue =
    let
        g {} =
            1
    in
    g { a = 2 }


main =
    let
        _ =
            Debug.log "testValue" testValue
    in
    text "done"
