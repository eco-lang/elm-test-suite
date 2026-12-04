module UnsafePatternListLiteralFunArgTest exposing (..)

{-| A function whose parameter is the list pattern `[ a ]` is rejected with an UNSAFE PATTERN error.

Restriction core-exhaustiveness requires the pattern of a lambda, of a destructuring binding and of
each parameter of a function definition to cover every value of its type; `[ a ]`, the
derived form of `(a :: [])`, covers only one-element lists, so `f [ a ] = a` is rejected.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, core-exhaustiveness, df:list-pattern, s-pat-cons, s-atpat-nil, df:function-binding
-- COMPILE-ERROR: UNSAFE PATTERN, list pattern as a parameter
-- CHECK: -- UNSAFE PATTERN -

f [ a ] =
    a


testValue =
    f [ 1 ]
