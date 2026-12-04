module TypeMismatchTripleArityPatternTest exposing (..)

{-| A function whose parameter is a triple pattern, applied to a pair, is rejected with a TYPE MISMATCH
error.

Rule s-atpat-tuple gives `( a, b, c )` a 3-tuple type, which is not the type of the pair `( 1, 2 )`.

-}

-- TAGS: elm19-compile-error
-- TAGS: elm-spec, s-atpat-tuple, df:function-binding
-- COMPILE-ERROR: TYPE MISMATCH, triple pattern on a pair
-- CHECK: -- TYPE MISMATCH -

f ( a, b, c ) =
    a


testValue =
    f ( 1, 2 )
