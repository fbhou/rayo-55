#pragma once

// Sparse proof language. A stream consists of one broad conclusion, an
// ordinal cut with all its pieces, or two distinct satisfying inputs.
namespace cert {
enum Kind : unsigned {
    // Headers
    FailsEverywhere=101, HoldsEverywhere, TailAndPoints, TwoExamples,
    FiniteOrdinals, Hereditary, WithSingletonOne,
    // Proof of an existential conjunction
    MinimalElement, LimitSet, UpperSet, Tuple,
    // Refutation, after assuming witnesses for the conjunction
    Clash, ByChild, FiniteChoice, TwoRanks, Implication,
    SplitEquality, SplitMember, SplitEmpty
};
}
