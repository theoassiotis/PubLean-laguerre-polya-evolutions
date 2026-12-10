# Corrections and mathematical qualifications

This document concerns
[arXiv:2611.08073v1](https://arxiv.org/abs/2611.08073v1),
5 November 2026. [CORRESPONDENCE.md](CORRESPONDENCE.md) records the exact
scope and the principal paper-to-Lean mapping.

## LP-01 · Printed error in the probability bound after equation (49)

On p. 17 immediately after (49), the printed `P(A ∩ B)=1` is replaced by
`P(A ∩ B)≤1`. The bound holds for every event in a probability space,
including the empty event. It gives the bounded backward martingale used
with arbitrary tests from the original past.

The positive argument is implemented in
[BackwardItoInput.lean](LaguerrePolyaEvolutions/BackwardItoInput.lean),
and the signed argument in
[SignedBackwardItoInput.lean](LaguerrePolyaEvolutions/SignedBackwardItoInput.lean).
This is a correction within the proof; the principal theorem statements are
unchanged.

## SPDE-01 · Printed normalization discrepancy in the companion source

The receiving paper's signed carrier uses the Gaussian exponent `−qz²/2`
in (3), consistently with its second-jet identity in (12). The supporting
[SPDE paper, arXiv:2605.06429v1](https://arxiv.org/abs/2605.06429v1),
prints coefficient one on the excess in its signed product on p. 2. With
that convention the second moment would be `γ²−g″(0)=2δ−Σy²`.
The formalisation uses the receiving paper's half-Gaussian carrier and proves
the necessary canonical-coordinate and SPDE transfers explicitly. The
implementation uses `E := LP (1/2)` in
[Statements.lean](LaguerrePolyaEvolutions/Statements.lean), `signed_jet` in
[CanonicalCoordinates.lean](LaguerrePolyaEvolutions/CanonicalCoordinates.lean),
and `huaPickrellEnhancedPathLimitInput_imported` in
[ImportedSPDEInputs.lean](LaguerrePolyaEvolutions/ImportedSPDEInputs.lean).
This agrees with the receiving paper and changes no principal statement.

## SPDE-02 · Printed parameter range discrepancy

The introduction to (13) of the supporting SPDE paper writes `ν∈ℝ₊`, while
its Theorem 1.6 and the included native-law construction cover every real
`ν`. The receiving theorem retains every real `θ=−ν`. The condition `ν>−1`
for the equilibrium discussion is a separate restriction and is not a
hypothesis of the principal existence and uniqueness result.
`riderValkoEnhancedPathLimitInput_imported` in
[ImportedSPDEInputs.lean](LaguerrePolyaEvolutions/ImportedSPDEInputs.lean)
supplies this full range.

## LP-03 · Alternative moment proof

Lemma 2.4, equation (28), is proved for every real exponent at least one on
each original initial event with the stated finite initial moment. The proof
in [SignedHigherMomentEstimate.lean](LaguerrePolyaEvolutions/SignedHigherMomentEstimate.lean),
`signedWeakSolution_higherMoment_bound`, applies the smooth size power
`(1+R)^(m/2)` and the continuous L² maximal estimate. This gives the same
supremum bound as the printed BDG argument and changes no conclusion.

## LP-04 · Limitations of formalised scope

No principal conclusion requires a mathematical correction or an additional
unproved premise. Some contextual results and stronger auxiliary interfaces
are outside the checked scope, including the generic version of Proposition
3.5 and the tilted mixed signed law's Markov restart. Their precise limits
are listed in [CORRESPONDENCE.md](CORRESPONDENCE.md).
