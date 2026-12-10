# Paper-to-Lean correspondence

Source: [arXiv:2611.08073v1](https://arxiv.org/abs/2611.08073v1),
5 November 2026. Page and equation numbers refer to this version.

| Paper result | Lean declaration | Mathematical content |
|---|---|---|
| Theorem 1.2, Definition 1.1, (2)–(8) | `LaguerrePolyaEvolutions.theorem1_2_proved` | Existence and uniqueness of the entire continuous path law from each deterministic positive or signed state, in all three parameter regimes. |
| Corollary 1.4, (10) | `LaguerrePolyaEvolutions.corollary1_4_proved` | Simultaneous positive zeros with analytic multiplicity and the negative-log path law of the Definition 1.3 ensemble. |
| Definition 1.3, (9), existence of its reference law | `LaguerrePolyaEvolutions.ahnEnsembleExists_proved` | Identity-start finite matrix samplers converge on every finite prefix and compact positive time window to one countable continuous line law. |

Their exact types are the propositions `theorem1_2`, `corollary1_4` and
`ahnEnsembleExists` in
[Statements.lean](LaguerrePolyaEvolutions/Statements.lean).
The Comparator restates them as `PaperComparator.theorem1_2`,
`PaperComparator.corollary1_4` and `PaperComparator.ahnEnsembleExists`.

## Carriers, equations and path laws

`EPlus` is the positive entire-function carrier, with nonnegative summable
antitone coordinates `x` and total mass `γ ≥ Σx`. Its excess is
`d = γ − Σx`. `E` is the signed carrier with positive and negative magnitude
lists, total square mass `δ`, and `q = δ − Σy² ≥ 0`. The signed canonical
product has exponential factor `exp(−γz − qz²/2)`. The interleaved lists use
zero-based indices `2j,2j+1`, corresponding to the paper's `2j−1,2j`.
Repeated roots, zero padding, pure exponential and pure Gaussian states are
included. The carriers are Polish subspaces of complex entire functions with
the compact-open topology.

The positive drift is `θzg′/2 − z²g″/2 − κzg/2`, with `κ=0` for GL and
`κ=1` for Rider–Valkó, where `θ=−ν`. The signed drift is
`−(2bz+z²)g − 2azg′ − z²g″`. The signed bracket density is `QHP=2Q`.
The removable diagonal is `Q(g,z,z)=z²((g′(z))²−g(z)g″(z))`.
The bracket is complex bilinear.

`WeakSolution` uses a single original filtration for all evaluations and
compensated products. This filtration is right continuous and contains
subsets of ambient null sets at time zero. Subtracting the integrated bracket
density from each product of residuals gives a complex local martingale.
The continuous finite-variation compensator characterizes the usual bracket;
there is no separate assertion comparing it to another quadratic-variation
construction.

`Path S=C(ℝ≥0,S)` has compact-open topology. Existence and uniqueness are for
Borel probability laws on this whole path space. A realisation has its stated
deterministic start almost surely. Competing realisations may use different
probability spaces and filtrations. The positive branch covers every real
`θ` at both allowed values of `κ`; the signed branch covers every real `a,b`.
There is no unresolved literature premise in `theorem1_2_proved`.

## Ahn normalization and zeros

At physical rank `N=n+1`, the finite matrix starts at identity and satisfies
the right-multiplicative Itô equation `dY=Y dB`. Each entry has independent
standard real and imaginary Brownian drivers. The sorted positive squared
singular values at unscaled time `t/4` produce the curves

```text
log(σᵢ(Y(t/4))²) − Nt/2 − log N.
```

The square, time change and rank normalization are each applied once.
`IsAhnEnsembleLaw` requires weak convergence of every nonempty finite prefix
in continuous path space on every `[ε,T]` with `0<ε<T`. All window laws are
restrictions of one probability measure on continuous countable line paths
on `(0,∞)`.

Corollary 1.4 applies to every GL weak solution with `θ=κ=0` and almost-sure
start `exp(−z)`, and to every law satisfying `IsAhnEnsembleLaw`. That premise
identifies the printed reference object; `ahnEnsembleExists_proved` supplies
a witness. The limiting law is also determined uniquely by these window
limits. The zero and negative-log maps are measurable. On one full-measure
event, for every positive time the zeros form an infinite nondecreasing
positive sequence, each fiber has the analytic multiplicity, and the
coordinatewise negative-log paths have the exact reference law.

## Proof structure and supporting results

The companion source supplies the finite particle and matrix laws and the
three enhanced path limits. Canonical-coordinate homeomorphisms transfer the
limits to entire-function paths. Right continuation and null augmentation
supply weak realisations on usual filtrations. These are proved inputs to
the principal exports, rather than added hypotheses.

Reciprocal-probe duality is proved for the positive and signed finite chambers.
The mixed signed construction uses killed determinant laws, the Vandermonde
normalization and a global Doob law. Its SDE, terminal density, simultaneous
chamber support and exit exhaustion are checked. Duality is tested against
the original past. Repeated arguments and the measure-determining rational
probe products give the original-filtration Markov property and uniqueness
of the whole path law, including the supporting equal-initial-law conclusions
for arbitrary initial distributions.

The supporting signed moment estimate covers every real exponent `m≥1` on
finite horizons, for events in the original initial σ-field with finite
initial moment. It is in
[SignedHigherMomentEstimate.lean](LaguerrePolyaEvolutions/SignedHigherMomentEstimate.lean).
No initial moment assumption enters the principal uniqueness theorem.
Identity-start joint limits, all-positive-time coordinate positivity and
log-window convergence establish the Ahn law and the zero-path comparison.

[CORRECTIONS.md](CORRECTIONS.md) gives the proof-local correction after (49)
and distinguishes the receiving normalization from the companion paper.

## Coverage limits

The three principal exports are the Comparator endpoints. Supporting lemmas
enter their proof dependencies without separate Comparator targets.

- Proposition 3.3 and the positive and signed applications of Proposition 3.5
  are proved. The fully abstract form of Proposition 3.5 for any Polish space
  and separating class has narrower coverage: generic measure-determination
  and measurable-inverse ingredients are proved, while the conditional-kernel
  assembly uses the actual positive and signed probe families.
- Lemma 3.2 has the mixed signed global SDE law, terminal density, support and
  exit exhaustion. A restart or transition semigroup for that tilted mixed
  law is outside the proved interface. The independent geometric Brownian
  reference restart is a different result.
- The signed covariance factorization and analytic pole removal are proved.
  The full cylindrical Brownian representation on an enlarged filtered space,
  and general off-axis stochastic-integral representations, are outside the
  principal scope.
- Remark 3.4 has the reciprocal case and finite products. Its arbitrary-`C²`
  stochastic composition formula, inverse-square example and scalar ODE
  classification are outside the checked statements.
- The positive boundary intertwining is used in entrance positivity. The full
  orbital-transform comparison and reconstruction of intertwinings in §3.5
  have no receiving theorem.
- Motivating particle-law nonuniqueness, rigid-path and product-universality
  claims, equilibrium context and proposed rates in §1.4, Ahn's Brownian Gibbs
  resampling, and broader universality claims are outside these three results.

## Trusted definitions

The challenge imports the statement definitions, which import
`GLNSpde.Draft.MatrixModel` and Mathlib's analytic-order and set-cardinality
interfaces. These provide the actual carriers, finite matrix model,
filtration, sorted spectrum and convergence conventions. The challenge does
not import the receiving proof modules. Its three intentional proof holes
are discharged by the solution module. Definition-side imports are trusted
for the comparison; mathematical correspondence depends on the concrete
conventions documented above.

## Supporting declaration map

All names below are in the `LaguerrePolyaEvolutions` namespace.

| Paper location | Exact declarations | Scope |
|---|---|---|
| (2), (3), (11)–(13) | `positive_eval`, `signed_eval`, `positive_jet`, `signed_jet`, `isCompact_positiveGammaSublevel`, `isCompact_signedSizeSublevel` | Canonical products, normalization, coordinate topology and compact sublevels. |
| Definitions 2.1 and 2.5 | `signedProbe`, `positiveProbe`, `continuous_signedProbe`, `continuous_positiveProbe` | Reciprocal evaluations on the imaginary and negative axes. |
| Lemma 2.2 (15)–(19) | `signedProbe_characteristic`, `exists_signedProbe_characteristic`, `signedProbe_derivative_bounds`, `norm_signedProbe_sq_le` | Centered L² series, mean and variance, characteristic function and derivative/modulus bounds. |
| Lemma 2.3 (20)–(21) | `iteratedDeriv_signedResidual`, `signedWeakSolution_isComplexLocalMartingale_mixedCovariation` | All natural derivative orders and complex spectral pairs on the original filtration, using compensated products. |
| (22)–(24) | `QHP_eq_signed_noiseExtension_series`, `QHP_mixed_zeroJet`, `signedSizeCovarianceCoefficient_re_le` | Covariance series with analytic pole removal and zero-jet contractions. |
| Lemma 2.4 (25)–(28) | `signedGammaResidual_sq_compensated_isLocalMartingale`, `signedSizeCharacteristics_of_weakSolution`, `signedWeakSolution_higherMoment_bound` | Exact drifts, bracket bound and event-weighted real-exponent moment estimates. |
| Lemma 2.6 (29)–(30) | `positiveProbe_laplace`, `integral_positiveRandomVariable`, `norm_iteratedDeriv_positiveProbe_le` | Exponential-sum Laplace representation and uniform bounds for all natural derivative orders, including zero. |
| Lemma 3.1 | `lemma3_1_positive`, `positiveDualStrictLaw_isMarkov`, `positiveDualExit_exhaustion` | Positive finite dual diffusion for every real drift and increasing strictly positive start. |
| Lemma 3.2 | `signedDualMixedExternalInput_proved`, `signedBaseGlobalDoobLaw_specifies_dual`, `signedBaseGlobalDoobLaw_terminal_density`, `SignedDualLawSpec.signedDualExit_tendsto` | Mixed-chamber law, exact SDE, density and exits. The stronger Markov restart interface is outside the scope. |
| Proposition 3.3 (41)–(42) | `positiveChamberDuality`, `signedChamberDuality_of_mixedSignedDual` with `signedDualMixedExternalInput_proved` | Original-past event identities for arbitrary initial laws, including removal of the signed moment cutoff. |
| Proposition 3.3 proof (43)–(49) | `reciprocal_cross_covariation`, `positiveProductResidualLocalMartingale`, `signedProductResidualLocalMartingale_proved` | Off-zero coefficient algebra and axis product martingales with the exact generator and potential. General off-axis stochastic-integral representations are outside the scope. |
| Repeated arguments and (51) | `exists_probeDuality_of_distinct_tests`, `positiveRationalProducts_generate_borel`, `signedRationalProducts_generate_borel` | Repeated rational arguments, tuple independence and full Borel determining classes. |
| Proposition 3.5, its applications | `positive_markovSemigroup_of_enhancedPathLimits`, `signed_markovSemigroup_of_enhancedPathLimit_and_mixedSignedDual` | Semigroup and Markov conclusions after supplying the proved path limits and mixed dual. The fully abstract proposition is partial. |
| End of §3.4 | `positive_pathLaw_eq_of_enhancedPathLimits`, `signed_pathLaw_eq_of_enhancedPathLimit_and_mixedSignedDual` | Whole-path uniqueness for arbitrary common initial law, with the proved input packages supplied. |
| Corollary 1.4 proof | `analyticOrderAt_positive_eq_encard`, `ahnReferenceCoordinateLaw_of_jointEnhancedLimit` | Canonical zero multiplicity and reference-law identification through identity-start joint convergence. |
