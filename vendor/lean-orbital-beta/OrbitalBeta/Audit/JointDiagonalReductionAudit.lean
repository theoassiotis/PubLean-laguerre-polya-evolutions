module

public import OrbitalBeta.Boundary.JointDiagonalClassification

public import OrbitalBeta.Foundations.ExchangeablePairwiseIID
public import OrbitalBeta.Foundations.ExchangeablePairLaws
public import OrbitalBeta.Foundations.FiniteDiagonalExchangeability
public import OrbitalBeta.Foundations.CoherentDiagonalExchangeability
public import OrbitalBeta.Boundary.PairJointDiagonalReduction

/-! Exact consumers of conditional joint-diagonal reductions. Both analytic
inputs remain visible, and no finite-positive principal theorem is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta.Audit.JointDiagonalReduction
open Draft Foundations

example (t : PositiveTheta)
    (hjoint : ∀ (a : Draft.Array) (ω : Omega), OVLimit a ω → ∀ k,
      Tendsto (fun N => (orbitalPrefixAt (.finite t) a k N).map (prefixDiagonalVector k))
        atTop (𝓝 ((Measure.pi (fun _ : Fin (k+1) => finiteDiagonalLaw t ω)).toProbabilityMeasure)))
    (hinj : ∀ (P Q : Draft.Law), Coherent (dixonAnderson (.finite t)) P →
      Coherent (dixonAnderson (.finite t)) Q → diagonalLaw P = diagonalLaw Q → P = Q) :
    BoundaryInterface t :=
  boundaryInterfaceOfJointDiagonalInputs t hjoint hinj

example (t : PositiveTheta) (hjoint : OrbitalJointDiagonalLimit t)
    (hinj : CoherentJointDiagonalInjective t) :
    Classification (.finite t) (dixonAnderson (.finite t))
      (pureOfJointDiagonalInputs t hjoint hinj) :=
  classification_of_jointDiagonalInputs t hjoint hinj

example (t : PositiveTheta) (hjoint : OrbitalJointDiagonalLimit t)
    (hinj : CoherentJointDiagonalInjective t) (ω : Omega) :
    ∃! M : Draft.Law, Coherent (dixonAnderson (.finite t)) M ∧
      Measure.map diagonal (M : Measure Draft.Array) =
        Measure.infinitePi (fun _ : ℕ => finiteDiagonalLaw t ω) :=
  existsUnique_coherent_iidDiagonalLaw t hjoint hinj ω

example (t : PositiveTheta) (hjoint : OrbitalJointDiagonalLimit t)
    (hinj : CoherentJointDiagonalInjective t) (a : Draft.Array) (ω : Omega)
    (hω : OVLimit a ω) (k : ℕ) :
    Tendsto (fun n => orbitalPrefixLaw (.finite t) k n a) atTop
      (𝓝 (arrayPrefixLaw (pureOfJointDiagonalInputs t hjoint hinj ω) k)) :=
  orbitalPrefixLaw_tendsto_of_jointDiagonalInputs t hjoint hinj a ω hω k

example (t : PositiveTheta) (hjoint : OrbitalJointDiagonalLimit t)
    (hinj : CoherentJointDiagonalInjective t) :
    PureMeasurable (pureOfJointDiagonalInputs t hjoint hinj) :=
  pureMeasurable_of_ov_orbitalPrefixLaw_tendsto (.finite t) _
    (orbitalPrefixLaw_tendsto_of_jointDiagonalInputs t hjoint hinj)

example (t : PositiveTheta) (hjoint : OrbitalJointDiagonalLimit t)
    (hinj : CoherentJointDiagonalInjective t) :
    ∃! mix : ProbabilityMeasure Omega → Draft.Law,
      MixtureClassification (dixonAnderson (.finite t))
        (pureOfJointDiagonalInputs t hjoint hinj) mix :=
  existsUnique_mixture_of_finite_classification t _
    (pureMeasurable_of_ov_orbitalPrefixLaw_tendsto (.finite t) _
      (orbitalPrefixLaw_tendsto_of_jointDiagonalInputs t hjoint hinj))
    (classification_of_jointDiagonalInputs t hjoint hinj)

/-! The iid step is for an actual INFINITE swap-invariant probability law.
The shortcut's full first-pair product law is retained; pair asymptotics are
an explicit remaining analytic input, never inferred from scalar marginals. -/
example (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hswap : ∀ i j, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ν = ν)
    (hmarg : ∀ i, Measure.map (fun x : ℕ → ℝ => x i) ν = μ)
    (hpair : Pairwise (fun i j => IndepFun (fun x : ℕ → ℝ => x i) (fun x => x j) ν)) :
    ν = Measure.infinitePi (fun _ : ℕ => μ) :=
  measure_eq_infinitePi_of_swap_invariant_pairwise_independent ν μ hswap hmarg hpair
example (ρ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ρ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ρ = ρ)
    (hpair : Measure.map (fun x : ℕ → ℝ => (x 0, x 1)) ρ = μ.prod μ) :
    ρ = Measure.infinitePi (fun _ : ℕ => μ) :=
  measure_eq_infinitePi_of_swap_invariant_first_pair_product ρ μ hswap hpair
example (t : PositiveTheta) (k : ℕ) (μ : ProbabilityMeasure (Row (k+1)))
    (e : Equiv.Perm (Fin (k+1))) :
    Measure.map (fun x : Fin (k+1) → ℝ => x ∘ e)
      (finiteOrbitalJointDiagonalLaw t k (μ : Measure (Row (k+1)))) =
      finiteOrbitalJointDiagonalLaw t k (μ : Measure (Row (k+1))) :=
  finiteOrbitalJointDiagonalLaw_map_perm t k μ e
example (t : PositiveTheta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson (.finite t)) M) (i j : ℕ) :
    Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) (diagonalLaw M) = diagonalLaw M :=
  coherent_diagonalLaw_map_swap t M hM i j
example (t : PositiveTheta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson (.finite t)) M) (ω : Omega)
    (hpair : (prefixJointDiagonalLaw M 1 : Measure (Fin 2 → ℝ)) =
      Measure.pi (fun _ : Fin 2 => finiteDiagonalLaw t ω)) :
    diagonalLaw M = iidDiagonalLaw t ω :=
  coherent_diagonalLaw_eq_iid_of_firstPair t M hM ω hpair
example (t : PositiveTheta)
    (hpair : ∀ (a : Draft.Array) (ω : Omega), OVLimit a ω → ∀ z : Fin 2 → ℝ,
      Tendsto (fun N => orbitalPrefixJointFourier t a 1 N z) atTop
        (𝓝 (∏ i, characteristic ω (.finite t) (z i)))) :
    OrbitalJointDiagonalLimit t :=
  orbitalJointDiagonalLimit_of_pairFourier t hpair
example (t : PositiveTheta) (hpair : OrbitalPairFourierLimit t) :
    OrbitalJointFourierLimit t := orbitalJointFourierLimit_of_pairFourier t hpair
example (t : PositiveTheta) : OrbitalJointFourierLimit t ↔ OrbitalPairFourierLimit t :=
  orbitalJointFourierLimit_iff_pairFourier t

#print axioms measurable_probabilityMeasure_of_tendsto
#print axioms measurable_lintegral_probabilityMeasure_of_tendsto
#print axioms prefixJointDiagonalLaw_eq_map
#print axioms continuous_prefixDiagonalVector
#print axioms measure_eq_of_initialCoordinates
#print axioms map_initialCoordinates_iidDiagonalLaw
#print axioms iidDiagonal_of_diagonalLaw_eq
#print axioms ae_kernel_apply_eq_of_iid_mixture_eq
#print axioms ae_kernel_eq_of_iid_mixture_eq
#print axioms eq_dirac_of_iid_mixture_eq
#print axioms eq_dirac_of_finiteDiagonalKernel_iid_mixture_eq
#print axioms coherent_tailConditionalArrayLaw_jointDiagonalLaw_ae_of_extremal
#print axioms coherent_finite_diagonalPairLaw_eq_mixture_of_extremal_jointDiagonal
#print axioms coherent_ovBoundaryLaw_eq_dirac_of_iid_diagonalLaw
#print axioms extremal_of_iid_diagonalLaw
#print axioms jointDiagonalLaw_of_orbitalPrefixAt_convergence
#print axioms extremal_jointDiagonalLaw_of_orbitalJointDiagonalLimit
#print axioms exists_coherent_iidDiagonalLaw_of_orbitalJointDiagonalLimit
#print axioms exists_coherent_orbitalPrefix_subsubsequence
#print axioms existsUnique_coherent_iidDiagonalLaw
#print axioms pureOfJointDiagonalInputs_spec
#print axioms classification_of_jointDiagonalInputs
#print axioms orbitalPrefixAt_tendsto_of_jointDiagonalInputs
#print axioms orbitalPrefixLaw_tendsto_of_jointDiagonalInputs
#print axioms pureMeasurable_of_canonical_orbitalPrefixLaw_tendsto
#print axioms pureMeasurable_of_ov_orbitalPrefixLaw_tendsto
#print axioms boundaryInterfaceOfClassificationOfOrbitalPrefixLimit
#print axioms boundaryInterfaceOfJointDiagonalInputs

#print axioms OrbitalBeta.Foundations.integral_mul_fresh_of_swap_invariant
#print axioms OrbitalBeta.Foundations.integral_range_prod_of_swap_invariant_pairwise_independent
#print axioms OrbitalBeta.Foundations.integral_fin_prod_of_swap_invariant_pairwise_independent
#print axioms OrbitalBeta.Foundations.map_initialCoordinates_of_swap_invariant_pairwise_independent
#print axioms OrbitalBeta.Foundations.measure_eq_infinitePi_of_swap_invariant_pairwise_independent
#print axioms OrbitalBeta.Foundations.map_eval_eq_of_swap_invariant
#print axioms OrbitalBeta.Foundations.map_pair_eval_swap_indices
#print axioms OrbitalBeta.Foundations.map_pair_eval_eq_first_of_swap_invariant
#print axioms OrbitalBeta.Foundations.map_eval_zero_of_first_pair_product
#print axioms OrbitalBeta.Foundations.map_eval_of_swap_invariant_pair_product
#print axioms OrbitalBeta.Foundations.map_pair_eval_of_swap_invariant_pair_product
#print axioms OrbitalBeta.Foundations.pairwise_indepFun_eval_of_swap_invariant_pair_product
#print axioms OrbitalBeta.Foundations.measure_eq_infinitePi_of_swap_invariant_first_pair_product
#print axioms OrbitalBeta.Foundations.chamberBesselTransform_permutation
#print axioms OrbitalBeta.finiteOrbitalJointDiagonalLaw_map_perm
#print axioms OrbitalBeta.Foundations.sequenceLaw_map_swap_of_initial_permutations
#print axioms OrbitalBeta.coherent_diagonalLaw_map_swap
#print axioms OrbitalBeta.OrbitalPairFourierLimit
#print axioms OrbitalBeta.coherent_diagonalLaw_eq_iid_of_firstPair
#print axioms OrbitalBeta.orbitalJointDiagonalLimit_of_pairFourier
#print axioms OrbitalBeta.orbitalJointFourierLimit_of_pairFourier
#print axioms OrbitalBeta.orbitalJointFourierLimit_iff_pairFourier

end OrbitalBeta.Audit.JointDiagonalReduction
