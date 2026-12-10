import ISDE.Finite.StrictDoobGenerator
import ISDE.Finite.FiniteParticleLocalUniqueness

/-! Dynkin's identity for the exact strict Doob transition (78).
The alternating extension of the weighted test makes the independent
generator identity valid in the whole real coordinate space. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal ISDE.Approximation
open InterlacingDiffusions.Stochastic

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem scalarGenerator_eq_zero_of_eventuallyEq (η : ℝ) (f : ℝ → ℝ)
    (x : ℝ) (h : f =ᶠ[𝓝 x] fun _ => 0) :
    scalarGenerator η N f x = 0 := by
  simp [scalarGenerator, h.iteratedDeriv_eq 1, h.iteratedDeriv_eq 2]

private theorem independentGenerator_eq_zero_of_eventuallyEq (η : ℝ)
    (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) (h : f =ᶠ[𝓝 x] fun _ => 0) :
    independentGenerator η f x = 0 := by
  unfold independentGenerator
  apply Finset.sum_eq_zero
  intro i _
  apply scalarGenerator_eq_zero_of_eventuallyEq
  have hu := (contDiff_update_coordinate x i).continuous.continuousAt (x := x i)
  exact h.comp_tendsto (by simpa only [Function.update_eq_self] using hu.tendsto)

private theorem unscaledInteractingGenerator_eq_zero_of_eventuallyEq (η : ℝ)
    (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) (h : f =ᶠ[𝓝 x] fun _ => 0) :
    unscaledInteractingGenerator η f x = 0 := by
  unfold unscaledInteractingGenerator
  apply Finset.sum_eq_zero
  intro i _
  have hu := (contDiff_update_coordinate x i).continuous.continuousAt (x := x i)
  have h' : (fun r => f (Function.update x i r)) =ᶠ[𝓝 (x i)] fun _ => (0:ℝ) :=
    h.comp_tendsto (by simpa only [Function.update_eq_self] using hu.tendsto)
  simp [h'.iteratedDeriv_eq 2, h'.deriv_eq]

theorem tsupport_unscaledInteractingGenerator_subset (η : ℝ) (f : (Fin N → ℝ) → ℝ) :
    tsupport (unscaledInteractingGenerator η f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  contrapose! hx
  simpa [Function.mem_support] using
    (unscaledInteractingGenerator_eq_zero_of_eventuallyEq η f x
      (notMem_tsupport_iff_eventuallyEq.mp hx))

/-- The exact interacting generator is continuous for a smooth test whose
closed support is contained in the open strict chamber. -/
theorem continuous_unscaledInteractingGenerator_of_tsupport_subset (η : ℝ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hU : tsupport f ⊆ strictPositiveFiniteChamber N) :
    Continuous (unscaledInteractingGenerator η f) := by
  have hL : ContinuousOn (unscaledInteractingGenerator η f) (strictPositiveFiniteChamber N) := by
    have he : unscaledInteractingGenerator η f = fun x => ∑ i,
        ((x i)^2 / 2 * vectorSecondPartial f i i x +
          unscaledInteractingDrift η x i * vectorPartial f i x) := by
      funext x
      simp only [unscaledInteractingGenerator,
        vectorPartial_eq_deriv_update _ (hf.differentiable (by norm_num)),
        iteratedDeriv_succ, iteratedDeriv_zero, vectorSecondPartial_diag_eq_deriv_deriv_update _ hf]
    rw [he]
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.add
    · exact (((continuous_apply i).pow 2).div_const 2 |>.mul
        (vectorSecondPartial_continuous f hf i i)).continuousOn
    · have hd := ((continuous_apply i).comp_continuousOn
        (contDiffOn_unscaledInteractingDrift η N 0).continuousOn)
      exact hd.mul (vectorPartial_continuous f hf i).continuousOn
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ strictPositiveFiniteChamber N
  · exact hL.continuousAt ((isOpen_strictPositiveFiniteChamber N).mem_nhds hx)
  · exact continuousAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp fun h =>
        hx (hU (tsupport_unscaledInteractingGenerator_subset η f h)))

private theorem independentGenerator_permuted (η : ℝ) (g : (Fin N → ℝ) → ℝ)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    independentGenerator η (fun y => g (y ∘ σ)) x = independentGenerator η g (x ∘ σ) := by
  unfold independentGenerator
  let G (j : Fin N) := scalarGenerator η N (fun r => g (Function.update (x ∘ σ) j r)) (x (σ j))
  change _ = ∑ j, G j
  rw [← σ.symm.sum_comp G]
  apply Finset.sum_congr rfl
  intro i _
  have hslice (r : ℝ) : Function.update x i r ∘ σ = Function.update (x ∘ σ) (σ.symm i) r := by
    have h := Function.update_comp_eq_of_injective x σ.injective (σ.symm i) r
    simpa only [Equiv.apply_symm_apply] using h
  simp [G, hslice]

private theorem independentGenerator_alternatingChamberTest (η : ℝ) {g : (Fin N → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (x : Fin N → ℝ) :
    independentGenerator η (alternatingChamberTest g) x =
      alternatingChamberTest (independentGenerator η g) x := by
  classical
  unfold independentGenerator alternatingChamberTest
  let A (σ : Equiv.Perm (Fin N)) (i : Fin N) (r : ℝ) :=
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * g (Function.update x i r ∘ σ)
  have hA (σ : Equiv.Perm (Fin N)) (i : Fin N) : ContDiff ℝ ∞ (A σ i) := by
    unfold A
    simp_rw [← permuteRow_apply]
    exact contDiff_const.mul (hg.comp ((permuteRow σ).contDiff.comp
      (contDiff_update_coordinate x i)))
  change (∑ i, scalarGenerator η N (fun r => ∑ σ, A σ i r) (x i)) = _
  have h (i : Fin N) :
      scalarGenerator η N (fun r => ∑ σ, A σ i r) (x i) =
        ∑ σ, scalarGenerator η N (A σ i) (x i) :=
    scalarGenerator_sum η N univ _ (fun σ _ => hA σ i) _
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  change (∑ i, scalarGenerator η N (fun r =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * g (Function.update x i r ∘ σ)) (x i)) =
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * independentGenerator η g (x ∘ σ)
  simp_rw [scalarGenerator_const_mul, ← Finset.mul_sum]
  rw [← independentGenerator_permuted η g σ x]
  rfl

/-- The exact ground-state transform, including the zero extension outside
the support and the full alternating sum. -/
theorem independentAffineGenerator_alternating_vandermonde (η : ℝ)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hU : tsupport f ⊆ strictPositiveFiniteChamber N) (x : Fin N → ℝ) :
    let g (y : Fin N → ℝ) := descendingVandermonde y * f y
    independentAffineGenerator (1-η/2-(N:ℝ)) (alternatingChamberTest g) x
      - vandermondeEigenvalue η N * alternatingChamberTest g x =
        alternatingChamberTest (fun y => descendingVandermonde y * unscaledInteractingGenerator η f y) x := by
  dsimp only
  let g (y : Fin N → ℝ) := descendingVandermonde y * f y
  have hg : ContDiff ℝ ∞ g := contDiff_descendingVandermonde.mul hf
  change independentAffineGenerator (1-η/2-(N:ℝ)) (alternatingChamberTest g) x
    - vandermondeEigenvalue η N * alternatingChamberTest g x = _
  have he (y : Fin N → ℝ) :
      independentGenerator η g y - vandermondeEigenvalue η N * g y =
        descendingVandermonde y * unscaledInteractingGenerator η f y := by
    by_cases hy : y ∈ strictPositiveFiniteChamber N
    · rw [independentGenerator_vandermonde_mul η hf y hy.1.injective]
      dsimp [g]
      ring
    · have hz := notMem_tsupport_iff_eventuallyEq.mp
        (show y ∉ tsupport f from fun h => hy (hU h))
      have hgz : g =ᶠ[𝓝 y] fun _ => 0 := hz.mono fun z hz' => by simp [g, hz']
      rw [independentGenerator_eq_zero_of_eventuallyEq η g y hgz,
        unscaledInteractingGenerator_eq_zero_of_eventuallyEq η f y hz, hgz.eq_of_nhds]
      ring
  rw [independentAffineGenerator_eq_independentGenerator η _
      ((contDiff_alternatingChamberTest hg).of_le (by norm_num)),
    independentGenerator_alternatingChamberTest η hg]
  simp only [alternatingChamberTest, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← he]
  ring

set_option maxHeartbeats 480000 in
/-- Bounded compact tests supported in the strict chamber have jointly
continuous expectations in time and start for the exact determinant kernel. -/
theorem continuous_strictDoob_expectation (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (hK : HasCompactSupport f)
    (hf0 : ∀ y ∉ strictPositiveFiniteChamber N, f y = 0) :
    Continuous (fun p : ℝ≥0 × strictPositiveFiniteChamber N =>
      ∫ y, f (y : Fin N → ℝ) ∂(strictDoobSemigroup D η N).kernel p.1 p.2) := by
  let b : ℝ := 1-η/2-(N:ℝ)
  let g (y : Fin N → ℝ) := descendingVandermonde y * f y
  have hg : Continuous g := contDiff_descendingVandermonde.continuous.mul hf
  let a := alternatingChamberTest g
  have hac : Continuous a := continuous_alternatingChamberTest hg
  have haK : HasCompactSupport a := hasCompactSupport_alternatingChamberTest hg hK.mul_left
  obtain ⟨C,hC⟩ := exists_nnreal_bound_of_compactSupport hac haK
  let A : (Fin N → ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨a,hac⟩ (2*(C:ℝ))
    (BoundedContinuousFunction.dist_le_two_norm' hC)
  let φ (p : ℝ≥0 × strictPositiveFiniteChamber N) : ℝ≥0 × (Fin N → ℝ) :=
    (p.1, p.2.val)
  have hφ : Continuous φ := continuous_fst.prodMk
    (continuous_subtype_val.comp (continuous_snd : Continuous
        (Prod.snd : ℝ≥0 × strictPositiveFiniteChamber N → strictPositiveFiniteChamber N)))
  have hB : Continuous (fun p : ℝ≥0 × strictPositiveFiniteChamber N =>
      ∫ w, a (independentAffineProcess D b p.2.val p.1 w) ∂Measure.pi (fun _ : Fin N => P)) := by
    simpa only [Function.comp_def, φ, A, BoundedContinuousFunction.mkOfBound_coe,
      ContinuousMap.coe_mk] using (continuous_independentAffine_expectation D b A).comp hφ
  have hExp : Continuous (fun p : ℝ≥0 × strictPositiveFiniteChamber N =>
      Real.exp (-vandermondeEigenvalue η N * (p.1 : ℝ)) / descendingVandermonde p.2.val) :=
    ((Real.continuous_exp.comp (continuous_const.mul (NNReal.continuous_coe.comp continuous_fst))).div
      (contDiff_descendingVandermonde.continuous.comp (continuous_subtype_val.comp continuous_snd))
      (fun p => (descendingVandermonde_pos p.2.property.1).ne'))
  apply (hExp.mul hB).congr
  intro p
  exact (strictDoob_expectation_eq_independent D η p.2 p.1 hf hK hf0).symm

set_option maxHeartbeats 1800000 in
/-- Dynkin's identity for the strict Doob semigroup on smooth tests with
compact support contained in the strict chamber. -/
theorem strictDoobSemigroup_dynkin (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
    (hU : tsupport f ⊆ strictPositiveFiniteChamber N) :
    (∫ y, f (y : Fin N → ℝ) ∂(strictDoobSemigroup D η N).kernel T x) =
      f x.val + ∫ r in Ioc (0:ℝ) (T:ℝ),
        ∫ y, unscaledInteractingGenerator η f y.val ∂(strictDoobSemigroup D η N).kernel r.toNNReal x := by
  let μ := Measure.pi (fun _ : Fin N => P)
  let b : ℝ := 1-η/2-(N:ℝ)
  let m := vandermondeEigenvalue η N
  let v := descendingVandermonde x.val
  let X := independentAffineProcess D b x.val
  let L := unscaledInteractingGenerator η f
  let g (y : Fin N → ℝ) := descendingVandermonde y * f y
  let a := alternatingChamberTest g
  let A (t : ℝ) := ∫ w, a (X t.toNNReal w) ∂μ
  let B (t : ℝ) := ∫ w, independentAffineGenerator b a (X t.toNNReal w) ∂μ
  let E (t : ℝ) := Real.exp (-m*t) / v
  let F (t : ℝ) := ∫ y, f (y : Fin N → ℝ) ∂(strictDoobSemigroup D η N).kernel t.toNNReal x
  let G (t : ℝ) := ∫ y, L y.val ∂(strictDoobSemigroup D η N).kernel t.toNNReal x
  have hf0 (y : Fin N → ℝ) (hy : y ∉ strictPositiveFiniteChamber N) : f y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hU h))
  have hLc : Continuous L := continuous_unscaledInteractingGenerator_of_tsupport_subset η
    (hf.of_le (by norm_num)) hU
  have hLK : HasCompactSupport L := hK.of_isClosed_subset (isClosed_tsupport L)
    (tsupport_unscaledInteractingGenerator_subset η f)
  have hL0 (y : Fin N → ℝ) (hy : y ∉ strictPositiveFiniteChamber N) : L y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hU (tsupport_unscaledInteractingGenerator_subset η f h)))
  have hF : Continuous F := (continuous_strictDoob_expectation D η hf.continuous hK hf0).comp
    (continuous_real_toNNReal.prodMk continuous_const)
  have hG : Continuous G := (continuous_strictDoob_expectation D η hLc hLK hL0).comp
    (continuous_real_toNNReal.prodMk continuous_const)
  have hg : ContDiff ℝ ∞ g := contDiff_descendingVandermonde.mul hf
  have ha : ContDiff ℝ 2 a := (contDiff_alternatingChamberTest hg).of_le (by norm_num)
  have haK : HasCompactSupport a := hasCompactSupport_alternatingChamberTest hg.continuous hK.mul_left
  obtain ⟨Ca,Cσ,CL,hCa,hCσ,hCL⟩ := exists_independentAffineGenerator_bounds b ha haK
  have hB : Continuous B := by
    have hAb := continuous_independentAffineGenerator b ha
    apply continuous_of_dominated (bound := fun _ => (CL:ℝ))
    · intro r
      exact (hAb.measurable.comp (measurable_independentAffineProcess D b x.val r.toNNReal)).aestronglyMeasurable
    · intro r
      exact Eventually.of_forall fun w => hCL (X r.toNNReal w)
    · exact integrable_const _
    · exact (ae_continuous_independentAffineProcess D b x.val).mono fun _ hw =>
        hAb.comp (hw.comp continuous_real_toNNReal)
  have hA (t : ℝ) (ht : 0 ≤ t) : A t = a x.val + ∫ r in (0:ℝ)..t, B r := by
    rw [intervalIntegral.integral_of_le ht]
    have h := independentAffineProcess_dynkin D b x.val t.toNNReal ha Ca Cσ CL hCa hCσ hCL
    change A t = a x.val + ∫ r in Ioc (0:ℝ) (t.toNNReal:ℝ), B r at h
    rwa [Real.coe_toNNReal _ ht] at h
  have hE (t : ℝ) : HasDerivAt E (-m * E t) t := by
    have h := (((hasDerivAt_id' t).const_mul (-m)).exp).div_const v
    convert h using 1 <;> simp [E, div_eq_mul_inv] <;> ring
  have hFE (t : ℝ) (ht : 0 ≤ t) : F t = E t * A t := by
    have h := strictDoob_expectation_eq_independent D η x t.toNNReal hf.continuous hK hf0
    change F t = (Real.exp (-m * (t.toNNReal:ℝ)) / v) * A t at h
    rwa [Real.coe_toNNReal _ ht] at h
  have hGA (t : ℝ) (ht : 0 ≤ t) : G t = E t * (B t - m * A t) := by
    have h := strictDoob_expectation_eq_independent D η x t.toNNReal hLc hLK hL0
    let k (w : Fin N → Ω) := independentAffineGenerator b a (X t.toNNReal w)
    let l (w : Fin N → Ω) := a (X t.toNNReal w)
    have hX : Measurable (X t.toNNReal) := measurable_independentAffineProcess D b x.val t.toNNReal
    have hk : Integrable k μ := (integrable_const (CL:ℝ)).mono'
      ((continuous_independentAffineGenerator b ha).measurable.comp hX).aestronglyMeasurable
      (Eventually.of_forall fun w => hCL (X t.toNNReal w))
    have hl : Integrable l μ := (integrable_const (Ca:ℝ)).mono'
      (ha.continuous.measurable.comp hX).aestronglyMeasurable (Eventually.of_forall fun w => hCa (X t.toNNReal w))
    change G t = (Real.exp (-m * (t.toNNReal:ℝ)) / v) *
      ∫ w, alternatingChamberTest (fun z => descendingVandermonde z * L z) (X t.toNNReal w) ∂μ at h
    rw [Real.coe_toNNReal _ ht] at h
    have hPt : (fun w => alternatingChamberTest (fun z => descendingVandermonde z * L z) (X t.toNNReal w))
        = fun w => k w - m * l w := by
      funext w
      exact (independentAffineGenerator_alternating_vandermonde η hf hU (X t.toNNReal w)).symm
    rw [hPt, integral_sub hk (hl.const_mul m), integral_const_mul] at h
    exact h
  have hdf (t : ℝ) (ht : 0 < t) : HasDerivAt F (G t) t := by
    have hd := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := t)
      (hB.intervalIntegrable _ _) hB.stronglyMeasurable.stronglyMeasurableAtFilter hB.continuousAt
    have hda : HasDerivAt A (B t) t :=
      (hd.const_add (a x.val)).congr_of_eventuallyEq
        ((eventually_gt_nhds ht).mono fun r hr => hA r hr.le)
    have hdp := (hE t).mul hda
    have he : (-m * E t) * A t + E t * B t = G t := by
      rw [hGA t ht.le]
      ring
    rw [he] at hdp
    exact hdp.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun r hr => hFE r hr.le)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (show 0 ≤ (T:ℝ) from T.coe_nonneg) hF.continuousOn
    (fun r hr => (hdf r hr.1).hasDerivWithinAt) (hG.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le T.coe_nonneg] at hFTC
  have hF0 : F 0 = f x.val := by
    dsimp [F]
    rw [Real.toNNReal_zero, (strictDoobSemigroup D η N).zero, Kernel.id_apply, integral_dirac']
    exact (hf.continuous.comp continuous_subtype_val).measurable.stronglyMeasurable
  rw [hF0] at hFTC
  have hFT : F (T:ℝ) = ∫ y, f (y : Fin N → ℝ) ∂(strictDoobSemigroup D η N).kernel T x := by
    simp [F]
  rw [hFT] at hFTC
  linarith only [hFTC]

end ISDE.Finite
