import ISDE.Finite.PhysicalDoobIdentification
import ISDE.Finite.ContinuousClosedExitMartingale
import ISDE.Finite.ContinuousProcessMeasurability
import ISDE.Finite.SymmetricGeneratorSmooth

/-! The symmetric test expectation in Proposition 3.7 of
arXiv:2408.00717v2, first from strict starts. We localize the actual strict
particle law on the compact exhaustion. The continuous bounded symmetric
extension gives a single dominating bound as the exit tends to the horizon. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def testResidual {Ξ : Type*}
    (f L : (Fin N → ℝ) → ℝ) (X : ℝ≥0 → Ξ → Fin N → ℝ)
    (s : ℝ≥0) (w : Ξ) : ℝ :=
  f (X s w) - ∫ r in Ioc (0:ℝ) (s:ℝ), L (X r.toNNReal w)

private theorem norm_testResidual_le {Ξ : Type*}
    (f L : (Fin N → ℝ) → ℝ) (X : ℝ≥0 → Ξ → Fin N → ℝ)
    {s T : ℝ≥0} (hs : s ≤ T) (w : Ξ)
    (Cf CL : ℝ≥0) (hCf : ∀ z, ‖f z‖ ≤ (Cf:ℝ)) (hCL : ∀ z, ‖L z‖ ≤ (CL:ℝ)) :
    ‖testResidual f L X s w‖ ≤ (Cf:ℝ) + (CL:ℝ)*(T:ℝ) := by
  have hb : ‖∫ r in Ioc (0:ℝ) (s:ℝ), L (X r.toNNReal w)‖ ≤ (CL:ℝ)*(T:ℝ) := by
    rw [← intervalIntegral.integral_of_le s.coe_nonneg]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := (s:ℝ)) (C := (CL:ℝ)) (f := fun r => L (X r.toNNReal w))
      (fun r _ => hCL _)
    rw [sub_zero, abs_of_nonneg s.coe_nonneg] at h
    exact h.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) CL.coe_nonneg)
  exact (norm_sub_le _ _).trans (add_le_add (hCf _) hb)

set_option maxHeartbeats 1600000 in
private theorem integral_symmetricTestResidual_strictDoob (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) {f : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ), f (z ∘ σ) = f z)
    (hK : HasCompactSupport f) :
    (∫ w, testResidual f (symmetricGeneratorExtension η f)
      (independentAffineProcess D (1-η/2-(N:ℝ)) x.val) T w ∂strictDoobHorizonLaw D η x T) =
      f x.val := by
  let Q := strictDoobHorizonLaw D η x T
  let 𝒢 := strictDoobCappedFiltration D N T
  let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
  let L := symmetricGeneratorExtension η f
  let R := testResidual f L X
  let : IsProbabilityMeasure Q := isProbabilityMeasure_strictDoobHorizonLaw_all D η x T
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  let cutoff (n : ℕ) := exists_contDiff_strictParticleCutoff (isCompact_strictCompact N n)
    (strictCompact_subset N n) f (fun z _ => hf.contDiffAt)
  let F (n : ℕ) := (cutoff n).choose
  have hF (n : ℕ) : ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧
      tsupport (F n) ⊆ strictPositiveFiniteChamber N ∧
      ∀ z ∈ strictCompact N n, F n =ᶠ[𝓝 z] f := (cutoff n).choose_spec
  let q (n : ℕ) := strictDoobCompactSensor D η x T n
  let ρ (n : ℕ) := strictDoobCompactExit D η x T n
  let M (n : ℕ) := strictDoobCompactTestProcess D η x T (F n)
  let S (n : ℕ) := closedExitStopped (q n) T (M n)
  have hAc (n : ℕ) : ∀ᵐ w ∂Q, Continuous (fun t => M n t w) :=
    (ae_strictDoobCompactTestProcess_spec D η x T ((hF n).1.of_le (by norm_num))
      (hF n).2.2.1).mono fun _ hw => hw.1
  have hqc (n : ℕ) : ∀ᵐ w ∂Q, Continuous (fun t => q n t w) :=
    ae_continuous_strictDoobCompactSensor D η x T n
  have hS (n : ℕ) : Martingale (S n) 𝒢 Q := by
    obtain ⟨C, hB⟩ := ae_bounded_strictDoobCompactTestProcess D η x T
      ((hF n).1.of_le (by norm_num)) (hF n).2.1 (hF n).2.2.1
    exact martingale_closedExitStopped 𝒢 (q n) (stronglyAdapted_strictDoobCompactSensor D η x T n)
      (hqc n) T (M n)
      (strictDoob_compactTestMartingale D η x T (hF n).1 (hF n).2.1 (hF n).2.2.1)
      (hAc n) C hB
  have hx : ∀ᶠ n : ℕ in atTop, x.val ∈ strictInterior N n := by
    have hk := eventually_subset_strictInterior (isCompact_singleton (x := x.val))
      (Set.singleton_subset_iff.mpr x.property)
    exact hk.mono fun n hn => hn (mem_singleton x.val)
  have hLoc (n : ℕ) (hxn : x.val ∈ strictInterior N n) :
      ∀ᵐ w ∂Q, ∀ t : ℝ≥0, S n t w = R (min t (ρ n w)) w := by
    filter_upwards [ae_closedExitStopped_eq (q n) T (hqc n) (M n) (hAc n),
      ae_strictDoobCompactTestProcess_spec D η x T ((hF n).1.of_le (by norm_num)) (hF n).2.2.1,
      ae_strictDoobCappedRow_mem_strictCompact_through_exit D η x T n hxn] with w hstop hbase hpath t
    let u := min t (ρ n w)
    have huρ : u ≤ ρ n w := min_le_right _ _
    have hρT : ρ n w ≤ T := boundedClosedExitTime_le (q n) T w
    have huT : u ≤ T := huρ.trans hρT
    have hclose (s : ℝ≥0) (hs : s ≤ u) : X s w ∈ strictCompact N n := by
      have he := hpath s (hs.trans huρ)
      change independentAffineProcess D (1-η/2-(N:ℝ)) x.val (min s T) w ∈ _ at he
      rw [min_eq_left (hs.trans huT)] at he
      exact he
    have heF : F n (X u w) = f (X u w) :=
      ((hF n).2.2.2 _ (hclose u le_rfl)).eq_of_nhds
    have heL :
        ∫ r in Ioc (0:ℝ) (u:ℝ), unscaledInteractingGenerator η (F n) (X r.toNNReal w) =
          ∫ r in Ioc (0:ℝ) (u:ℝ), L (X r.toNNReal w) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hs : r.toNNReal ≤ u := (Real.toNNReal_le_iff_le_coe).mpr hr.2
      have hz := hclose r.toNNReal hs
      change unscaledInteractingGenerator η (F n) (X r.toNNReal w) = L (X r.toNNReal w)
      rw [unscaledInteractingGenerator_congr_of_eventuallyEq η ((hF n).2.2.2 _ hz)]
      exact (symmetricGeneratorExtension_eq_unscaledInteractingGenerator η f hf₂ hsym _
        (strictCompact_subset N n hz).1.injective).symm
    change S n t w = R u w
    rw [show S n t w = M n u w from hstop t, show M n u w = _ from hbase.2 u,
      min_eq_left huT]
    change F n (X u w) -
      (∫ r in Ioc (0:ℝ) (u:ℝ), unscaledInteractingGenerator η (F n) (X r.toNNReal w)) =
        R u w
    rw [heF, heL]
    rfl
  have hMeans : ∀ᶠ n : ℕ in atTop, (∫ w, S n T w ∂Q) = f x.val := by
    filter_upwards [hx] with n hn
    have hmt := (hS n).setIntegral_eq (zero_le (a := T)) (MeasurableSet.univ (m := 𝒢 0))
    simp only [Measure.restrict_univ] at hmt
    rw [← hmt]
    have h0 : S n 0 =ᵐ[Q] fun _ => f x.val := by
      filter_upwards [hLoc n hn, ae_strictDoobCappedRow D η x T] with w hw hp
      have hX0 : X 0 w = x.val := by
        simpa [strictDoobCappedRow, X] using hp.2.1
      simp only [hw 0, zero_min, R, testResidual, NNReal.coe_zero, Ioc_self,
        Measure.restrict_empty, integral_zero_measure, sub_zero, hX0]
    rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]
  have hLc := continuous_symmetricGeneratorExtension η f hf₂
  have hLK := hasCompactSupport_symmetricGeneratorExtension η f hf₂ hsym hK
  obtain ⟨Cf,hCf⟩ := exists_nnreal_bound_of_compactSupport hf.continuous hK
  obtain ⟨CL,hCL⟩ := exists_nnreal_bound_of_compactSupport hLc hLK
  have hBounds : ∀ᶠ n : ℕ in atTop, ∀ᵐ w ∂Q,
      ‖S n T w‖ ≤ (Cf:ℝ) + (CL:ℝ)*(T:ℝ) := by
    filter_upwards [hx] with n hn
    filter_upwards [hLoc n hn] with w hw
    rw [hw T]
    exact norm_testResidual_le f L X (min_le_left _ _) w Cf CL hCf hCL
  have hPointwise : ∀ᵐ w ∂Q, Tendsto (fun n => S n T w) atTop (𝓝 (R T w)) := by
    have hAll : ∀ᵐ w ∂Q, ∀ n, x.val ∈ strictInterior N n →
        ∀ t, S n t w = R (min t (ρ n w)) w := by
      rw [ae_all_iff]
      intro n
      by_cases hxn : x.val ∈ strictInterior N n
      · exact (hLoc n hxn).mono fun _ hw _ => hw
      · exact Eventually.of_forall fun _ h => (hxn h).elim
    filter_upwards [hAll, ae_eventually_strictDoobCompactExit_eq D η x T] with w hw hExit
    apply tendsto_const_nhds.congr'
    filter_upwards [hx,hExit] with n hn hρ
    rw [hw n hn T]
    change R T w = R (min T (strictDoobCompactExit D η x T n w)) w
    rw [hρ, min_self]
  have hLim := tendsto_integral_filter_of_dominated_convergence
    (μ := Q) (fun _ => (Cf:ℝ) + (CL:ℝ)*(T:ℝ))
    (Eventually.of_forall fun n => ((hS n).integrable T).aestronglyMeasurable)
    hBounds (integrable_const _) hPointwise
  exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr' (hMeans.mono fun _ hn => hn.symm))

set_option maxHeartbeats 1400000 in
/-- Dynkin's identity for the physical semigroup from a strictly positive
simple start, with the bounded smooth symmetric generator on the ambient space. -/
theorem finiteMatrixEigenvalueSemigroup_dynkin_symmetric_strict
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ), f (z ∘ σ) = f z)
    (hK : HasCompactSupport f) :
    (∫ y, f y.val ∂(finiteMatrixEigenvalueSemigroup η N).kernel T (strictPositiveChamberInclusion N x)) =
      f x.val + ∫ r in Ioc (0:ℝ) (T:ℝ),
        ∫ y, symmetricGeneratorExtension η f y.val ∂(finiteMatrixEigenvalueSemigroup η N).kernel
          r.toNNReal (strictPositiveChamberInclusion N x) := by
  let J := finiteMatrixEigenvalueSemigroup η N
  let a := strictPositiveChamberInclusion N x
  let L := symmetricGeneratorExtension η f
  rcases eq_zero_or_pos T with rfl | hT
  · rw [J.zero, Kernel.id_apply]
    have hfm : StronglyMeasurable (fun y : WFin N => f y.val) :=
      (hf.continuous.measurable.comp measurable_subtype_coe).stronglyMeasurable
    rw [integral_dirac' _ _ hfm]
    simp [strictPositiveChamberInclusion]
  let D := faithfulFilteredBrownianBasis 1
  let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
  let Q := strictDoobHorizonLaw D η x T
  let : IsProbabilityMeasure Q := isProbabilityMeasure_strictDoobHorizonLaw_all D η x T
  obtain ⟨B,_,hB,S,hXS⟩ := exists_strictDoobParticle_horizon_realization D η x T hT
  have hMaps (s : ℝ≥0) (hs : s ≤ T) :
      Q.map (X s) = (J.kernel s a).map (Subtype.val : WFin N → Fin N → ℝ) := by
    have he : S.X s =ᵐ[Q] X s := hXS.mono fun _ hw => hw s hs
    rw [← Measure.map_congr he]
    exact S.terminal_law_eq_finiteMatrixEigenvalueSemigroup hB hs
  have hX_m (s : ℝ≥0) : Measurable (X s) := measurable_independentAffineProcess D _ x.val s
  have hX_c : ∀ᵐ w ∂Q, Continuous (fun s => X s w) :=
    (strictDoobHorizonLaw_ae_strict_paths D η x T).mono fun _ hw => hw.1
  have hEval {g : (Fin N → ℝ) → ℝ} (hg : Measurable g)
      (s : ℝ≥0) (hs : s ≤ T) :
      (∫ w, g (X s w) ∂Q) = ∫ y, g y.val ∂J.kernel s a := by
    rw [← integral_map (hX_m s).aemeasurable hg.aestronglyMeasurable, hMaps s hs,
      integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable]
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hLc : Continuous L := continuous_symmetricGeneratorExtension η f hf₂
  have hLK : HasCompactSupport L := hasCompactSupport_symmetricGeneratorExtension η f hf₂ hsym hK
  obtain ⟨Cf,hCf⟩ := exists_nnreal_bound_of_compactSupport hf.continuous hK
  obtain ⟨CL,hCL⟩ := exists_nnreal_bound_of_compactSupport hLc hLK
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (T:ℝ))
  let H (r : ℝ) (w : _) := L (X r.toNNReal w)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    ((measure_mono (Ioc_subset_Icc_self (a := (0:ℝ)) (b := (T:ℝ)))).trans_lt
      (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)))).ne
  have h_joint : AEStronglyMeasurable (fun p => H p.1 p.2) ((volume : Measure ℝ).prod Q) :=
    aestronglyMeasurable_uncurry_realTime_of_aeContinuous (fun r w => L (X r w))
      (fun r => hLc.measurable.comp (hX_m r)) (hX_c.mono fun _ hw => hLc.comp hw)
  have hH : Integrable (fun p => H p.1 p.2) (ν.prod Q) :=
    (integrable_const (CL:ℝ)).mono'
      (h_joint.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
      (Eventually.of_forall fun p => hCL _)
  have hCompInt : Integrable (fun w => ∫ r, H r w ∂ν) Q :=
    hH.swap.integral_prod_left
  have hFInt : Integrable (fun w => f (X T w)) Q :=
    (integrable_const (Cf:ℝ)).mono' (hf.continuous.measurable.comp (hX_m T)).aestronglyMeasurable
      (Eventually.of_forall fun w => hCf _)
  have hR := integral_symmetricTestResidual_strictDoob D η x T hf hsym hK
  change (∫ w, f (X T w) - (∫ r, H r w ∂ν) ∂Q) = f x.val at hR
  rw [integral_sub hFInt hCompInt, hEval hf.continuous.measurable T le_rfl,
    ← integral_integral_swap hH] at hR
  have hGen :
      (∫ r in Ioc (0:ℝ) (T:ℝ), ∫ w, H r w ∂Q) =
        ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ y, L y.val ∂J.kernel r.toNNReal a := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact hEval hLc.measurable _ ((Real.toNNReal_le_iff_le_coe).mpr hr.2)
  rw [hGen] at hR
  linarith only [hR]

end ISDE.Finite
