import ISDE.Intertwiners.FellerMeasurability
import ISDE.Intertwiners.C0Dual
import ISDE.Intertwiners.LaplaceResolvent
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The Feller condition used in the statement model is pointwise at
time zero. It implies norm-strong continuity on C₀. The time integrals
give a dense subspace on which a shift bound proves norm convergence. -/

open Filter MeasureTheory Set
open scoped Interval NNReal Topology ZeroAtInfty

namespace ISDE

private theorem dense_submodule_of_trivial_annihilator
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (D : Submodule ℝ V)
    (hD : ∀ F : V →L[ℝ] ℝ, (∀ f ∈ D, F f = 0) → F = 0) : Dense (D : Set V) := by
  let Q := D.topologicalClosure
  by_contra h
  obtain ⟨f, hf⟩ : ∃ f, f ∉ (Q : Set V) := by
    change ¬ ∀ f, f ∈ closure (D : Set V) at h
    exact not_forall.mp h
  letI : IsClosed (Q : Set V) := D.isClosed_topologicalClosure
  have hne : ‖Q.mkQL f‖ ≠ 0 := by
    intro hzero
    exact hf (QuotientAddGroup.norm_mk_eq_zero.mp hzero)
  obtain ⟨F, _, hF⟩ := exists_dual_vector ℝ (Q.mkQL f) hne
  have hz : F.comp Q.mkQL = 0 := by
    apply hD
    intro u hu
    have hQu : u ∈ Q := D.le_topologicalClosure hu
    change F (Q.mkQL u) = 0
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero (p := Q)).mpr hQu, map_zero]
  exact hne (hF.symm.trans (congrArg (fun G : V →L[ℝ] ℝ => G f) hz))

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [T2Space E] [SecondCountableTopology E] [LocallyCompactSpace E]
variable {P : MarkovSemigroup E} (hP : IsFeller P)

private theorem intervalIntegrable_operator (f : C₀(E, ℝ)) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => hP.operator s.toNNReal f) volume a b := by
  rw [intervalIntegrable_iff]
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ι a b)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono uIoc_subset_uIcc).trans_lt
      (isCompact_uIcc.measure_lt_top (μ := (volume : Measure ℝ)))).ne
  exact (integrable_const ‖f‖).mono' (hP.aestronglyMeasurable_operator_toNNReal f _)
    (Eventually.of_forall fun t => hP.norm_operator_apply_le t.toNNReal f)

private noncomputable def timeIntegral (r : Time) (f : C₀(E, ℝ)) : C₀(E, ℝ) :=
  ∫ s in 0..(r : ℝ), hP.operator s.toNNReal f

private theorem operator_timeIntegral (r t : Time) (f : C₀(E, ℝ)) :
    hP.operator t (timeIntegral hP r f) =
      ∫ s in (t : ℝ)..(t : ℝ)+(r : ℝ), hP.operator s.toNNReal f := by
  let u (s : ℝ) := hP.operator s.toNNReal f
  rw [timeIntegral, ← (hP.operator t).intervalIntegral_comp_comm (intervalIntegrable_operator hP f _ _)]
  have ht := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := (r : ℝ)) u (t : ℝ)
  rw [zero_add, add_comm (r : ℝ) (t : ℝ)] at ht
  change (∫ s in 0..(r : ℝ), hP.operator t (u s)) = ∫ s in (t : ℝ)..(t : ℝ)+(r : ℝ), u s
  rw [← ht]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le r.coe_nonneg] at hs
  have hs₀ : 0 ≤ s := hs.1
  change hP.operator t (hP.operator s.toNNReal f) = hP.operator (s+(t : ℝ)).toNNReal f
  rw [Real.toNNReal_add hs₀ t.coe_nonneg, Real.toNNReal_coe, add_comm s.toNNReal,
    hP.operator_add, ContinuousLinearMap.comp_apply]

private theorem norm_operator_timeIntegral_sub (r t : Time) (f : C₀(E, ℝ)) :
    ‖hP.operator t (timeIntegral hP r f) - timeIntegral hP r f‖ ≤ (t : ℝ) * (2 * ‖f‖) := by
  let u (s : ℝ) := hP.operator s.toNNReal f
  let a := (r : ℝ)
  let b := (t : ℝ)
  have hb₀ : 0 ≤ b := t.coe_nonneg
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_operator hP f 0 b) (intervalIntegrable_operator hP f b (b+a))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_operator hP f 0 a) (intervalIntegrable_operator hP f a (a+b))
  rw [show b+a = a+b by ring] at h₁
  have he : (∫ s in b..a+b, u s) - (∫ s in 0..a, u s) =
      (∫ s in a..a+b, u s) - (∫ s in 0..b, u s) := by
    calc
      _ = ((∫ s in 0..b, u s) + (∫ s in b..a+b, u s)) - (∫ s in 0..a, u s) - (∫ s in 0..b, u s) := by abel
      _ = ((∫ s in 0..a, u s) + (∫ s in a..a+b, u s)) - (∫ s in 0..a, u s) - (∫ s in 0..b, u s) := by
        rw [h₁, h₂]
      _ = _ := by abel
  have hbound (c d : ℝ) : ‖∫ s in c..d, u s‖ ≤ ‖f‖ * |d-c| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hP.norm_operator_apply_le _ _)
  rw [operator_timeIntegral, timeIntegral]
  change ‖(∫ s in b..b+a, u s) - (∫ s in 0..a, u s)‖ ≤ b * (2 * ‖f‖)
  rw [show b+a = a+b by ring, he]
  refine (norm_sub_le _ _).trans ((add_le_add (hbound a (a+b)) (hbound 0 b)).trans ?_)
  rw [add_sub_cancel_left, sub_zero, abs_of_nonneg hb₀]
  ring_nf
  exact le_rfl

private theorem tendsto_dual_operator_zero (F : C₀(E, ℝ) →L[ℝ] ℝ) (f : C₀(E, ℝ)) :
    Tendsto (fun t => F (hP.operator t f)) (𝓝 0) (𝓝 (F f)) := by
  obtain ⟨μ, ν, hμ, hν, _, _, hF⟩ := exists_finite_regular_integral_sub F
  letI := hμ
  letI := hν
  have ht (ρ : Measure E) [IsFiniteMeasure ρ] :
      Tendsto (fun t => ∫ x, hP.operator t f x ∂ρ) (𝓝 0) (𝓝 (∫ x, f x ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := ρ) (fun _ => ‖f‖)
      (Eventually.of_forall fun t => (hP.operator t f).continuous.measurable.aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun x =>
        ((hP.operator t f).toBCF.norm_coe_le_norm x).trans (hP.norm_operator_apply_le t f))
      (integrable_const _) (Eventually.of_forall fun x => ?_)
    simpa only [hP.operator_apply] using hP.2 f x
  simp_rw [hF]
  exact (ht μ).sub (ht ν)

private def strongAtZeroSubmodule : Submodule ℝ C₀(E, ℝ) where
  carrier := {f | Tendsto (fun t => hP.operator t f) (𝓝 0) (𝓝 f)}
  zero_mem' := by simp
  add_mem' hf hg := by
    change Tendsto _ (𝓝 0) (𝓝 _) at hf hg ⊢
    simpa only [map_add] using hf.add hg
  smul_mem' r f hf := by
    change Tendsto _ (𝓝 0) (𝓝 _) at hf ⊢
    simpa only [map_smul] using hf.const_smul r

private theorem timeIntegral_mem_strongAtZero (r : Time) (f : C₀(E, ℝ)) :
    timeIntegral hP r f ∈ strongAtZeroSubmodule hP := by
  change Tendsto (fun t => hP.operator t (timeIntegral hP r f)) (𝓝 0) (𝓝 (timeIntegral hP r f))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => norm_operator_timeIntegral_sub hP r t f) ?_
  simpa only [NNReal.coe_zero, zero_mul] using (NNReal.continuous_coe.tendsto 0).mul_const (2 * ‖f‖)

private theorem dense_strongAtZero : Dense (strongAtZeroSubmodule hP : Set C₀(E, ℝ)) := by
  apply dense_submodule_of_trivial_annihilator
  intro F hF
  ext f
  change F f = 0
  let u (s : ℝ) := hP.operator s.toNNReal f
  have hg (r : Time) : F (timeIntegral hP r f) = 0 := hF _ (timeIntegral_mem_strongAtZero hP r f)
  have hc : ContinuousAt (fun s => F (u s)) 0 := by
    have h : Tendsto Real.toNNReal (𝓝 (0 : ℝ)) (𝓝 (0 : Time)) := by
      simpa only [Real.toNNReal_zero] using continuous_real_toNNReal.tendsto 0
    simpa only [ContinuousAt, u, Function.comp_def, Real.toNNReal_zero, hP.operator_zero,
      ContinuousLinearMap.id_apply] using (tendsto_dual_operator_zero hP F f).comp h
  have hm : AEStronglyMeasurable (fun s => F (u s)) volume :=
    F.continuous.comp_aestronglyMeasurable (hP.aestronglyMeasurable_operator_toNNReal f volume)
  have hi : IntervalIntegrable (fun s => F (u s)) volume 0 0 := IntervalIntegrable.refl
  have hderiv := intervalIntegral.integral_hasDerivAt_right hi hm.stronglyMeasurableAtFilter hc
  have ht := hderiv.tendsto_slope_zero_right
  have hu₀ : F (u 0) = F f := by simp [u, hP.operator_zero]
  simp only [zero_add, intervalIntegral.integral_same, sub_zero, hu₀] at ht
  have he : (fun s : ℝ => s⁻¹ • (∫ x in 0..s, F (u x))) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
    change 0 < s at hs
    rw [F.intervalIntegral_comp_comm (intervalIntegrable_operator hP f 0 s)]
    have hv := hg s.toNNReal
    rw [timeIntegral, Real.coe_toNNReal s hs.le] at hv
    change s⁻¹ • F (∫ x in 0..s, hP.operator x.toNNReal f) = 0
    rw [hv, smul_zero]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)

/-- The pointwise Feller condition is norm-strong at zero on each C₀ test. -/
theorem IsFeller.tendsto_operator_zero_norm (f : C₀(E, ℝ)) :
    Tendsto (fun t => hP.operator t f) (𝓝 0) (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp (dense_strongAtZero hP f)
    (ε / 3) (by positivity)
  have hdiff : ‖f-g‖ < ε/3 := by rwa [dist_eq_norm] at hdist
  have ht := Metric.tendsto_nhds.mp (show Tendsto (fun t => hP.operator t g) (𝓝 0) (𝓝 g) from hg)
    (ε/3) (by positivity)
  filter_upwards [ht] with t htg
  have hcon : dist (hP.operator t f) (hP.operator t g) < ε/3 := by
    rw [dist_eq_norm, ← map_sub]
    exact (hP.norm_operator_apply_le t (f-g)).trans_lt hdiff
  have hgf : dist g f < ε/3 := by simpa only [dist_comm] using hdist
  have htriangle := (dist_triangle (hP.operator t f) (hP.operator t g) f).trans
    (add_le_add le_rfl (dist_triangle (hP.operator t g) g f))
  linarith

/-- Norm continuity of each Feller orbit for all nonnegative times. -/
theorem IsFeller.continuous_operator (f : C₀(E, ℝ)) :
    Continuous (fun t => hP.operator t f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let d (s : Time) := |(s : ℝ)-(t : ℝ)|.toNNReal
  have hd : Continuous d := continuous_real_toNNReal.comp (NNReal.continuous_coe.sub continuous_const).abs
  have hd₀ : d t = 0 := by simp [d]
  have hdt : Tendsto d (𝓝 t) (𝓝 0) := hd₀ ▸ hd.tendsto t
  have hb (s : Time) : ‖hP.operator s f - hP.operator t f‖ ≤ ‖hP.operator (d s) f - f‖ := by
    rcases le_total t s with hs | hs
    · have he : t + d s = s := by
        apply NNReal.eq
        have hn : (0 : ℝ) ≤ (s : ℝ)-(t : ℝ) := sub_nonneg.mpr hs
        rw [NNReal.coe_add]
        simp only [d, abs_of_nonneg hn, Real.coe_toNNReal _ hn]
        ring
      have hv := (congrArg (fun v : Time => hP.operator v f) he).symm.trans
        (DFunLike.congr_fun (hP.operator_add t (d s)) f)
      rw [hv, ContinuousLinearMap.comp_apply, ← map_sub]
      exact hP.norm_operator_apply_le _ _
    · have he : s + d s = t := by
        apply NNReal.eq
        have hn : (s : ℝ)-(t : ℝ) ≤ 0 := sub_nonpos.mpr hs
        rw [NNReal.coe_add]
        simp only [d, abs_of_nonpos hn, Real.coe_toNNReal _ (neg_nonneg.mpr hn)]
        ring
      have hv := (congrArg (fun v : Time => hP.operator v f) he).symm.trans
        (DFunLike.congr_fun (hP.operator_add s (d s)) f)
      rw [norm_sub_rev, hv, ContinuousLinearMap.comp_apply, ← map_sub]
      exact hP.norm_operator_apply_le _ _
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) hb
    ((tendsto_iff_norm_sub_tendsto_zero.mp (hP.tendsto_operator_zero_norm f)).comp hdt)

/-- The checked resolvent for the C₀ semigroup of a Feller kernel family. -/
noncomputable def IsFeller.generatorResolvent_one : GeneratorResolvent hP.operator 1 :=
  ISDE.generatorResolvent_one hP.operator hP.norm_operator_apply_le hP.continuous_operator
    hP.operator_add hP.operator_zero

theorem IsFeller.norm_generatorResolvent_one_apply_le (f : C₀(E, ℝ)) :
    ‖hP.generatorResolvent_one.map f‖ ≤ ‖f‖ :=
  ISDE.norm_generatorResolvent_one_apply_le hP.operator hP.norm_operator_apply_le
    hP.continuous_operator hP.operator_add hP.operator_zero f

end ISDE
