import ISDE.Intertwiners.GeneratorCore
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The Laplace resolvent at parameter one for a strongly continuous
contraction semigroup. This is the needed case of the shifted generator
inverse in the core argument. -/

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace ISDE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable (P : Time → V →L[ℝ] V)
variable (hC : ∀ t x, ‖P t x‖ ≤ ‖x‖)
variable (hCont : ∀ x, Continuous (fun t => P t x))

private noncomputable def laplaceIntegrand (x : V) (t : ℝ) : V :=
  Real.exp (-t) • P t.toNNReal x

include hCont in
private theorem continuous_laplaceIntegrand (x : V) : Continuous (laplaceIntegrand P x) :=
  Real.continuous_exp.comp continuous_neg |>.smul ((hCont x).comp continuous_real_toNNReal)

include hC in
private theorem norm_laplaceIntegrand_le (x : V) (t : ℝ) :
    ‖laplaceIntegrand P x t‖ ≤ ‖x‖ * Real.exp (-t) := by
  rw [laplaceIntegrand, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm ‖x‖]
  exact mul_le_mul_of_nonneg_left (hC _ _) (Real.exp_pos _).le

include hC hCont in
private theorem integrableOn_laplaceIntegrand (x : V) (a : ℝ) :
    IntegrableOn (laplaceIntegrand P x) (Ioi a) :=
  ((integrableOn_exp_neg_Ioi a).const_mul ‖x‖).mono'
    (continuous_laplaceIntegrand P hCont x).aestronglyMeasurable
    (Eventually.of_forall (norm_laplaceIntegrand_le P hC x))

private noncomputable def laplaceLinearMap : V →ₗ[ℝ] V where
  toFun x := ∫ t in Ioi 0, laplaceIntegrand P x t
  map_add' a b := by
    simp only [laplaceIntegrand, map_add, smul_add]
    exact integral_add (integrableOn_laplaceIntegrand P hC hCont a 0)
      (integrableOn_laplaceIntegrand P hC hCont b 0)
  map_smul' r a := by
    simp only [laplaceIntegrand, RingHom.id_apply, map_smul, smul_comm (Real.exp (-_)) r, integral_smul]

private theorem norm_laplaceLinearMap_le (x : V) : ‖laplaceLinearMap P hC hCont x‖ ≤ ‖x‖ := by
  change ‖∫ t in Ioi 0, laplaceIntegrand P x t‖ ≤ _
  calc
    _ ≤ ∫ t in Ioi 0, ‖x‖ * Real.exp (-t) :=
      norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul ‖x‖)
        (Eventually.of_forall (norm_laplaceIntegrand_le P hC x))
    _ = ‖x‖ := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

private noncomputable def laplaceMap : V →L[ℝ] V :=
  (laplaceLinearMap P hC hCont).mkContinuous 1 fun x => by
    simpa only [one_mul] using norm_laplaceLinearMap_le P hC hCont x

private theorem integral_Ioi_translate (f : ℝ → V) (s : ℝ) :
    (∫ t in Ioi 0, f (t+s)) = ∫ t in Ioi s, f t := by
  let e := MeasurableEquiv.addRight s
  have hpre : e ⁻¹' Ioi s = Ioi (0 : ℝ) := by
    ext x
    change s < x+s ↔ 0 < x
    constructor <;> intro hx <;> linarith
  have h := (measurePreserving_add_right (volume : Measure ℝ) s).restrict_preimage_emb
    e.measurableEmbedding (Ioi s)
  change MeasurePreserving e (volume.restrict (e ⁻¹' Ioi s)) (volume.restrict (Ioi s)) at h
  rw [hpre] at h
  exact h.integral_comp' f

variable (hAdd : ∀ s t, P (s+t) = (P s).comp (P t))
variable (hZero : P 0 = ContinuousLinearMap.id ℝ V)

include hAdd in
private theorem semigroup_laplaceMap (s : Time) (x : V) :
    P s (laplaceMap P hC hCont x) =
      Real.exp (s : ℝ) • (laplaceMap P hC hCont x -
        ∫ t in 0..(s : ℝ), laplaceIntegrand P x t) := by
  have hs : 0 ≤ (s : ℝ) := s.coe_nonneg
  have hsplit : (∫ t in Ioi 0, laplaceIntegrand P x t) =
      (∫ t in 0..(s : ℝ), laplaceIntegrand P x t) + ∫ t in Ioi (s : ℝ), laplaceIntegrand P x t := by
    rw [intervalIntegral.integral_of_le hs, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_laplaceIntegrand P hC hCont x 0).mono_set Ioc_subset_Ioi_self)
      (integrableOn_laplaceIntegrand P hC hCont x _), Ioc_union_Ioi_eq_Ioi hs]
  change P s (∫ t in Ioi 0, laplaceIntegrand P x t) =
    Real.exp (s : ℝ) • ((∫ t in Ioi 0, laplaceIntegrand P x t) -
      ∫ t in 0..(s : ℝ), laplaceIntegrand P x t)
  rw [← (P s).integral_comp_comm (integrableOn_laplaceIntegrand P hC hCont x 0), hsplit,
    add_sub_cancel_left, ← integral_Ioi_translate (laplaceIntegrand P x) (s : ℝ), ← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 ≤ t := le_of_lt ht
  rw [laplaceIntegrand, map_smul, laplaceIntegrand, Real.toNNReal_add ht' hs,
    Real.toNNReal_coe, add_comm t.toNNReal, hAdd, ContinuousLinearMap.comp_apply,
    smul_smul, ← Real.exp_add]
  congr 1
  ring

/-- Coercion from nonnegative to real time preserves the right-hand limit at zero. -/
theorem tendsto_coe_time_zero_right :
    Tendsto ((↑) : Time → ℝ) (𝓝[>] (0 : Time)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
  · have ht : ∀ᶠ t : Time in 𝓝[>] (0 : Time), t ∈ Ioi (0 : Time) := self_mem_nhdsWithin
    exact ht.mono fun _ ht => NNReal.coe_pos.mpr ht

include hAdd hZero in
private theorem hasGeneratorValue_laplaceMap (x : V) :
    HasGeneratorValue P (laplaceMap P hC hCont x) (laplaceMap P hC hCont x - x) := by
  let F := laplaceIntegrand P x
  have hF : Continuous F := continuous_laplaceIntegrand P hCont x
  have hF₀ : F 0 = x := by simp [F, laplaceIntegrand, hZero]
  have hPrim := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0)
    (hF.intervalIntegrable _ _) hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hMean := hPrim.tendsto_slope_zero_right
  simp only [zero_add, intervalIntegral.integral_same, sub_zero, hF₀] at hMean
  have hExp := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  simp only [zero_add, Real.exp_zero, smul_eq_mul] at hExp
  have hMean' := hMean.comp tendsto_coe_time_zero_right
  have hExp' := hExp.comp tendsto_coe_time_zero_right
  have hE : Tendsto (fun t : Time => Real.exp (t : ℝ)) (𝓝[>] (0 : Time)) (𝓝 1) := by
    have ht := (Real.continuous_exp.tendsto 0).comp
      (tendsto_coe_time_zero_right.mono_right nhdsWithin_le_nhds)
    rw [Real.exp_zero] at ht
    exact ht
  have hlim := (hExp'.smul (tendsto_const_nhds (x := laplaceMap P hC hCont x))).sub (hE.smul hMean')
  simp only [one_smul] at hlim
  refine hlim.congr' ?_
  filter_upwards with t
  rw [semigroup_laplaceMap P hC hCont hAdd]
  change (((t : ℝ)⁻¹ * (Real.exp (t : ℝ) - 1)) • laplaceMap P hC hCont x -
      Real.exp (t : ℝ) • ((t : ℝ)⁻¹ • ∫ s in 0..(t : ℝ), F s)) =
    (t : ℝ)⁻¹ • (Real.exp (t : ℝ) • (laplaceMap P hC hCont x - ∫ s in 0..(t : ℝ), F s) -
      laplaceMap P hC hCont x)
  module

include hC in
private theorem norm_le_norm_sub_generator {f g : V} (hg : HasGeneratorValue P f g) :
    ‖f‖ ≤ ‖f-g‖ := by
  have hlim := ((tendsto_const_nhds (x := f)).sub hg).norm
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : Time))] with t ht
  have ht' : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  let Δ := (t : ℝ)⁻¹ • (P t f - f)
  change ‖f‖ ≤ ‖f - Δ‖
  have hΔ : (t : ℝ) • Δ = P t f - f := by
    change (t : ℝ) • ((t : ℝ)⁻¹ • (P t f - f)) = _
    rw [smul_smul, mul_inv_cancel₀ ht'.ne', one_smul]
  have he : (1 + (t : ℝ)) • f = P t f + (t : ℝ) • (f - Δ) := by
    rw [add_smul, one_smul, smul_sub, hΔ]
    abel
  have hnorm := (norm_add_le (P t f) ((t : ℝ) • (f - Δ))).trans
    (add_le_add (hC t f) le_rfl)
  rw [← he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    norm_smul, Real.norm_eq_abs, abs_of_pos ht'] at hnorm
  apply le_of_mul_le_mul_left _ ht'
  linarith

include hAdd hZero in
/-- A strongly continuous contraction semigroup has a bounded inverse of
one minus its generator, given by integration against exponential time. -/
noncomputable def generatorResolvent_one : GeneratorResolvent P 1 where
  map := laplaceMap P hC hCont
  hasValue x := by
    simpa only [one_smul] using hasGeneratorValue_laplaceMap P hC hCont hAdd hZero x
  recover {f g} hf := by
    let y := f - g
    let r := laplaceMap P hC hCont y
    have hr : HasGeneratorValue P r (r-y) := hasGeneratorValue_laplaceMap P hC hCont hAdd hZero y
    have hd : HasGeneratorValue P (f-r) (g-(r-y)) := by
      simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hr.smul (-1 : ℝ))
    have he : g-(r-y) = f-r := by dsimp only [y]; abel
    rw [he] at hd
    have hn := norm_le_norm_sub_generator P hC hd
    rw [sub_self, norm_zero, norm_le_zero_iff] at hn
    simpa only [one_smul] using (sub_eq_zero.mp hn).symm

include hAdd hZero in
theorem norm_generatorResolvent_one_apply_le (x : V) :
    ‖(generatorResolvent_one P hC hCont hAdd hZero).map x‖ ≤ ‖x‖ :=
  norm_laplaceLinearMap_le P hC hCont x

include hC hCont in
/-- The exponential-time integrand of the shift-one resolvent is integrable. -/
theorem integrableOn_generatorResolvent_one_integrand (x : V) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) • P t.toNNReal x) (Ioi 0) :=
  integrableOn_laplaceIntegrand P hC hCont x 0

include hAdd hZero in
/-- The resolvent at shift one as an exponential-time integral of the orbit. -/
theorem generatorResolvent_one_apply_eq_integral (x : V) :
    (generatorResolvent_one P hC hCont hAdd hZero).map x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) • P t.toNNReal x := rfl

end ISDE
