module

public import GLNSpde.Draft.Gibbs
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Deterministic Brownian bridge decomposition for the logarithmic Gibbs
resampling in Proposition 2.13 of arXiv:2605.06429v1. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GLNSpde
open Draft

/-- The centered bridge, clipped after its deterministic terminal time. -/
def brownianBridgeResidual {Ω : Type} (T : Time) (B : Ω → Path ℝ) (u : Time) (ω : Ω) : ℝ :=
  B ω (min u T) - ((min u T : Time) : ℝ) / (T : ℝ) * B ω T

/-- The continuous compact-open path bundle of the centered bridge. -/
def brownianBridgeResidualPath {Ω : Type} (T : Time) (B : Ω → Path ℝ) (ω : Ω) : Path ℝ :=
  ⟨fun u => brownianBridgeResidual T B u ω,
    ((B ω).continuous.comp (continuous_id.min continuous_const)).sub
      (((NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _).mul
        continuous_const)⟩

theorem measurable_brownianBridgeResidualPath {Ω : Type} {mΩ : MeasurableSpace Ω}
    (T : Time) {B : Ω → Path ℝ} (hB : Measurable B) :
    Measurable (brownianBridgeResidualPath T B) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ((ContinuousMap.measurable_eval (min u T)).comp hB).sub
    (measurable_const.mul ((ContinuousMap.measurable_eval T).comp hB))

theorem brownianBridgeResidual_decompose {Ω : Type} (T : Time) (B : Ω → Path ℝ)
    (u : Time) (hu : u ≤ T) (ω : Ω) :
    B ω u = brownianBridgeResidual T B u ω + (u : ℝ) / (T : ℝ) * B ω T := by
  simp only [brownianBridgeResidual, min_eq_left hu, sub_add_cancel]

@[simp] theorem brownianBridgeResidual_terminal {Ω : Type} {T : Time} (hT : T ≠ 0)
    (B : Ω → Path ℝ) (ω : Ω) : brownianBridgeResidual T B T ω = 0 := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT
  simp [brownianBridgeResidual, hT']

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Ω → Path ℝ}

omit [IsProbabilityMeasure P] in
/-- The bridge's finite projections and the endpoint are jointly Gaussian.
The coefficient map uses the actual Brownian values at min(u,T) and T. -/
theorem brownianBridgeResidual_endpoint_isGaussianProcess
    (hB : IsBrownianReal (fun t ω => B ω t) P) (T : Time) :
    IsGaussianProcess (Sum.elim (brownianBridgeResidual T B)
      (fun _ : Unit => fun ω => B ω T)) P := by
  apply hB.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess
  rintro (u | ⟨⟩)
  · refine ⟨{min u T, T},
      (ContinuousLinearMap.proj (R := ℝ) (⟨min u T, by simp⟩ : ({min u T, T} : Finset Time))) -
        (((min u T : Time) : ℝ) / (T : ℝ)) •
          (ContinuousLinearMap.proj (R := ℝ) (⟨T, by simp⟩ : ({min u T, T} : Finset Time))), ?_⟩
    intro ω
    rfl
  · refine ⟨{T}, ContinuousLinearMap.proj (R := ℝ) (⟨T, by simp⟩ : ({T} : Finset Time)), ?_⟩
    intro ω
    rfl

/-- The centered bridge is uncorrelated with its actual terminal value. -/
theorem brownianBridgeResidual_endpoint_covariance
    (hB : IsBrownianReal (fun t ω => B ω t) P) {T : Time} (hT : T ≠ 0) (u : Time) :
    cov[brownianBridgeResidual T B u, (fun ω => B ω T); P] = 0 := by
  have hp (t : Time) : MemLp (fun ω => B ω t) 2 P :=
    (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  change cov[(fun ω => B ω (min u T) - ((min u T : Time) : ℝ) / (T : ℝ) * B ω T),
    (fun ω => B ω T); P] = 0
  rw [covariance_fun_sub_left (hp (min u T))
    ((hp T).const_mul _) (hp T), covariance_const_mul_left,
    hB.toIsPreBrownianReal.covariance_eval, hB.toIsPreBrownianReal.covariance_eval]
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT
  simp only [min_eq_left (min_le_right u T), min_self]
  field_simp
  ring

/-- Independence of the entire raw bridge process from the actual Brownian
endpoint follows from the jointly Gaussian finite projections. -/
theorem brownianBridgeResidual_raw_indep_endpoint
    (hB : IsBrownianReal (fun t ω => B ω t) P) {T : Time} (hT : T ≠ 0) :
    IndepFun (fun ω u => brownianBridgeResidual T B u ω) (fun ω => B ω T) P := by
  have hG := brownianBridgeResidual_endpoint_isGaussianProcess hB T
  have hraw := hG.indepFun_of_covariance_eq_zero
    (fun u => hG.aemeasurable (Sum.inl u)) (fun i => hG.aemeasurable (Sum.inr i))
    (fun u _ => brownianBridgeResidual_endpoint_covariance hB hT u)
  exact hraw.comp measurable_id (measurable_pi_apply ())

/-- The full centered bridge in the compact-open Borel path space is
independent of its terminal Brownian value. -/
theorem brownianBridgeResidualPath_indep_endpoint
    (hB : IsBrownianReal (fun t ω => B ω t) P) {T : Time} (hT : T ≠ 0) :
    IndepFun (brownianBridgeResidualPath T B) (fun ω => B ω T) P := by
  apply indep_of_indep_of_le_left (brownianBridgeResidual_raw_indep_endpoint hB hT)
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro u
  rw [MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun p : Time → ℝ => p u) (measurable_pi_apply u) rfl

/-- The actual joint bridge and endpoint measure factorizes, with the
endpoint having variance T. -/
theorem brownianBridgeResidualPath_endpoint_map
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B)
    {T : Time} (hT : T ≠ 0) :
    P.map (fun ω => (brownianBridgeResidualPath T B ω, B ω T)) =
      (P.map (brownianBridgeResidualPath T B)).prod (gaussianReal 0 T) := by
  have hTmeas : Measurable (fun ω => B ω T) := (ContinuousMap.measurable_eval T).comp hBm
  calc
    _ = (P.map (brownianBridgeResidualPath T B)).prod (P.map (fun ω => B ω T)) :=
      (brownianBridgeResidualPath_indep_endpoint hB hT).map_prod_eq_prod_map_map
        (measurable_brownianBridgeResidualPath T hBm).aemeasurable hTmeas.aemeasurable
    _ = _ := by rw [(hB.toIsPreBrownianReal.hasLaw_eval T).map_eq]

omit [IsProbabilityMeasure P] in
/-- The bridge starts at zero almost surely on the actual Brownian basis. -/
theorem brownianBridgeResidual_zero_ae
    (hB : IsBrownianReal (fun t ω => B ω t) P) (T : Time) :
    ∀ᵐ ω ∂P, brownianBridgeResidual T B 0 ω = 0 := by
  filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
  change B ω (min 0 T) - ((min 0 T : Time) : ℝ) / (T : ℝ) * B ω T = 0
  simp [hω]

/-- The covariance on a deterministic bridge window has the source's
standard unit Brownian normalization. -/
theorem brownianBridgeResidual_covariance
    (hB : IsBrownianReal (fun t ω => B ω t) P) {T : Time} (hT : T ≠ 0)
    (u v : Time) (hu : u ≤ T) (hv : v ≤ T) :
    cov[brownianBridgeResidual T B u, brownianBridgeResidual T B v; P] =
      (min u v : Time) - (u : ℝ) * (v : ℝ) / (T : ℝ) := by
  have hp (t : Time) : MemLp (fun ω => B ω t) 2 P :=
    (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  change cov[(fun ω => B ω (min u T) - ((min u T : Time) : ℝ) / (T : ℝ) * B ω T),
    (fun ω => B ω (min v T) - ((min v T : Time) : ℝ) / (T : ℝ) * B ω T); P] = _
  simp only [min_eq_left hu, min_eq_left hv]
  rw [covariance_fun_sub_fun_sub (hp u) ((hp T).const_mul _)
    (hp v) ((hp T).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    hB.toIsPreBrownianReal.covariance_eval, min_eq_left hu, min_eq_right hv, min_self]
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT
  field_simp
  ring



theorem brownianBridge_zero_eq_residual {Ω : Type} (T : Time) (B : Ω → Path ℝ)
    (ω : Ω) (u : Window 0 T) :
    brownianBridge 0 T 0 0 (B ω) u = brownianBridgeResidual T B u.val ω := by
  simp [brownianBridge, bridgeFraction, brownianBridgeResidual, min_eq_left u.property.2]

/-- The source bridge with arbitrary specified endpoints is the affine
interpolation plus exactly this centered Brownian residual. -/
theorem brownianBridge_eq_affine_residual {Ω : Type} (T : Time) (B : Ω → Path ℝ)
    (ω : Ω) (u : Window 0 T) (x y : ℝ) :
    brownianBridge 0 T x y (B ω) u =
      x + (u.val : ℝ) / (T : ℝ) * (y - x) + brownianBridgeResidual T B u.val ω := by
  simp only [brownianBridge, bridgeFraction, ContinuousMap.coe_mk, NNReal.coe_zero,
    sub_zero, tsub_zero, brownianBridgeResidual, min_eq_left u.property.2]
  ring

/-- Constant logarithmic drift disappears from the centered bridge
conditioned on the actual endpoint. -/
theorem logBrownian_eq_affine_endpoint_residual {Ω : Type} {T : Time} (hT : T ≠ 0)
    (B : Ω → Path ℝ) (ω : Ω) (u : Time) (hu : u ≤ T) (x μ : ℝ) :
    x + μ * (u : ℝ) + B ω u =
      x + (u : ℝ) / (T : ℝ) * ((x + μ * (T : ℝ) + B ω T) - x) +
        brownianBridgeResidual T B u ω := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT
  simp only [brownianBridgeResidual, min_eq_left hu]
  field_simp [hT']
  ring

end GLNSpde
