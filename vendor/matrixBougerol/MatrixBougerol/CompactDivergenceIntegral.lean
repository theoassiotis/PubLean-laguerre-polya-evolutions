module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Actual global compact-support divergence integration on real finite
vector spaces. The proof uses checked global integration by parts with the
constant factor1; only the relevant compactly supported products are required
to be integrable. No diffusion or invariant-measure claim is made. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace MatrixBougerol.CompactDivergenceIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] in
lemma integrable_fderiv_apply_of_compactSupport
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : E) :
    Integrable (fun x => fderiv ℝ f x v) μ :=
  ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ v)

/-- The actual ordinary integral of every directional derivative of a C1
compactly supported scalar function is zero, in any finite real Haar space. -/
theorem integral_fderiv_apply_eq_zero
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : E) :
    (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  have hfi : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport hc
  have hdi := integrable_fderiv_apply_of_compactSupport (μ := μ) f hf hc v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := fun _ : E => (1 : ℝ)) (g := f) (v := v)
    (by
      convert integrable_zero E ℝ μ using 1
      funext x
      simp only [fderiv_const_apply, zero_apply, zero_mul, Pi.zero_apply])
    (by simpa only [one_mul] using hdi) (by simpa only [one_mul] using hfi)
    (fun _ _ => differentiableAt_const 1) (fun x _ => hf.differentiable (by norm_num) x)
  simpa only [one_mul, fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero] using h

/-- Literal ordinary divergence in real coordinate directions. -/
noncomputable def coordinateDivergence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  ∑ i, (fderiv ℝ F x (Pi.single i 1)) i

/-- Every C1 compactly supported real vector field has actual global
zero divergence integral. Empty finite coordinate types are included. -/
theorem integral_coordinateDivergence_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → (ι → ℝ)) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    (∫ x : ι → ℝ, coordinateDivergence F x) = 0 := by
  classical
  have hci (i : ι) : HasCompactSupport (fun x => F x i) := by
    simpa only [Function.comp_def] using hc.comp_left (g := fun z : ι → ℝ => z i) rfl
  have hFi (i : ι) : ContDiff ℝ 1 (fun x => F x i) :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff.comp hF
  have he (i : ι) : (fun x => (fderiv ℝ F x (Pi.single i 1)) i) =
      fun x => fderiv ℝ (fun y => F y i) x (Pi.single i 1) := by
    funext x
    rw [fderiv_apply (hF.differentiable (by norm_num) x)]
    rfl
  have hi (i : ι) : Integrable (fun x => (fderiv ℝ F x (Pi.single i 1)) i) := by
    rw [he i]
    exact integrable_fderiv_apply_of_compactSupport _ (hFi i) (hci i) _
  change (∫ x : ι → ℝ, ∑ i, (fderiv ℝ F x (Pi.single i 1)) i) = 0
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [he i]
  exact integral_fderiv_apply_eq_zero _ (hFi i) (hci i) _

end MatrixBougerol.CompactDivergenceIntegral
