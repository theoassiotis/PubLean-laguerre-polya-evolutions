module

public import OrbitalBeta.Foundations.SwapSegmentLinear

/-! Actual continuous multilinear coefficients obtained by composing every
input with the swap segment and evaluating the output derivative on the root
direction. All parameter continuity is in the norm topology on coefficients. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

-- Definitional aliases of the existing Mathlib instances. These are local to
-- elaboration; they introduce no structure or global instance replacement.
local instance (n : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ((σ → ℂ) →L[ℂ] ℂ)) := inferInstance
local instance (n : ℕ) : NormedSpace ℂ
    (ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ((σ → ℂ) →L[ℂ] ℂ)) := inferInstance
local instance (n : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) := inferInstance
local instance (n : ℕ) : NormedSpace ℂ
    (ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) := inferInstance

/-- Evaluation of a derivative-valued coefficient on the root direction. -/
def swapRootCoefficientEvaluation (n : ℕ) (i j : σ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ((σ → ℂ) →L[ℂ] ℂ) →L[ℂ]
      ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ)
        ((σ → ℂ) →L[ℂ] ℂ)) => (ContinuousLinearMap.apply ℂ ℂ
        (Pi.single i 1-Pi.single j 1 : σ → ℂ)).compContinuousMultilinearMap q
      map_add' := by intros; ext m; rfl
      map_smul' := by intros; ext m; rfl }
    1 (by
      intro q
      rw [one_mul]
      apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg q)
      intro m
      change ‖q m (Pi.single i 1-Pi.single j 1)‖ ≤ ‖q‖ * ∏ k : Fin n, ‖m k‖
      calc
        _ ≤ ‖q m‖ * ‖(Pi.single i 1-Pi.single j 1 : σ → ℂ)‖ := (q m).le_opNorm _
        _ ≤ ‖q m‖ := mul_le_of_le_one_right (norm_nonneg _) (norm_swapRootDirection_le i j)
        _ ≤ ‖q‖ * ∏ k : Fin n, ‖m k‖ := q.le_opNorm m)

@[simp] theorem swapRootCoefficientEvaluation_apply (n : ℕ) (i j : σ)
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ((σ → ℂ) →L[ℂ] ℂ))
    (m : Fin n → σ → ℂ) :
    swapRootCoefficientEvaluation n i j q m = q m (Pi.single i 1-Pi.single j 1) := rfl

theorem norm_swapRootCoefficientEvaluation_le (n : ℕ) (i j : σ) :
    ‖swapRootCoefficientEvaluation n i j‖ ≤ 1 := by
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- A genuine continuous linear coefficient operator: precompose all n inputs
with the actual swap segment and evaluate the output on its root direction. -/
def swapSegmentCoefficientOperator (n : ℕ) (i j : σ) (t : ℝ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ((σ → ℂ) →L[ℂ] ℂ) →L[ℂ]
      ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ :=
  (swapRootCoefficientEvaluation n i j).comp
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n => swapSegmentLinear i j t))

@[simp] theorem swapSegmentCoefficientOperator_apply (n : ℕ) (i j : σ) (t : ℝ)
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ((σ → ℂ) →L[ℂ] ℂ))
    (m : Fin n → σ → ℂ) :
    swapSegmentCoefficientOperator n i j t q m =
      q (fun k => swapSegment i j (m k) t) (Pi.single i 1-Pi.single j 1) := by
  simp [swapSegmentCoefficientOperator]

/-- Parameter continuity holds for the whole coefficient operator in operator norm. -/
theorem continuous_swapSegmentCoefficientOperator (n : ℕ) (i j : σ) :
    Continuous (swapSegmentCoefficientOperator n i j) := by
  have hpre : Continuous (fun t : ℝ =>
      ContinuousMultilinearMap.compContinuousLinearMapL
        (F := (σ → ℂ) →L[ℂ] ℂ) (fun _ : Fin n => swapSegmentLinear i j t)) := by
    exact (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ
      (fun _ : Fin n => σ → ℂ) (fun _ : Fin n => σ → ℂ)
      ((σ → ℂ) →L[ℂ] ℂ)).cont.comp
        (continuous_pi (fun _ => continuous_swapSegmentLinear i j))
  exact continuous_const.clm_comp hpre

/-- The coefficient operator is a contraction uniformly on the unit interval. -/
theorem norm_swapSegmentCoefficientOperator_le (n : ℕ) (i j : σ) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖swapSegmentCoefficientOperator n i j t‖ ≤ 1 := by
  have hprod : (∏ _k : Fin n, ‖swapSegmentLinear i j t‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => norm_swapSegmentLinear_le i j t ht)
  calc
    _ ≤ ‖swapRootCoefficientEvaluation n i j‖ *
        ‖ContinuousMultilinearMap.compContinuousLinearMapL
          (F := (σ → ℂ) →L[ℂ] ℂ) (fun _ : Fin n => swapSegmentLinear i j t)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (∏ _k : Fin n, ‖swapSegmentLinear i j t‖) := mul_le_mul
      (norm_swapRootCoefficientEvaluation_le n i j)
      (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le _ _)
      (norm_nonneg _) zero_le_one
    _ ≤ 1 := by simpa only [one_mul] using hprod

/-- Applied to any actual coefficient, the segment coefficient has no larger norm. -/
theorem norm_swapSegmentCoefficientOperator_apply_le (n : ℕ) (i j : σ) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ((σ → ℂ) →L[ℂ] ℂ)) :
    ‖swapSegmentCoefficientOperator n i j t q‖ ≤ ‖q‖ := by
  exact ((swapSegmentCoefficientOperator n i j t).le_opNorm q).trans
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (norm_swapSegmentCoefficientOperator_le n i j t ht) (norm_nonneg q)))

/-- In particular, each fixed coefficient varies continuously in the parameter. -/
theorem continuous_swapSegmentCoefficient (n : ℕ) (i j : σ)
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ((σ → ℂ) →L[ℂ] ℂ)) :
    Continuous (fun t : ℝ => swapSegmentCoefficientOperator n i j t q) :=
  (continuous_swapSegmentCoefficientOperator n i j).clm_apply continuous_const

end OrbitalBeta.Foundations
