import GLNSpde.Stochastic.ContinuousMartingaleVectorItoBracket

/-! Pointwise bounds on stopped finite-vector Itô observations, using
only the deterministic caps of the bounded characteristics. -/

noncomputable section
open MeasureTheory Set LaguerreGeneral.Internal
open scoped Interval NNReal BigOperators

namespace GLNSpde

local notation "Time" => ℝ≥0

private theorem norm_intervalIntegral_le_horizon_of_bound (a : ℝ → ℝ) (C : ℝ≥0)
    (hC : ∀ r ≥ 0, ‖a r‖ ≤ (C : ℝ)) {u T : Time} (hu : u ≤ T) :
    ‖∫ r in (0 : ℝ)..(u : ℝ), a r‖ ≤ (C : ℝ) * (T : ℝ) := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (u : ℝ)) (f := a) (C := (C : ℝ)) fun r hr => by
      rw [uIoc_of_le u.coe_nonneg] at hr
      exact hC r hr.1.le
  rw [sub_zero, abs_of_nonneg u.coe_nonneg] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu) C.coe_nonneg)

variable {Ω ι : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable [Fintype ι] [DecidableEq ι]
variable {F : Filtration Time mΩ} {X : Time → Ω → ι → ℝ}

/-- A global cap on the test and its first two vector partials gives a
uniform pathwise cap on the residual through a deterministic horizon. -/
theorem norm_vectorItoResidual_le_horizon
    (D : BoundedContinuousSemimartingale F P X) (f : (ι → ℝ) → ℝ)
    (C₀ C₁ C₂ : ℝ≥0) (hC₀ : ∀ x, ‖f x‖ ≤ (C₀ : ℝ))
    (hC₁ : ∀ i x, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ))
    (hC₂ : ∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ))
    {u T : Time} (hu : u ≤ T) (p : Ω) :
    ‖vectorItoResidual D f u p‖ ≤
      2 * (C₀ : ℝ) + ((∑ i, (C₁ : ℝ) * (D.driftBound i : ℝ)) +
        (1/2 : ℝ) * ∑ i, ∑ j, (C₂ : ℝ) * (D.covarianceBound i j : ℝ)) * (T : ℝ) := by
  let I (i : ι) := ∫ r in (0 : ℝ)..(u : ℝ), vectorPartial f i (X r.toNNReal p) * D.drift i r p
  let J (i j : ι) := ∫ r in (0 : ℝ)..(u : ℝ), vectorSecondPartial f i j (X r.toNNReal p) * D.covariance i j r p
  have hI (i : ι) : ‖I i‖ ≤ (C₁ : ℝ) * (D.driftBound i : ℝ) * (T : ℝ) :=
    norm_intervalIntegral_le_horizon_of_bound _ (C₁ * D.driftBound i) (fun r hr => by
      rw [norm_mul, NNReal.coe_mul]
      exact mul_le_mul (hC₁ i _) (D.drift_bounded i p r hr) (norm_nonneg _) C₁.coe_nonneg) hu
  have hJ (i j : ι) : ‖J i j‖ ≤ (C₂ : ℝ) * (D.covarianceBound i j : ℝ) * (T : ℝ) :=
    norm_intervalIntegral_le_horizon_of_bound _ (C₂ * D.covarianceBound i j) (fun r hr => by
      rw [norm_mul, NNReal.coe_mul]
      exact mul_le_mul (hC₂ i j _) (D.covariance_bounded i j p r hr) (norm_nonneg _) C₂.coe_nonneg) hu
  have hIs : ‖∑ i, I i‖ ≤ ∑ i, (C₁ : ℝ) * (D.driftBound i : ℝ) * (T : ℝ) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hI i)
  have hJs₁ (i : ι) : ‖∑ j, J i j‖ ≤ ∑ j, (C₂ : ℝ) * (D.covarianceBound i j : ℝ) * (T : ℝ) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hJ i j)
  have hJs : ‖∑ i, ∑ j, J i j‖ ≤ ∑ i, ∑ j, (C₂ : ℝ) * (D.covarianceBound i j : ℝ) * (T : ℝ) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hJs₁ i)
  have hHalf : ‖(1/2 : ℝ) * ∑ i, ∑ j, J i j‖ ≤
      (1/2 : ℝ) * ∑ i, ∑ j, (C₂ : ℝ) * (D.covarianceBound i j : ℝ) * (T : ℝ) := by
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left hJs (by norm_num)
  change ‖(f (X u p) - f (X 0 p)) - ((∑ i, I i) + (1/2 : ℝ) * ∑ i, ∑ j, J i j)‖ ≤ _
  calc
    _ ≤ ((C₀ : ℝ) + (C₀ : ℝ)) + ((∑ i, (C₁ : ℝ) * (D.driftBound i : ℝ) * (T : ℝ)) +
        (1/2 : ℝ) * ∑ i, ∑ j, (C₂ : ℝ) * (D.covarianceBound i j : ℝ) * (T : ℝ)) :=
      (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hC₀ _) (hC₀ _))) ((norm_add_le _ _).trans (add_le_add hIs hHalf)))
    _ = _ := by simp only [← Finset.sum_mul]; ring

/-- The same deterministic bound holds for every capped observation time. -/
theorem norm_vectorItoResidual_min_le
    (D : BoundedContinuousSemimartingale F P X) (f : (ι → ℝ) → ℝ)
    (C₀ C₁ C₂ : ℝ≥0) (hC₀ : ∀ x, ‖f x‖ ≤ (C₀ : ℝ))
    (hC₁ : ∀ i x, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ))
    (hC₂ : ∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ))
    (t T : Time) (p : Ω) :
    ‖vectorItoResidual D f (min t T) p‖ ≤
      2 * (C₀ : ℝ) + ((∑ i, (C₁ : ℝ) * (D.driftBound i : ℝ)) +
        (1/2 : ℝ) * ∑ i, ∑ j, (C₂ : ℝ) * (D.covarianceBound i j : ℝ)) * (T : ℝ) :=
  norm_vectorItoResidual_le_horizon D f C₀ C₁ C₂ hC₀ hC₁ hC₂ (min_le_right t T) p

/-- The mixed bracket of two bounded-derivative observations is bounded
through the same deterministic horizon on all paths. -/
theorem norm_vectorItoMixedBracket_min_le
    (D : BoundedContinuousSemimartingale F P X) (f g : (ι → ℝ) → ℝ)
    (A B : ℝ≥0) (hA : ∀ i x, ‖vectorPartial f i x‖ ≤ (A : ℝ))
    (hB : ∀ j x, ‖vectorPartial g j x‖ ≤ (B : ℝ)) (t T : Time) (p : Ω) :
    ‖vectorItoMixedBracket D f g (min t T) p‖ ≤
      (∑ i, ∑ j, (A : ℝ) * (B : ℝ) * (D.covarianceBound i j : ℝ)) * (T : ℝ) := by
  let I (i j : ι) := ∫ r in (0 : ℝ)..(min t T : Time),
    (vectorPartial f i (X r.toNNReal p) * vectorPartial g j (X r.toNNReal p)) * D.covariance i j r p
  have hI (i j : ι) : ‖I i j‖ ≤ (A : ℝ) * (B : ℝ) * (D.covarianceBound i j : ℝ) * (T : ℝ) :=
    norm_intervalIntegral_le_horizon_of_bound _ (A * B * D.covarianceBound i j) (fun r hr => by
      rw [norm_mul, norm_mul, NNReal.coe_mul, NNReal.coe_mul]
      exact mul_le_mul (mul_le_mul (hA i _) (hB j _) (norm_nonneg _) A.coe_nonneg)
        (D.covariance_bounded i j p r hr) (norm_nonneg _) (mul_nonneg A.coe_nonneg B.coe_nonneg))
      (min_le_right t T)
  change ‖∑ i, ∑ j, I i j‖ ≤ _
  simp only [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hI i j))

end GLNSpde
