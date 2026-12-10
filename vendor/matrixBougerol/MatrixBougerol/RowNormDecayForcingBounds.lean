module

public import MatrixBougerol.RowNormDecayEnvelope
public import MatrixBougerol.HermitianForcingIntegral

/-! Actual source forcing coefficients inherit a fixed exponential rate
from a global matrix path envelope. All coefficient constants are explicit. -/

@[expose] public section

open Set Filter Matrix MeasureTheory
open scoped NNReal Topology BigOperators Matrix.Norms.L2Operator
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.Equation6CoordinateLipschitz

namespace MatrixBougerol.RowNormDecayForcingBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma forcing_entry_norm_le (A : Matrix n n ℂ) (r : Bool) (i j : n) :
    ‖entry r i j A‖ ≤ ‖(coordinatesLinear (n := n))‖ * ‖A‖ := by
  calc
    _ = ‖coordinatesLinear A (i,j,r)‖ := by cases r <;> rfl
    _ ≤ ‖coordinatesLinear A‖ := norm_le_pi_norm _ _
    _ ≤ _ := (coordinatesLinear (n := n)).le_opNorm _

lemma forcingDiffusion_norm_le (A : Matrix n n ℂ) (a : n × n × Bool) :
    ‖forcingDiffusion A a‖ ≤ ‖hermitianDirection a‖ * ‖A‖ ^ 2 := by
  calc
    _ ≤ ‖A * hermitianDirection a‖ * ‖Aᴴ‖ := norm_mul_le _ _
    _ ≤ (‖A‖ * ‖hermitianDirection a‖) * ‖Aᴴ‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose]; ring

lemma forcingDrift_norm_le (μ : ℝ) (A : Matrix n n ℂ) :
    ‖forcingDrift μ A‖ ≤ |Real.sqrt 2 * μ| * ‖A‖ ^ 2 := by
  rw [forcingDrift, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |Real.sqrt 2 * μ| * (‖A‖ * ‖Aᴴ‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _)
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose]; ring

lemma squared_envelope
    (M : ℝ≥0 → Matrix n n ℂ) (C c : ℝ)
    (hbound : ∀ t : ℝ≥0, ‖M t‖ ≤ C * Real.exp (-c * (t : ℝ))) (t : ℝ≥0) :
    ‖M t‖ ^ 2 ≤ C ^ 2 * Real.exp (-(2*c) * (t : ℝ)) := by
  have he : (Real.exp (-c * (t : ℝ))) ^ 2 = Real.exp (-(2*c) * (t : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simpa only [mul_pow, he] using pow_le_pow_left₀ (norm_nonneg _) (hbound t) 2

/-- Each actual real/imaginary Brownian forcing coefficient has twice the
matrix decay rate. The prefactor is nonnegative and depends only quadratically
on the matrix envelope constant. -/
theorem forcingDiffusion_entry_exponential_bound
    (M : ℝ≥0 → Matrix n n ℂ) (C c : ℝ)
    (hbound : ∀ t : ℝ≥0, ‖M t‖ ≤ C * Real.exp (-c * (t : ℝ)))
    (a : n × n × Bool) (r : Bool) (i j : n) (t : ℝ≥0) :
    ‖entry r i j (forcingDiffusion (M t) a)‖ ≤
      (‖(coordinatesLinear (n := n))‖ * ‖hermitianDirection a‖ * C^2) *
        Real.exp (-(2*c) * (t : ℝ)) := by
  calc
    _ ≤ ‖(coordinatesLinear (n := n))‖ * ‖forcingDiffusion (M t) a‖ := forcing_entry_norm_le _ _ _ _
    _ ≤ ‖(coordinatesLinear (n := n))‖ * (‖hermitianDirection a‖ * ‖M t‖^2) :=
      mul_le_mul_of_nonneg_left (forcingDiffusion_norm_le _ _) (norm_nonneg _)
    _ = (‖(coordinatesLinear (n := n))‖ * ‖hermitianDirection a‖) * ‖M t‖^2 := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (squared_envelope M C c hbound t)
        (mul_nonneg (norm_nonneg (coordinatesLinear (n := n))) (norm_nonneg (hermitianDirection a)))
      simpa only [mul_assoc] using h

/-- The actual ordinary forcing drift obeys the same doubled decay rate. -/
theorem forcingDrift_exponential_bound
    (M : ℝ≥0 → Matrix n n ℂ) (C c μ : ℝ)
    (hbound : ∀ t : ℝ≥0, ‖M t‖ ≤ C * Real.exp (-c * (t : ℝ))) (t : ℝ≥0) :
    ‖forcingDrift μ (M t)‖ ≤ (|Real.sqrt 2 * μ| * C^2) * Real.exp (-(2*c) * (t : ℝ)) := by
  exact (forcingDrift_norm_le μ (M t)).trans (by
    have h := mul_le_mul_of_nonneg_left (squared_envelope M C c hbound t) (abs_nonneg (Real.sqrt 2 * μ))
    simpa only [mul_assoc] using h)

/-- One actual almost-sure envelope controls every finite forcing diffusion
coordinate at the same doubled deterministic exponential rate. -/
theorem ae_forcingDiffusion_entries_exponential_envelope
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (c : ℝ)
    (hM : ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, ‖M t ω‖ ≤ C * Real.exp (-c * (t : ℝ))) :
    ∀ᵐ ω ∂P, ∃ D : ℝ, 0 ≤ D ∧ ∀ a : n × n × Bool, ∀ r i j (t : ℝ≥0),
      ‖entry r i j (forcingDiffusion (M t ω) a)‖ ≤ D * Real.exp (-(2*c) * (t : ℝ)) := by
  filter_upwards [hM] with ω h
  obtain ⟨C, _, hC⟩ := h
  let H := ∑ a : n × n × Bool, ‖hermitianDirection a‖
  refine ⟨‖(coordinatesLinear (n := n))‖ * H * C^2, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (sq_nonneg C)
  · intro a r i j t
    have ha : ‖hermitianDirection a‖ ≤ H :=
      Finset.single_le_sum (fun b _ => norm_nonneg (hermitianDirection b)) (Finset.mem_univ a)
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (norm_nonneg (coordinatesLinear (n := n)))) (sq_nonneg C)
    exact (forcingDiffusion_entry_exponential_bound (fun t => M t ω) C c hC a r i j t).trans
      (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)

end MatrixBougerol.RowNormDecayForcingBounds
