import GLNSpde.Entire.HuaPickrellSquareMassRemoval
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Probability interfaces for the normalized error in (74) of
arXiv:2605.06429v1. -/

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace GLNSpde
open Draft

/-- A rank-uniform second-moment bound suffices for convergence in
probability of the normalized martingale term. -/
theorem hpNormalizedError_tendstoInMeasure_of_uniform_secondMoment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (MG : ℕ → Ω → ℝ) {C : ℝ}
    (hIntegrable : ∀ K, Integrable (fun ω => MG K ω ^ 2) μ)
    (hMoment : ∀ K, (∫ ω, MG K ω ^ 2 ∂μ) ≤ C) :
    TendstoInMeasure μ (fun (K : ℕ) ω => MG K ω / (K : ℝ)) atTop (fun _ => 0) := by
  refine (tendstoInMeasure_iff_measureReal_norm).mpr ?_
  intro ε hε
  have hUb : Tendsto (fun K : ℕ => (C / ε ^ 2) * (1 / (K : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (Nat.succ_ne_zero 1), mul_zero] using
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul (C / ε ^ 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun K : ℕ => μ.real {ω | ε ≤ ‖MG K ω / (K : ℝ) - (0 : ℝ)‖})
    tendsto_const_nhds hUb
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
    have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hK)
    have he :
        {ω | ε ≤ ‖MG K ω / (K : ℝ) - (0 : ℝ)‖} =
          {ω | (ε * (K : ℝ)) ^ 2 ≤ MG K ω ^ 2} := by
      ext ω
      simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos hk, le_div_iff₀ hk]
      rw [← sq_abs (MG K ω)]
      exact (sq_le_sq₀ (mul_nonneg hε.le hk.le) (abs_nonneg _)).symm
    rw [he]
    have ht := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => sq_nonneg (MG K ω)) (hIntegrable K) ((ε * (K : ℝ)) ^ 2)
    have h0 : 0 < (ε * (K : ℝ)) ^ 2 := pow_pos (mul_pos hε hk) _
    calc
      _ ≤ C / (ε * (K : ℝ)) ^ 2 := (le_div_iff₀ h0).mpr (by
        rw [mul_comm]
        exact ht.trans (hMoment K))
      _ = _ := by
        field_simp

/-- Fixed-window removal with convergence in probability of the
normalized martingale term. -/
theorem ae_hpSquareMass_timeIntegral_eq_zero_of_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (sRe : ℝ)
    (P : Ω → Path Upsilon) (MG : ℕ → Ω → ℝ) (T : Time)
    (hBound : ∀ᵐ ω ∂μ, ∀ᶠ K : ℕ in atTop,
      (K : ℝ) * timeIntegral (fun t => hpSquareMassExcess (P ω t)) T ≤
        hpSquareMassUpperBound sRe (P ω) (MG K ω) K T)
    (hMG : TendstoInMeasure μ (fun (K : ℕ) ω => MG K ω / (K : ℝ)) atTop (fun _ => 0)) :
    ∀ᵐ ω ∂μ, timeIntegral (fun t => hpSquareMassExcess (P ω t)) T = 0 := by
  obtain ⟨N, hN, hSeq⟩ := hMG.exists_seq_tendsto_ae
  filter_upwards [hBound, hSeq] with ω hω hm
  exact hpSquareMass_timeIntegral_eq_zero_of_bound_along sRe (P ω) (fun K => MG K ω) T
    hω hN.tendsto_atTop hm

/-- The finite-horizon bounds suffice at integer horizons to obtain
zero excess integral simultaneously at all times on one full-measure
event. -/
theorem ae_hpSquareMass_all_timeIntegrals_eq_zero_of_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (sRe : ℝ)
    (P : Ω → Path Upsilon) (MG : ℕ → Time → Ω → ℝ)
    (hBound : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ K : ℕ in atTop,
      (K : ℝ) * timeIntegral (fun t => hpSquareMassExcess (P ω t)) (n : Time) ≤
        hpSquareMassUpperBound sRe (P ω) (MG K (n : Time) ω) K (n : Time))
    (hMG : ∀ n : ℕ, TendstoInMeasure μ (fun (K : ℕ) ω => MG K (n : Time) ω / (K : ℝ))
      atTop (fun _ => 0)) :
    ∀ᵐ ω ∂μ, ∀ T : Time, timeIntegral (fun t => hpSquareMassExcess (P ω t)) T = 0 := by
  have hNat : ∀ᵐ ω ∂μ, ∀ n : ℕ, timeIntegral (fun t => hpSquareMassExcess (P ω t)) (n : Time) = 0 :=
    ae_all_iff.mpr fun n =>
      ae_hpSquareMass_timeIntegral_eq_zero_of_bound μ sRe P (fun K => MG K (n : Time))
        (n : Time) (hBound n) (hMG n)
  filter_upwards [hNat] with ω hω
  intro T
  obtain ⟨n, hn⟩ := exists_nat_ge T
  exact le_antisymm (((monotone_timeIntegral_hpSquareMassExcess (P ω)) hn).trans (hω n).le)
    (hpSquareMass_timeIntegral_nonneg (P ω) T)

end GLNSpde
