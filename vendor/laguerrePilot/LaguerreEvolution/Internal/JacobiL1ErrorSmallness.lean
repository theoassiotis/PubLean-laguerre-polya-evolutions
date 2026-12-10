module

public import LaguerreEvolution.Internal.RegularizedJacobiCorrection
import Mathlib.Tactic

/-! Two-stage smallness of the actual finite-horizon L¹ comparison error.
The noise threshold is chosen before either noise scale or a solution pair. -/

public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma jacobi_l1_error_two_scale_small (d : ℕ) (L T ρ : ℝ) (hT : 0 ≤ T) (hρ : 0 < ρ) :
    ∃ m : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ ε η : ℝ, 0 ≤ ε → 0 ≤ η → ε ≤ τ → η ≤ τ →
      (d/(m+1 : ℝ)+d*(12/(m+1 : ℝ)+6*(ε+η)*dyadicAbsoluteCurvatureCap m)*T)*
        Real.exp (d*L*T) < ρ := by
  let F := Real.exp (d*L*T)
  have hF : 0 < F := Real.exp_pos _
  let K := (d+1 : ℝ)*(T+1)*F
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨m,τ,hτ,hs⟩ := regularized_jacobi_correction_two_scale_small (ρ/K) (div_pos hρ hK)
  refine ⟨m,τ,hτ,?_⟩
  intro ε η hε hη he hh
  let E := 24/(m+1 : ℝ)+12*(ε+η)*dyadicAbsoluteCurvatureCap m
  have hC := dyadicAbsoluteCurvatureCap_nonneg m
  have hp : 0 ≤ 1/(m+1 : ℝ) := by positivity
  have hsum : 0 ≤ (ε+η)*dyadicAbsoluteCurvatureCap m := mul_nonneg (add_nonneg hε hη) hC
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hq : 1/(m+1 : ℝ) ≤ E := by
    dsimp only [E]
    simp only [div_eq_mul_inv,one_mul] at hp ⊢
    nlinarith only [hp,hsum]
  have hg : 12/(m+1 : ℝ)+6*(ε+η)*dyadicAbsoluteCurvatureCap m ≤ E := by
    dsimp only [E]
    simp only [div_eq_mul_inv,one_mul] at hp ⊢
    nlinarith only [hp,hsum]
  have hcoeff : d/(m+1 : ℝ)+d*(12/(m+1 : ℝ)+6*(ε+η)*dyadicAbsoluteCurvatureCap m)*T ≤
      d*(1+T)*E := by
    have h := mul_le_mul_of_nonneg_left (add_le_add hq (mul_le_mul_of_nonneg_right hg hT))
      (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    convert h using 1 <;> ring
  have hbig : (d : ℝ)*(1+T)*F ≤ K := by
    have h := mul_le_mul_of_nonneg_right (show (d : ℝ) ≤ d+1 by linarith)
      (mul_nonneg (show (0 : ℝ) ≤ T+1 by linarith) hF.le)
    dsimp only [K]
    convert h using 1 <;> ring
  have hsmall : K*E < ρ := by
    have h := (lt_div_iff₀ hK).mp (hs ε η hε hη he hh)
    change E*K < ρ at h
    simpa only [mul_comm] using h
  change _*F < ρ
  calc
    _ ≤ (d*(1+T)*E)*F := mul_le_mul_of_nonneg_right hcoeff hF.le
    _ = ((d : ℝ)*(1+T)*F)*E := by ring
    _ ≤ K*E := mul_le_mul_of_nonneg_right hbig hE
    _ < _ := hsmall

end LaguerreGeneral.Internal
