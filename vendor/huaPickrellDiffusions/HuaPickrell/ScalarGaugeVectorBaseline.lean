module

public import HuaPickrell.DoobGaugeCutoff
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic

/-! Global regularity and exact Fréchet bounds for the uncoupled vector
Lamperti gauge before the Vandermonde transform. -/

@[expose] public section

noncomputable section

open scoped BigOperators NNReal ContDiff

namespace HuaPickrell.ScalarGauge.VectorBaseline

open DoobGaugeCutoff LaguerreGeneral.Internal

abbrev Row (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

def coefficientBound (s : ℂ) (n : ℕ) : ℝ :=
  driftBound (primalSlope s n) (primalIntercept s)

theorem coefficientBound_nonneg (s : ℂ) (n : ℕ) : 0 ≤ coefficientBound s n := by
  unfold coefficientBound driftBound
  positivity

/-- The uncoupled Lamperti drift, with one scalar Hua–Pickrell drift per coordinate. -/
def baselineDrift (s : ℂ) (y : Row n) : Row n :=
  fun i => beta (primalSlope s n) (primalIntercept s) (y i)

theorem baselineDrift_eq_two_gradient (s : ℂ) (y : Row n) (i : Fin n) :
    baselineDrift s y i = 2 * vectorPartial (F0 s) i y := by
  rw [(F0_jets s y i).1]
  unfold baselineDrift
  ring

theorem baselineDrift_eq_hpLampertiDrift (s : ℂ) (y : Row n) (i : Fin n) :
    baselineDrift s y i = ScalarSiegmund.hpLampertiDrift s n (y i) :=
  beta_primal_eq s n (y i)

theorem norm_baselineDrift_le (s : ℂ) (y : Row n) :
    ‖baselineDrift s y‖ ≤ coefficientBound s n := by
  apply (pi_norm_le_iff_of_nonneg (coefficientBound_nonneg s n)).mpr
  intro i
  simpa only [baselineDrift, coefficientBound, Real.norm_eq_abs] using
    abs_beta_le (primalSlope s n) (primalIntercept s) (y i)

private theorem scalar_beta_contDiff (c d : ℝ) : ContDiff ℝ ∞ (beta c d) := by
  unfold beta
  have hf : ContDiff ℝ ∞ Real.sinh := Real.contDiff_sinh
  have hg : ContDiff ℝ ∞ Real.cosh := Real.contDiff_cosh
  exact ((contDiff_const.mul hf).add contDiff_const).div hg (fun x => (Real.cosh_pos x).ne')

theorem contDiff_baselineDrift (s : ℂ) : ContDiff ℝ ∞ (@baselineDrift n s) := by
  apply contDiff_pi.mpr
  intro i
  exact (scalar_beta_contDiff (primalSlope s n) (primalIntercept s)).comp
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

theorem lipschitz_baselineDrift (s : ℂ) :
    LipschitzWith ⟨coefficientBound s n, coefficientBound_nonneg s n⟩ (@baselineDrift n s) := by
  let L : ℝ≥0 := ⟨coefficientBound s n, coefficientBound_nonneg s n⟩
  have hL : (L : ℝ) = coefficientBound s n := rfl
  let f := beta (primalSlope s n) (primalIntercept s)
  have hScalar : LipschitzWith L f := by
    apply lipschitzWith_of_nnnorm_deriv_le
      (fun x => (hasDerivAt_beta (primalSlope s n) (primalIntercept s) x).differentiableAt)
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖deriv f x‖ ≤ (L : ℝ)
    rw [hL, (hasDerivAt_beta (primalSlope s n) (primalIntercept s) x).deriv, Real.norm_eq_abs]
    exact abs_betaDerivative_le _ _ x
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (coefficientBound_nonneg s n) (dist_nonneg))).mpr
  intro i
  change ‖f (y i) - f (z i)‖ ≤ (L : ℝ) * dist y z
  rw [← dist_eq_norm]
  refine (hScalar.dist_le_mul (y i) (z i)).trans
    (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_le_pi_norm (y - z) i

theorem norm_fderiv_baselineDrift_le (s : ℂ) (y : Row n) :
    ‖fderiv ℝ (baselineDrift s) y‖ ≤ coefficientBound s n :=
  norm_fderiv_le_of_lipschitz ℝ (lipschitz_baselineDrift s)

abbrev coordinate (i : Fin n) : Row n →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private theorem norm_coordinate_le (i : Fin n) : ‖(coordinate i : Row n →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm v i

/-- The actual first Fréchet derivative of the additive baseline potential. -/
def firstJet (s : ℂ) (y : Row n) : Row n →L[ℝ] ℝ :=
  ∑ i : Fin n, (beta (primalSlope s n) (primalIntercept s) (y i) / 2) • coordinate i

/-- The actual second Fréchet derivative, displayed as rank-one bilinear terms. -/
def secondJet (s : ℂ) (y : Row n) : Row n →L[ℝ] (Row n →L[ℝ] ℝ) :=
  ∑ i : Fin n, ((betaDerivative (primalSlope s n) (primalIntercept s) (y i) / 2) •
    coordinate i).smulRight (coordinate i)

theorem hasFDerivAt_F0 (s : ℂ) (y : Row n) : HasFDerivAt (F0 s) (firstJet s y) y := by
  have h (i : Fin n) :
      HasFDerivAt (fun z : Row n => primitive (primalSlope s n) (primalIntercept s) (z i))
        ((beta (primalSlope s n) (primalIntercept s) (y i) / 2) • coordinate i) y := by
    have hπ : HasFDerivAt (fun z : Row n => z i) (coordinate i) y :=
      (coordinate i).hasFDerivAt
    exact (hasDerivAt_primitive (primalSlope s n) (primalIntercept s) (y i)).comp_hasFDerivAt y hπ
  have hs := HasFDerivAt.sum (u := Finset.univ) (fun i _ => h i)
  have hfun : (∑ i : Fin n, fun z : Row n =>
      primitive (primalSlope s n) (primalIntercept s) (z i)) = F0 s := by
    funext z
    simp only [F0, Finset.sum_apply]
  rw [hfun] at hs
  exact hs

theorem fderiv_F0 (s : ℂ) (y : Row n) : fderiv ℝ (F0 s) y = firstJet s y :=
  (hasFDerivAt_F0 s y).fderiv

theorem hasFDerivAt_fderiv_F0 (s : ℂ) (y : Row n) :
    HasFDerivAt (fderiv ℝ (F0 s)) (secondJet s y) y := by
  rw [show fderiv ℝ (F0 s) = firstJet s from funext (fderiv_F0 s)]
  have h (i : Fin n) :
      HasFDerivAt (fun z : Row n => (beta (primalSlope s n) (primalIntercept s) (z i) / 2) • coordinate i)
        (((betaDerivative (primalSlope s n) (primalIntercept s) (y i) / 2) • coordinate i).smulRight
          (coordinate i)) y := by
    have hπ : HasFDerivAt (fun z : Row n => z i) (coordinate i) y :=
      (coordinate i).hasFDerivAt
    have hβ := (hasDerivAt_beta (primalSlope s n) (primalIntercept s) (y i)).div_const 2
    exact (hβ.comp_hasFDerivAt y hπ).smul_const (coordinate i)
  have hs := HasFDerivAt.sum (u := Finset.univ) (fun i _ => h i)
  have hfun : (∑ i : Fin n, fun z : Row n =>
      (beta (primalSlope s n) (primalIntercept s) (z i) / 2) • coordinate i) = firstJet s := by
    funext z
    simp only [firstJet, Finset.sum_apply]
  rw [hfun] at hs
  exact hs

theorem fderiv_fderiv_F0 (s : ℂ) (y : Row n) :
    fderiv ℝ (fderiv ℝ (F0 s)) y = secondJet s y :=
  (hasFDerivAt_fderiv_F0 s y).fderiv

theorem fderiv_F0_apply (s : ℂ) (y u : Row n) :
    fderiv ℝ (F0 s) y u =
      ∑ i : Fin n, (beta (primalSlope s n) (primalIntercept s) (y i) / 2) * u i := by
  rw [fderiv_F0, firstJet]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]

theorem fderiv_fderiv_F0_apply (s : ℂ) (y u v : Row n) :
    fderiv ℝ (fderiv ℝ (F0 s)) y u v =
      ∑ i : Fin n, (betaDerivative (primalSlope s n) (primalIntercept s) (y i) / 2) * u i * v i := by
  rw [fderiv_fderiv_F0, secondJet]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]

theorem norm_fderiv_F0_le (s : ℂ) (y : Row n) :
    ‖fderiv ℝ (F0 s) y‖ ≤ (n : ℝ) * (coefficientBound s n / 2) := by
  rw [fderiv_F0, firstJet]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, coefficientBound s n / 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (norm_coordinate_le i)).trans ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact div_le_div_of_nonneg_right (abs_beta_le _ _ _) (by norm_num)
    _ = _ := by simp [nsmul_eq_mul]

theorem norm_fderiv_fderiv_F0_le (s : ℂ) (y : Row n) :
    ‖fderiv ℝ (fderiv ℝ (F0 s)) y‖ ≤ (n : ℝ) * (coefficientBound s n / 2) := by
  let H : Fin n → (Row n →L[ℝ] (Row n →L[ℝ] ℝ)) := fun i =>
    ((betaDerivative (primalSlope s n) (primalIntercept s) (y i) / 2) • coordinate i).smulRight
      (coordinate i)
  calc
    _ = ‖∑ i : Fin n, H i‖ := by rw [fderiv_fderiv_F0]; rfl
    _ ≤ ∑ i : Fin n, ‖H i‖ := norm_sum_le Finset.univ H
    _ ≤ ∑ _ : Fin n, coefficientBound s n / 2 := by
      apply Finset.sum_le_sum
      intro i _
      let a := betaDerivative (primalSlope s n) (primalIntercept s) (y i) / 2
      let L : Row n →L[ℝ] ℝ := coordinate i
      change ‖(a • L).smulRight L‖ ≤ coefficientBound s n / 2
      rw [ContinuousLinearMap.norm_smulRight_apply (a • L) L, norm_smul]
      refine (mul_le_of_le_one_right (mul_nonneg (norm_nonneg a) (norm_nonneg L))
        (norm_coordinate_le i)).trans
        ((mul_le_of_le_one_right (norm_nonneg a) (norm_coordinate_le i)).trans ?_)
      change ‖betaDerivative (primalSlope s n) (primalIntercept s) (y i) / 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact div_le_div_of_nonneg_right (abs_betaDerivative_le _ _ _) (by norm_num)
    _ = _ := by simp [nsmul_eq_mul]

end HuaPickrell.ScalarGauge.VectorBaseline
