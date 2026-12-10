import ISDE.Characteristic.FiniteSmoothedMassIto
import ISDE.Characteristic.ReverseCharacteristic
import ISDE.Characteristic.SmoothedMassObservables
import ISDE.StateApprox

/-! The all-start mass observation is the logarithm of the same
characteristic function used in §4 of arXiv:2408.00717v2. -/

open Filter Finset Set Topology
open scoped Topology

namespace ISDE

open ISDE.Finite

/-- The logarithmic finite observable is the rescaled real logarithm of the
reverse characteristic polynomial on the negative real axis. -/
theorem reverseCharacteristic_negInv_eq_exp {N : ℕ} (z : WFin N)
    {ε : ℝ} (hε : 0 < ε) :
    reverseCharacteristic z (-(ε : ℂ)⁻¹) =
      (↑(Real.exp (finiteSmoothedMass ε z.val / ε)) : ℂ) := by
  let f (i : Fin N) : ℝ := 1 + z.val i / ε
  have hp (i : Fin N) : 0 < f i := by
    dsimp [f]
    have := div_nonneg (z.property.2 i) hε.le
    linarith
  have hlog : finiteSmoothedMass ε z.val = ε * Real.log (∏ i, f i) := by
    change (∑ i : Fin N, ε * Real.log (f i)) = _
    rw [← Finset.mul_sum, Real.log_prod (fun i _ => (hp i).ne')]
  have hf : 0 < ∏ i : Fin N, f i := Finset.prod_pos fun i _ => hp i
  rw [hlog, mul_comm ε, mul_div_cancel_right₀ _ hε.ne', Real.exp_log hf]
  rw [reverseCharacteristic, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [f, Complex.ofReal_add, Complex.ofReal_one, div_eq_mul_inv,
    mul_neg, sub_neg_eq_add, Complex.ofReal_mul, Complex.ofReal_inv]

/-- The full enhanced mass in the exponential is exactly what lets this
characteristic observation extend continuously off the finite mass graph. -/
theorem positiveEntire_negInv_eq_exp (a : OmegaPlus) {ε : ℝ} (hε : 0 < ε) :
    positiveEntire a (-(ε : ℂ)⁻¹) = (↑(Real.exp (smoothedMassDefect ε a / ε)) : ℂ) := by
  let x := approximateScaled a
  have hx := tendsto_embedScaled_approximateScaled a
  have hChar := tendstoLocallyUniformlyOn_reverseCharacteristic x a hx
  have hf := hChar.tendsto_at (show -(ε : ℂ)⁻¹ ∈ (univ : Set ℂ) from mem_univ _)
  have hc : Continuous (fun a : OmegaPlus => (↑(Real.exp (smoothedMassDefect ε a / ε)) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_smoothedMassDefect hε).div_const ε))
  have h := (hc.continuousAt.tendsto (x := a)).comp hx
  have hEq (n : ℕ) : reverseCharacteristic (x n) (-(ε : ℂ)⁻¹) =
      (↑(Real.exp (smoothedMassDefect ε (embedScaled (x n)) / ε)) : ℂ) := by
    rw [smoothedMassDefect_embedScaled]
    exact reverseCharacteristic_negInv_eq_exp (x n) hε
  exact tendsto_nhds_unique hf (h.congr (fun n => (hEq n).symm))

/-- All entire values in this formula are positive real numbers. -/
theorem smoothedMassDefect_eq_characteristic_log (a : OmegaPlus) {ε : ℝ} (hε : 0 < ε) :
    smoothedMassDefect ε a = ε * Real.log (positiveEntire a (-(ε : ℂ)⁻¹)).re := by
  rw [positiveEntire_negInv_eq_exp a hε, Complex.ofReal_re, Real.log_exp, mul_comm ε,
    div_mul_cancel₀ _ hε.ne']

end ISDE
