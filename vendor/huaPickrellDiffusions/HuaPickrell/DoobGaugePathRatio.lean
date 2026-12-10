module

public import HuaPickrell.DoobGaugeCutoff
public import HuaPickrell.DoobPathLocalization
import Mathlib.Tactic

/-! Ratio of the two gradient gauge weights on a strict compact path prefix. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory Topology

namespace HuaPickrell.DoobGaugePathRatio

open LaguerreGeneral.Internal DoobGaugeCutoff

variable {n : ℕ}

/-- Exponential gauge weight on a fixed deterministic path prefix. -/
noncomputable def gaugeWeight (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (W : Time → Fin n → ℝ) (T : Time) : ℝ :=
  Real.exp (F (W T) - F x - ∫ r in Ioc (0 : ℝ) (T : ℝ), energy F (W r.toNNReal))

/-- The source terminal Vandermonde weight in the additive coordinates. -/
noncomputable def terminalFactor (s : ℂ) (x : Fin n → ℝ) (T : Time) (y : Fin n → ℝ) : ℝ :=
  Real.exp (-eigenvalue s n * (T : ℝ)) *
    DoobGenerator.sinhVandermonde y / DoobGenerator.sinhVandermonde x

theorem continuous_terminalFactor (s : ℂ) (x : Fin n → ℝ) (T : Time) :
    Continuous (terminalFactor s x T) :=
  (contDiff_sinhVandermonde.continuous.const_mul _).div_const _

theorem continuous_energy {F : (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) :
    Continuous (energy F) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hDf : Continuous (fderiv ℝ F) := hD.continuous
  have hDDf : Continuous (fderiv ℝ (fderiv ℝ F)) := hD.continuous_fderiv (by norm_num)
  unfold energy
  apply continuous_finsetSum
  intro i _
  apply Continuous.add
  · exact (((ContinuousLinearMap.apply ℝ _ (Pi.single i 1)).continuous.comp
      (hDDf)).clm_apply continuous_const)
  · exact (hDf.clm_apply continuous_const).pow 2

/-- On the compact strict domain, the localized gradient equals the exact singular gradient. -/
theorem localized_drift_eq (s : ℂ) {G : (Fin n → ℝ) → ℝ} {V : Set (Fin n → ℝ)}
    (hVo : IsOpen V) (hVs : V ⊆ {y | StrictMono y}) (hEq : EqOn G (F1 s) V)
    {y : Fin n → ℝ} (hy : y ∈ V) (i : Fin n) :
    2 * vectorPartial G i y = DoobPathLocalization.ambientDrift s i y := by
  let z : Chamber n := ⟨y, (hVs hy).monotone⟩
  change 2 * vectorPartial G i z.val = DoobPathLocalization.ambientDrift s i z.val
  rw [DoobPathLocalization.ambientDrift_coe, (jets_eq_of_eqOn hVo hEq hy i i).1]
  exact (drift_eq_two_gradient s z (hVs hy) i).symm

/-- Equality of the gauges on a surviving strict prefix, with the source
eigenvalue and Vandermonde ratio at the terminal time. -/
theorem gaugeWeight_eq_mul_terminalFactor (s : ℂ) {G : (Fin n → ℝ) → ℝ}
    {V : Set (Fin n → ℝ)} (hVo : IsOpen V) (hVs : V ⊆ {y | StrictMono y})
    (hEq : EqOn G (F1 s) V) (x : Fin n → ℝ) (W : Time → Fin n → ℝ)
    (hW : Continuous W) (h0 : W 0 = x) (T : Time) (hK : ∀ t ≤ T, W t ∈ V) :
    gaugeWeight G x W T = gaugeWeight (F0 s) x W T * terminalFactor s x T (W T) := by
  let eig := eigenvalue s n
  have hx : x ∈ V := h0 ▸ hK 0 bot_le
  have ht := hK T le_rfl
  have hEnergy (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (T : ℝ)) :
      energy G (W r.toNNReal) = energy (F0 s) (W r.toNNReal) + eig := by
    have hv : W r.toNNReal ∈ V :=
      hK _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    calc
      _ = energy (F1 s) (W r.toNNReal) := by
        unfold energy
        apply Finset.sum_congr rfl
        intro i _
        obtain ⟨hD, hDD⟩ := jets_eq_of_eqOn hVo hEq hv i i
        rw [hD, hDD]
      _ = _ := energy_F1 s _ (hVs hv)
  have hC0 : ContDiff ℝ 2 (F0 s : (Fin n → ℝ) → ℝ) := (contDiff_infty.mp (contDiff_F0 s)) 2
  have hi : IntervalIntegrable (fun r : ℝ => energy (F0 s) (W r.toNNReal)) volume 0 (T : ℝ) :=
    ((continuous_energy hC0).comp (hW.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have hI : (∫ r in Ioc (0 : ℝ) (T : ℝ), energy G (W r.toNNReal)) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), energy (F0 s) (W r.toNNReal)) + eig * (T : ℝ) := by
    calc
      _ = ∫ r in Ioc (0 : ℝ) (T : ℝ), energy (F0 s) (W r.toNNReal) + eig :=
        setIntegral_congr_fun measurableSet_Ioc hEnergy
      _ = _ := by
        rw [← intervalIntegral.integral_of_le T.coe_nonneg,
          intervalIntegral.integral_add hi intervalIntegrable_const,
          intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul, mul_comm (T : ℝ)]
  let I := ∫ r in Ioc (0 : ℝ) (T : ℝ), energy (F0 s) (W r.toNNReal)
  unfold gaugeWeight terminalFactor
  rw [hEq hx, hEq ht, hI]
  change Real.exp (F1 s (W T) - F1 s x - (I + eig * (T : ℝ))) =
    Real.exp (F0 s (W T) - F0 s x - I) *
      (Real.exp (-eig * (T : ℝ)) * DoobGenerator.sinhVandermonde (W T) / DoobGenerator.sinhVandermonde x)
  rw [show F1 s (W T) - F1 s x - (I + eig * (T : ℝ)) =
      (F1 s (W T) - F1 s x - I) + (-eig * (T : ℝ)) by ring,
    Real.exp_add, Real.exp_sub, exp_potential_ratio s x (W T) (hVs hx) (hVs ht)]
  simp only [Real.exp_sub]
  ring

end HuaPickrell.DoobGaugePathRatio
