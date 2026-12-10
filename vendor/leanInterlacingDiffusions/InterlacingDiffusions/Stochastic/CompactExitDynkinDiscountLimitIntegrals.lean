module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitClock
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Dominated convergence for actual compact killed discounted occupations.
The clock may be infinite; no finite-exit or moment hypothesis is used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Discounted occupation through a possibly infinite physical clock.
Including the single exit endpoint has no effect on the time integral. -/
def scalarDiscountOccupation (Y : ℝ≥0 → ℝ) (τ : WithTop ℝ≥0)
    (rate : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), if (r.toNNReal : WithTop ℝ≥0) ≤ τ
    then Real.exp (-rate*r)*f (Y r.toNNReal) else 0

theorem scalarDiscountOccupation_finite (Y : ℝ≥0 → ℝ) (q : ℝ≥0)
    (rate : ℝ) (f : ℝ → ℝ) :
    scalarDiscountOccupation Y q rate f =
      ∫ r in Ioc (0 : ℝ) (q : ℝ), Real.exp (-rate*r)*f (Y r.toNNReal) := by
  unfold scalarDiscountOccupation
  simp only [WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe]
  change (∫ r in Ioi (0 : ℝ), (Iic (q : ℝ)).indicator
    (fun r => Real.exp (-rate*r)*f (Y r.toNNReal)) r) = _
  rw [setIntegral_indicator measurableSet_Iic]
  congr 1

/-- The time integral agrees with the usual strict killed occupation.
The possible finite exit endpoint is a Lebesgue-null singleton. -/
theorem scalarDiscountOccupation_eq_strict (Y : ℝ≥0 → ℝ) (τ : WithTop ℝ≥0)
    (rate : ℝ) (f : ℝ → ℝ) :
    scalarDiscountOccupation Y τ rate f =
      ∫ r in Ioi (0 : ℝ), if (r.toNNReal : WithTop ℝ≥0) < τ
        then Real.exp (-rate*r)*f (Y r.toNNReal) else 0 := by
  unfold scalarDiscountOccupation
  by_cases ht : τ = ⊤
  · simp only [ht,le_top,WithTop.coe_lt_top,ite_true]
  · obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.mp ht
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (q : ℝ)),
      ae_restrict_mem measurableSet_Ioi] with r hr hp
    have hne : r.toNNReal ≠ q := by
      intro he
      apply hr
      rw [← he,Real.coe_toNNReal r hp.le]
    have hh : (r.toNNReal : WithTop ℝ≥0) ≤ τ ↔ (r.toNNReal : WithTop ℝ≥0) < τ := by
      rw [← hq,WithTop.coe_le_coe,WithTop.coe_lt_coe]
      exact le_iff_lt_or_eq.trans (or_iff_left hne)
    simp only [hh]

/-- A genuine compact path and a positive discount supply an integrable
uniform bound, independently of the physical clock. -/
theorem scalarDiscountOccupation_integrable_bound
    (Y : ℝ≥0 → ℝ) (hY : Continuous Y) (rate : ℝ) (hRate : 0 < rate)
    (f : ℝ → ℝ) (hfY : Continuous (fun t => f (Y t)))
    (D : ℝ≥0) (hD : ∀ t, ‖f (Y t)‖ ≤ (D : ℝ))
    (τ : WithTop ℝ≥0) :
    IntegrableOn (fun r : ℝ => if (r.toNNReal : WithTop ℝ≥0) ≤ τ
      then Real.exp (-rate*r)*f (Y r.toNNReal) else 0) (Ioi 0) ∧
    ‖scalarDiscountOccupation Y τ rate f‖ ≤
      ∫ r in Ioi (0 : ℝ), Real.exp (-rate*r)*(D : ℝ) := by
  have hb : IntegrableOn (fun r : ℝ => Real.exp (-rate*r)*(D : ℝ)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hRate) 0).mul_const _
  have hm : MeasurableSet {r : ℝ | (r.toNNReal : WithTop ℝ≥0) ≤ τ} := by
    by_cases ht : τ = ⊤
    · simp [ht]
    · obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp ht
      simp only [← hs,WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe]
      exact measurableSet_Iic
  have hcont : Continuous (fun r : ℝ => Real.exp (-rate*r)*f (Y r.toNNReal)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hfY.comp continuous_real_toNNReal)
  have hmeas : AEStronglyMeasurable (fun r : ℝ => if (r.toNNReal : WithTop ℝ≥0) ≤ τ
      then Real.exp (-rate*r)*f (Y r.toNNReal) else 0) (volume.restrict (Ioi 0)) :=
    by
      convert (hcont.stronglyMeasurable.indicator hm).aestronglyMeasurable (μ := volume.restrict (Ioi 0)) using 1
      funext r
      exact (Set.indicator_apply {s : ℝ | (s.toNNReal : WithTop ℝ≥0) ≤ τ}
        (fun s => Real.exp (-rate*s)*f (Y s.toNNReal)) r).symm
  have hbound : ∀ r : ℝ, ‖if (r.toNNReal : WithTop ℝ≥0) ≤ τ
      then Real.exp (-rate*r)*f (Y r.toNNReal) else 0‖ ≤ Real.exp (-rate*r)*(D : ℝ) := by
    intro r
    split_ifs
    · rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hD _) (Real.exp_nonneg _)
    · simpa using mul_nonneg (Real.exp_nonneg (-rate*r)) D.coe_nonneg
  exact ⟨hb.mono' hmeas (Eventually.of_forall hbound),
    norm_integral_le_of_norm_le hb (Eventually.of_forall hbound)⟩

/-- Stabilizing actual finite-clock indicators give actual occupation
convergence by an exponential, integrable time majorant. -/
theorem scalarDiscountOccupation_tendsto
    (Y : ℝ≥0 → ℝ) (hY : Continuous Y) (rate : ℝ) (hRate : 0 < rate)
    (f : ℝ → ℝ) (hfY : Continuous (fun t => f (Y t)))
    (D : ℝ≥0) (hD : ∀ t, ‖f (Y t)‖ ≤ (D : ℝ))
    (q : ℕ → ℝ≥0) (τ : WithTop ℝ≥0)
    (hq : ∀ s : ℝ≥0, ∀ᶠ n : ℕ in atTop, (s ≤ q n ↔ (s : WithTop ℝ≥0) ≤ τ)) :
    Tendsto (fun n => scalarDiscountOccupation Y (q n) rate f) atTop
      (𝓝 (scalarDiscountOccupation Y τ rate f)) := by
  have hb : IntegrableOn (fun r : ℝ => Real.exp (-rate*r)*(D : ℝ)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hRate) 0).mul_const _
  apply tendsto_integral_of_dominated_convergence (fun r => Real.exp (-rate*r)*(D : ℝ))
    (fun n => (scalarDiscountOccupation_integrable_bound Y hY rate hRate f hfY D hD (q n)).1.aestronglyMeasurable) hb
  · intro n
    apply Eventually.of_forall
    intro r
    split_ifs
    · rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hD _) (Real.exp_nonneg _)
    · simpa using mul_nonneg (Real.exp_nonneg (-rate*r)) D.coe_nonneg
  · apply Eventually.of_forall
    intro r
    apply tendsto_const_nhds.congr'
    filter_upwards [hq r.toNNReal] with n hn
    simp only [WithTop.coe_le_coe]
    simp only [hn]

end InterlacingDiffusions.Stochastic
