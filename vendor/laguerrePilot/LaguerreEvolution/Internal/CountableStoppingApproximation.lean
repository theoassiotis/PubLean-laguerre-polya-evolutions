module

public import LaguerreEvolution.Internal.BoundedStoppedMartingaleLimits
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Literal upward rational grids approximate any finite bounded stopping time
in the ORIGINAL filtration. Actual continuous martingale random-time means follow. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace LaguerreGeneral.Internal

noncomputable def upwardTimeGrid (k : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (Nat.ceil (((k : ℝ≥0) + 1) * t) : ℝ≥0) / ((k : ℝ≥0) + 1)

lemma upwardTimeGrid_le_iff (k : ℕ) (t s : ℝ≥0) :
    upwardTimeGrid k t ≤ s ↔ t ≤ (Nat.floor (s * ((k : ℝ≥0) + 1)) : ℝ≥0) /
      ((k : ℝ≥0) + 1) := by
  have hq : 0 < (k : ℝ≥0) + 1 := by positivity
  rw [upwardTimeGrid, div_le_iff₀ hq, ← Nat.le_floor_iff (by positivity),
    Nat.ceil_le, le_div_iff₀ hq, mul_comm ((k : ℝ≥0) + 1) t]

lemma upwardTimeGrid_bounds (k : ℕ) (t : ℝ≥0) :
    t ≤ upwardTimeGrid k t ∧ upwardTimeGrid k t ≤ t + 1 / ((k : ℝ≥0) + 1) := by
  have hq : 0 < (k : ℝ≥0) + 1 := by positivity
  constructor
  · apply (le_div_iff₀ hq).mpr
    simpa only [mul_comm] using Nat.le_ceil (((k : ℝ≥0) + 1) * t)
  · apply (div_le_iff₀ hq).mpr
    calc
      _ ≤ ((k : ℝ≥0) + 1) * t + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ = (t + 1 / ((k : ℝ≥0) + 1)) * ((k : ℝ≥0) + 1) := by
        calc
          _ = t * ((k : ℝ≥0) + 1) + 1 := by rw [mul_comm ((k : ℝ≥0) + 1) t]
          _ = _ := by rw [add_mul, div_mul_cancel₀ 1 (ne_of_gt hq)]

lemma upwardTimeGrid_tendsto (t : ℝ≥0) :
    Tendsto (fun k => upwardTimeGrid k t) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  have hu : Tendsto (fun k : ℕ => (t : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (t : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro k
    exact_mod_cast (upwardTimeGrid_bounds k t).1
  · intro k
    exact_mod_cast (upwardTimeGrid_bounds k t).2

lemma upwardTimeGrid_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) (k : ℕ) :
    IsStoppingTime ℱ (fun ω => (upwardTimeGrid k (ρ ω) : WithTop ℝ≥0)) := by
  intro s
  let a : ℝ≥0 := (Nat.floor (s * ((k : ℝ≥0) + 1)) : ℝ≥0) / ((k : ℝ≥0) + 1)
  have ha : a ≤ s := (div_le_iff₀ (by positivity : 0 < (k : ℝ≥0) + 1)).mpr
    (Nat.floor_le (by positivity))
  have he : {ω | (upwardTimeGrid k (ρ ω) : WithTop ℝ≥0) ≤ s} =
      {ω | (ρ ω : WithTop ℝ≥0) ≤ a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe]
    exact upwardTimeGrid_le_iff k (ρ ω) s
  rw [he]
  exact ℱ.mono ha _ (hρ a)

lemma continuous_martingale_bounded_stopping_mean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hm : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (ρ : Ω → ℝ≥0)
    (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, ρ ω ≤ T) :
    Integrable (fun ω => M (ρ ω) ω) P ∧
      Tendsto (fun k => eLpNorm
        ((fun ω => M (upwardTimeGrid k (ρ ω)) ω) - (fun ω => M (ρ ω) ω)) 1 P)
        atTop (𝓝 0) ∧
      (∫ ω, M (ρ ω) ω ∂P) = ∫ ω, M 0 ω ∂P := by
  let τ := fun k ω => (upwardTimeGrid k (ρ ω) : WithTop ℝ≥0)
  have hτ (k) : IsStoppingTime ℱ (τ k) := upwardTimeGrid_isStoppingTime ℱ ρ hρ k
  have hcount (k) : (Set.range (τ k)).Countable := by
    apply (Set.countable_range (fun j : ℕ =>
      (((j : ℝ≥0) / ((k : ℝ≥0) + 1)) : WithTop ℝ≥0))).mono
    rintro x ⟨ω, rfl⟩
    exact ⟨Nat.ceil (((k : ℝ≥0) + 1) * ρ ω), rfl⟩
  have hτT (k ω) : τ k ω ≤ T + 1 := by
    apply WithTop.coe_le_coe.mpr
    calc
      _ ≤ ρ ω + 1 / ((k : ℝ≥0) + 1) := (upwardTimeGrid_bounds k (ρ ω)).2
      _ ≤ T + 1 := add_le_add (hT ω) ((div_le_one (by positivity)).mpr
        (le_add_of_nonneg_left (by positivity)))
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun k => (τ k ω).untopA) atTop (𝓝 (ρ ω)) := by
    apply Eventually.of_forall
    intro ω
    simpa only [τ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using
      upwardTimeGrid_tendsto (ρ ω)
  obtain ⟨hi, hl, he⟩ := continuous_martingale_bounded_time_limit ℱ M hm hc τ hτ (T + 1) hτT hcount ρ hconv
  have hfn (k) : stoppedValue M (τ k) = fun ω => M (upwardTimeGrid k (ρ ω)) ω := by
    funext ω
    change M ((upwardTimeGrid k (ρ ω) : WithTop ℝ≥0).untopA) ω = _
    simp only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  refine ⟨hi, ?_, ?_⟩
  · simpa only [hfn] using hl
  · exact he.trans (by
      calc
        _ = ∫ ω, P[M (T + 1) | ℱ 0] ω ∂P := (integral_condExp (ℱ.le 0)).symm
        _ = _ := integral_congr_ae (hm.condExp_ae_eq (bot_le : (0 : ℝ≥0) ≤ T + 1)))

lemma continuous_martingale_bounded_stopped_mean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hm : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T) :
    Integrable (stoppedValue M τ) P ∧
      (∫ ω, stoppedValue M τ ω ∂P) = ∫ ω, M 0 ω ∂P := by
  let ρ := fun ω => (τ ω).untopA
  have hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)) := by
    intro s
    have he : {ω | (ρ ω : WithTop ℝ≥0) ≤ s} = {ω | τ ω ≤ s} := by
      ext ω
      have hn : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hT ω)
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe]
      exact WithTop.untopA_le_iff hn
    rw [he]
    exact hτ s
  obtain ⟨hi, _, he⟩ := continuous_martingale_bounded_stopping_mean ℱ M hm hc ρ hρ T
    (fun ω => WithTop.untopA_le (hT ω))
  exact ⟨hi, he⟩

end LaguerreGeneral.Internal
