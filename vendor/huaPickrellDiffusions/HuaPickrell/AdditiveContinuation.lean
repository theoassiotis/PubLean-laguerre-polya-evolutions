module

public import HuaPickrell.PathComparison
public import HuaPickrell.FinitePaths
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! Deterministic continuation against an actual strict restarted solution.
The first-contact argument uses only equations on strict prefixes for the
candidate path. It never assumes the desired all-time strictness in advance. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace HuaPickrell.AdditiveContinuation

set_option backward.isDefEq.respectTransparency false

/-- Prefix uniqueness when both paths are strict on the prefix. The equation
for `U` is required only on strict prefixes. -/
theorem eq_at_of_strict_prefix {n : ℕ} (s : ℂ) {U V : Time → Chamber n}
    (hU : Continuous U) (hV : Continuous V) (W : Time → Fin n → ℝ)
    (h₀ : U 0 = V 0)
    (hbU : ∀ (t : Time) i, IntervalIntegrable
      (fun r : ℝ => additiveParticleDrift s i (U r.toNNReal)) volume 0 (t : ℝ))
    (hbV : ∀ (t : Time) i, IntervalIntegrable
      (fun r : ℝ => additiveParticleDrift s i (V r.toNNReal)) volume 0 (t : ℝ))
    (heU : ∀ (t : Time), (∀ u ∈ Icc 0 t, Strict (U u)) → ∀ i,
      (U t).val i = (U 0).val i + (W t i - W 0 i) +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (U r.toNNReal))
    (heV : ∀ (t : Time) i,
      (V t).val i = (V 0).val i + (W t i - W 0 i) +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (V r.toNNReal))
    (T : Time) (hsU : ∀ u ∈ Icc 0 T, Strict (U u))
    (hsV : ∀ u ∈ Icc 0 T, Strict (V u)) : U T = V T := by
  obtain ⟨C, _, hcmp⟩ := additiveParticleDrift_synchronous_prefix s n
  have hs : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      Strict (U r.toNNReal) ∧ Strict (V r.toNNReal) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Eventually.of_forall fun r hr =>
      ⟨hsU r.toNNReal ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩,
        hsV r.toNNReal ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩⟩
  have hEq (t : Time) (ht : t ≤ T) (i : Fin n) :
      (U t).val i - (V t).val i = (U 0).val i - (V 0).val i +
        ∫ r in (0 : ℝ)..(t : ℝ), additiveParticleDrift s i (U r.toNNReal) -
          additiveParticleDrift s i (V r.toNNReal) := by
    have hu := heU t (fun u hu => hsU u ⟨hu.1, hu.2.trans ht⟩) i
    have hv := heV t i
    rw [intervalIntegral.integral_sub (hbU t i) (hbV t i),
      intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    linarith only [hu, hv]
  have henergy := hcmp U V T hU hV hs (fun t _ i => (hbU t i).sub (hbV t i)) hEq
  have hzero : (∑ i, ((U T).val i - (V T).val i) ^ 2) ≤ 0 := by
    simpa only [h₀, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
      zero_mul] using henergy
  apply Subtype.ext
  funext i
  have hsingle := Finset.single_le_sum (s := Finset.univ)
    (fun j _ => sq_nonneg ((U T).val j - (V T).val j)) (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hsingle.trans hzero) (sq_nonneg _)))

/-- The first nonstrict time cannot exist: equality before contact passes to
contact by continuity, whereas the comparison path remains strict there. -/
theorem eq_and_strict_of_strict_comparison {n : ℕ} (s : ℂ) {U V : Time → Chamber n}
    (hU : Continuous U) (hV : Continuous V) (W : Time → Fin n → ℝ)
    (h₀ : U 0 = V 0) (hstrictV : ∀ t, Strict (V t))
    (hbU : ∀ (t : Time) i, IntervalIntegrable
      (fun r : ℝ => additiveParticleDrift s i (U r.toNNReal)) volume 0 (t : ℝ))
    (hbV : ∀ (t : Time) i, IntervalIntegrable
      (fun r : ℝ => additiveParticleDrift s i (V r.toNNReal)) volume 0 (t : ℝ))
    (heU : ∀ (t : Time), (∀ u ∈ Icc 0 t, Strict (U u)) → ∀ i,
      (U t).val i = (U 0).val i + (W t i - W 0 i) +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (U r.toNNReal))
    (heV : ∀ (t : Time) i,
      (V t).val i = (V 0).val i + (W t i - W 0 i) +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (V r.toNNReal)) :
    (∀ t : Time, U t = V t) ∧ ∀ t : Time, Strict (U t) := by
  have hstrictU : ∀ t : Time, Strict (U t) := by
    by_contra h
    push Not at h
    obtain ⟨t, ht⟩ := h
    let F : Set Time := {u | ¬ Strict (U u)}
    have hFclosed : IsClosed F := ((isOpen_setOf_strict n).preimage hU).isClosed_compl
    have hFnonempty : F.Nonempty := ⟨t, ht⟩
    have hFbelow : BddBelow F := ⟨0, fun _ _ => bot_le⟩
    let τ : Time := sInf F
    have hτ : τ ∈ F := hFclosed.csInf_mem hFnonempty hFbelow
    have hτpos : 0 < τ := by
      apply lt_of_le_of_ne bot_le
      intro heq
      have hstrict₀ : Strict (U 0) := h₀ ▸ hstrictV 0
      exact hτ (heq ▸ hstrict₀)
    have hbefore (u : Time) (hu : u < τ) : Strict (U u) := by
      by_contra hbad
      exact (not_le_of_gt hu) (csInf_le hFbelow (show u ∈ F from hbad))
    have heqBefore : EqOn U V (Ico 0 τ) := by
      intro u hu
      exact eq_at_of_strict_prefix s hU hV W h₀ hbU hbV heU heV u
        (fun v hv => hbefore v (hv.2.trans_lt hu.2)) (fun v _ => hstrictV v)
    have hτclosure : τ ∈ closure (Ico (0 : Time) τ) := by
      rw [closure_Ico hτpos.ne]
      exact ⟨bot_le, le_rfl⟩
    have heqτ : U τ = V τ :=
      (closure_minimal heqBefore (isClosed_eq hU hV)) hτclosure
    exact hτ (heqτ ▸ hstrictV τ)
  refine ⟨fun t => eq_at_of_strict_prefix s hU hV W h₀ hbU hbV heU heV t
    (fun u _ => hstrictU u) (fun u _ => hstrictV u), hstrictU⟩

end HuaPickrell.AdditiveContinuation
