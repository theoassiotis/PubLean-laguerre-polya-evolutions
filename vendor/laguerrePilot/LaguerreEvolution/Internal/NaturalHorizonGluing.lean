module

public import LaguerreEvolution.Internal.DeterministicItoLocalization
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Gluing a compatible natural-horizon family without altering its filtration. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace LaguerreGeneral.Internal

noncomputable def naturalHorizonGlue {Ω : Type*} (M : ℕ → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t => M ⌈t⌉₊ t

lemma horizon_family_agree {Ω : Type*} (M : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : ∀ n t, M n t ω = M (n + 1) (min t (n : ℝ≥0)) ω)
    {n m : ℕ} (hnm : n ≤ m) (t : ℝ≥0) (ht : t ≤ (n : ℝ≥0)) : M n t ω = M m t ω := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have htm : t ≤ (m : ℝ≥0) := ht.trans (by exact_mod_cast hnm)
    exact ih.trans (by simpa only [min_eq_left htm] using hc m t)

lemma naturalHorizonGlue_agree {Ω : Type*} (M : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : ∀ n t, M n t ω = M (n + 1) (min t (n : ℝ≥0)) ω)
    (n : ℕ) (t : ℝ≥0) (ht : t ≤ (n : ℝ≥0)) : naturalHorizonGlue M t ω = M n t ω :=
  horizon_family_agree M ω hc (Nat.ceil_le.mpr ht) t (Nat.le_ceil t)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

lemma naturalHorizonGlue_stronglyAdapted (ℱ : Filtration ℝ≥0 mΩ) (M : ℕ → ℝ≥0 → Ω → ℝ)
    (ha : ∀ n, StronglyAdapted ℱ (M n)) : StronglyAdapted ℱ (naturalHorizonGlue M) :=
  fun t => ha ⌈t⌉₊ t

lemma naturalHorizonGlue_ae_agree (M : ℕ → ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, ∀ n t, M n t ω = M (n + 1) (min t (n : ℝ≥0)) ω)
    (n : ℕ) (t : ℝ≥0) (ht : t ≤ (n : ℝ≥0)) : naturalHorizonGlue M t =ᵐ[P] M n t :=
  hc.mono fun ω hω => naturalHorizonGlue_agree M ω hω n t ht

lemma naturalHorizonGlue_continuous (M : ℕ → ℝ≥0 → Ω → ℝ)
    (hp : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => M n t ω))
    (hc : ∀ᵐ ω ∂P, ∀ n t, M n t ω = M (n + 1) (min t (n : ℝ≥0)) ω) :
    ∀ᵐ ω ∂P, Continuous (fun t => naturalHorizonGlue M t ω) := by
  filter_upwards [ae_all_iff.mpr hp, hc] with ω hpω hcω
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  apply (hpω n).continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hn] with s hs
  exact naturalHorizonGlue_agree M ω hcω n s hs.le

lemma naturalHorizonGlue_memLp_two (M : ℕ → ℝ≥0 → Ω → ℝ)
    (h2 : ∀ n t, MemLp (M n t) 2 P) (t : ℝ≥0) : MemLp (naturalHorizonGlue M t) 2 P :=
  h2 ⌈t⌉₊ t

lemma naturalHorizonGlue_martingale (ℱ : Filtration ℝ≥0 mΩ) (M : ℕ → ℝ≥0 → Ω → ℝ)
    (hm : ∀ n, Martingale (M n) ℱ P)
    (hc : ∀ᵐ ω ∂P, ∀ n t, M n t ω = M (n + 1) (min t (n : ℝ≥0)) ω) :
    Martingale (naturalHorizonGlue M) ℱ P := by
  refine ⟨naturalHorizonGlue_stronglyAdapted ℱ M (fun n => (hm n).stronglyAdapted), ?_⟩
  intro s t hst
  have ht : t ≤ (⌈t⌉₊ : ℝ≥0) := Nat.le_ceil t
  exact (condExp_congr_ae (naturalHorizonGlue_ae_agree M hc ⌈t⌉₊ t ht)).trans
    (((hm ⌈t⌉₊).condExp_ae_eq hst).trans
      (naturalHorizonGlue_ae_agree M hc ⌈t⌉₊ s (hst.trans ht)).symm)

lemma naturalHorizonGlue_independent (M N : ℕ → ℝ≥0 → Ω → ℝ)
    (hpM : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => M n t ω))
    (hpN : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => N n t ω))
    (hcM : ∀ᵐ ω ∂P, ∀ n t, M n t ω = M (n + 1) (min t (n : ℝ≥0)) ω)
    (hcN : ∀ᵐ ω ∂P, ∀ n t, N n t ω = N (n + 1) (min t (n : ℝ≥0)) ω)
    (heq : ∀ (n : ℕ) (t : ℝ≥0), t ≤ (n : ℝ≥0) → M n t =ᵐ[P] N n t) :
    naturalHorizonGlue M ≡ᵐ[P] naturalHorizonGlue N := by
  apply continuous_process_indistinguishable _ _ (naturalHorizonGlue_continuous M hpM hcM)
    (naturalHorizonGlue_continuous N hpN hcN)
  intro t
  exact heq ⌈t⌉₊ t (Nat.le_ceil t)

end LaguerreGeneral.Internal
