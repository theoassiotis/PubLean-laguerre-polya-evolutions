module

public import InterlacingDiffusions.Stochastic.ReflectedLipschitzLimit
import Mathlib.Tactic

/-! Extract actual geometric uniform L² increment dominators from an actual
uniform L² Cauchy family. No limiting equation or solution is assumed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

lemma exists_geometric_subsequence_of_uniform_L2_cauchy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hcauchy : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      ∃ U : Ω → ℝ, MemLp U 2 P ∧
        (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖X i t ω - X j t ω‖ ≤ U ω) ∧
        (∫ ω, U ω ^ 2 ∂P) ≤ δ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ U : ℕ → Ω → ℝ,
      (∀ n, MemLp (U n) 2 P) ∧
      (∀ᵐ ω ∂P, ∀ n t, t ≤ T → ‖X (f (n + 1)) t ω - X (f n) t ω‖ ≤ U n ω) ∧
      ∀ n, (∫ ω, U n ω ^ 2 ∂P) ≤ (1 / 4 : ℝ) ^ n := by
  choose N hN using fun n : ℕ => hcauchy ((1 / 4 : ℝ) ^ n) (by positivity)
  let f : ℕ → ℕ := Nat.rec (N 0) (fun n k => max (k + 1) (N (n + 1)))
  have hfle (n : ℕ) : N n ≤ f n := by
    cases n with
    | zero => exact le_refl _
    | succ n => exact le_max_right _ _
  have hfsucc (n : ℕ) : f n < f (n + 1) :=
    (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have hf : StrictMono f := strictMono_nat_of_lt_succ hfsucc
  have hp (n : ℕ) := hN n (f (n + 1)) ((hfle n).trans (hf.monotone (Nat.le_succ n)))
    (f n) (hfle n)
  choose U hU2 hUbound hUe using hp
  exact ⟨f, hf, U, hU2, ae_all_iff.mpr hUbound, hUe⟩

end InterlacingDiffusions.Stochastic
