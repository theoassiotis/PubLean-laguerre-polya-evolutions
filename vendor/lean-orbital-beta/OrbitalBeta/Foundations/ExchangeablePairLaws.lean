module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import OrbitalBeta.Foundations.ExchangeablePairwiseIID

/-! A literal swap-invariant real sequence law transports its FULL first
product pair law to every distinct pair. Marginals and pairwise independence
follow from pushforward identities, not from covariance or moment conditions. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta.Foundations

/-- Swap invariance makes every coordinate marginal equal to the zeroth one. -/
theorem map_eval_eq_of_swap_invariant (ρ : Measure (ℕ → ℝ))
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ρ = ρ)
    (i : ℕ) :
    Measure.map (fun x : ℕ → ℝ => x i) ρ = Measure.map (fun x : ℕ → ℝ => x 0) ρ := by
  have h := congrArg (Measure.map (fun x : ℕ → ℝ => x 0)) (hswap 0 i)
  rw [Measure.map_map (measurable_pi_apply 0) (by fun_prop)] at h
  simpa only [Function.comp_def, Equiv.swap_apply_left] using h

/-- Each literal swap transports the exact ordered pair of coordinate indices. -/
theorem map_pair_eval_swap_indices (ρ : Measure (ℕ → ℝ))
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ρ = ρ)
    (u v i j : ℕ) :
    Measure.map (fun x : ℕ → ℝ => (x (Equiv.swap u v i), x (Equiv.swap u v j))) ρ =
      Measure.map (fun x : ℕ → ℝ => (x i, x j)) ρ := by
  have h := congrArg (Measure.map (fun x : ℕ → ℝ => (x i, x j))) (hswap u v)
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h

/-- Every distinct ordered coordinate pair has the SAME full law as (0,1).
Two actual swaps suffice, including overlapping and reversed index cases. -/
theorem map_pair_eval_eq_first_of_swap_invariant (ρ : Measure (ℕ → ℝ))
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ρ = ρ)
    (i j : ℕ) (hij : i ≠ j) :
    Measure.map (fun x : ℕ → ℝ => (x i, x j)) ρ =
      Measure.map (fun x : ℕ → ℝ => (x 0, x 1)) ρ := by
  let a := Equiv.swap 0 i j
  have ha : a ≠ 0 := by
    intro ha
    have hji : j = i := by
      have h := (Equiv.swap_apply_eq_iff).mp ha
      simpa only [Equiv.swap_apply_left] using h
    exact hij hji.symm
  have haj : Equiv.swap 0 i a = j := Equiv.swap_apply_self 0 i j
  have h1 := map_pair_eval_swap_indices ρ hswap 0 i 0 a
  have h2 := map_pair_eval_swap_indices ρ hswap 1 a 0 1
  have h0 : Equiv.swap 1 a 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm ha)
  simpa only [Equiv.swap_apply_left, haj] using h1.trans
    (by simpa only [h0, Equiv.swap_apply_left] using h2)

/-- The full first-pair product law supplies the zeroth marginal by the actual
product projection, with no separate common-marginal premise. -/
theorem map_eval_zero_of_first_pair_product (ρ : Measure (ℕ → ℝ))
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpair : Measure.map (fun x : ℕ → ℝ => (x 0, x 1)) ρ = μ.prod μ) :
    Measure.map (fun x : ℕ → ℝ => x 0) ρ = μ := by
  have h := congrArg (Measure.map Prod.fst) hpair
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod,
    measure_univ, one_smul] at h
  exact h

/-- All marginals follow from literal swap invariance and the FULL first
product pair law. No expectation or covariance assumptions are used. -/
theorem map_eval_of_swap_invariant_pair_product (ρ : Measure (ℕ → ℝ))
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ρ = ρ)
    (hpair : Measure.map (fun x : ℕ → ℝ => (x 0, x 1)) ρ = μ.prod μ)
    (i : ℕ) : Measure.map (fun x : ℕ → ℝ => x i) ρ = μ :=
  (map_eval_eq_of_swap_invariant ρ hswap i).trans
    (map_eval_zero_of_first_pair_product ρ μ hpair)

/-- Every distinct pair has the actual full product law μ×μ. -/
theorem map_pair_eval_of_swap_invariant_pair_product (ρ : Measure (ℕ → ℝ))
    (μ : Measure ℝ)
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ρ = ρ)
    (hpair : Measure.map (fun x : ℕ → ℝ => (x 0, x 1)) ρ = μ.prod μ)
    (i j : ℕ) (hij : i ≠ j) :
    Measure.map (fun x : ℕ → ℝ => (x i, x j)) ρ = μ.prod μ :=
  (map_pair_eval_eq_first_of_swap_invariant ρ hswap i j hij).trans hpair

/-- Swap invariance and a full first product pair law imply actual pairwise
independence of all coordinates under the given finite sequence measure. -/
theorem pairwise_indepFun_eval_of_swap_invariant_pair_product
    (ρ : Measure (ℕ → ℝ)) [IsFiniteMeasure ρ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ρ = ρ)
    (hpair : Measure.map (fun x : ℕ → ℝ => (x 0, x 1)) ρ = μ.prod μ) :
    Pairwise (fun i j : ℕ => IndepFun (fun x : ℕ → ℝ => x i) (fun x : ℕ → ℝ => x j) ρ) := by
  intro i j hij
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mpr
  rw [map_eval_of_swap_invariant_pair_product ρ μ hswap hpair i,
    map_eval_of_swap_invariant_pair_product ρ μ hswap hpair j]
  exact map_pair_eval_of_swap_invariant_pair_product ρ μ hswap hpair i j hij

/-- The generic iid theorem assumes literal swap invariance
and the FULL first product pair law. All marginals and pairwise independence
are supplied by the preceding pushforward identities. -/
theorem measure_eq_infinitePi_of_swap_invariant_first_pair_product
    (ρ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ρ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hswap : ∀ i j : ℕ, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ρ = ρ)
    (hpair : Measure.map (fun x : ℕ → ℝ => (x 0, x 1)) ρ = μ.prod μ) :
    ρ = Measure.infinitePi (fun _ : ℕ => μ) :=
  measure_eq_infinitePi_of_swap_invariant_pairwise_independent ρ μ hswap
    (map_eval_of_swap_invariant_pair_product ρ μ hswap hpair)
    (pairwise_indepFun_eval_of_swap_invariant_pair_product ρ μ hswap hpair)

end OrbitalBeta.Foundations
