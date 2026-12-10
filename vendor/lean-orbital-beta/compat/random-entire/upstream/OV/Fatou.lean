module

public import OV.Coordinates

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

/-- The Fatou argument following Definition 2.4, proved using finite partial sums. -/
theorem square_sums_le_of_limits {size : ℕ → ℕ} {x : (N : ℕ) → Tuple (size N)} {a b : ℕ → ℝ} {δ : ℝ}
    (ha : ∀ i, Tendsto (fun N => (x N).pos i) atTop (𝓝 (a i)))
    (hb : ∀ i, Tendsto (fun N => (x N).neg i) atTop (𝓝 (b i)))
    (hδ : Tendsto (fun N => (x N).sumSq) atTop (𝓝 δ)) :
    Summable (fun i => (a i) ^ 2) ∧ Summable (fun i => (b i) ^ 2) ∧
      (∑' i, (a i) ^ 2) + (∑' i, (b i) ^ 2) ≤ δ := by
  have hp (n : ℕ) :
      (∑ i ∈ range n, (a i) ^ 2) + (∑ i ∈ range n, (b i) ^ 2) ≤ δ := by
    have h₁ : Tendsto (fun N => ∑ i ∈ range n, ((x N).pos i) ^ 2) atTop
        (𝓝 (∑ i ∈ range n, (a i) ^ 2)) := tendsto_finsetSum _ (fun i _ => (ha i).pow 2)
    have h₂ : Tendsto (fun N => ∑ i ∈ range n, ((x N).neg i) ^ 2) atTop
        (𝓝 (∑ i ∈ range n, (b i) ^ 2)) := tendsto_finsetSum _ (fun i _ => (hb i).pow 2)
    exact le_of_tendsto_of_tendsto (h₁.add h₂) hδ
      (.of_forall fun N => (x N).partial_sq_le_sumSq n)
  have hsa : Summable (fun i => (a i) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) (fun n => by
      have := hp n
      have : 0 ≤ ∑ i ∈ range n, (b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith)
  have hsb : Summable (fun i => (b i) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) (fun n => by
      have := hp n
      have : 0 ≤ ∑ i ∈ range n, (a i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith)
  refine ⟨hsa, hsb, ?_⟩
  exact le_of_tendsto (hsa.hasSum.tendsto_sum_nat.add hsb.hasSum.tendsto_sum_nat)
    (.of_forall hp)

/-- All coordinate limits in Definition 2.4 produce an admissible parameter point;
nonnegativity of gamma2 is a conclusion, not an extra hypothesis. -/
theorem parameters_of_limits {size : ℕ → ℕ} {x : (N : ℕ) → Tuple (size N)} {a b : ℕ → ℝ} {γ δ : ℝ}
    (ha : ∀ i, Tendsto (fun N => (x N).pos i) atTop (𝓝 (a i)))
    (hb : ∀ i, Tendsto (fun N => (x N).neg i) atTop (𝓝 (b i)))
    (hγ : Tendsto (fun N => (x N).sum) atTop (𝓝 γ))
    (hδ : Tendsto (fun N => (x N).sumSq) atTop (𝓝 δ)) :
    ∃ ω : Parameters, ω.pos = a ∧ ω.neg = b ∧ ω.gamma1 = γ ∧ ω.delta = δ ∧
      Conditions x ω := by
  obtain ⟨hsa, hsb, hs⟩ := square_sums_le_of_limits ha hb hδ
  let ω : Parameters := {
    pos := a, neg := b, gamma1 := γ, delta := δ
    pos_nonneg := fun i => ge_of_tendsto (ha i) (.of_forall fun N => (x N).pos_nonneg i)
    neg_nonneg := fun i => ge_of_tendsto (hb i) (.of_forall fun N => (x N).neg_nonneg i)
    pos_ordered := fun i j hij => le_of_tendsto_of_tendsto (ha j) (ha i)
      (.of_forall fun N => (x N).pos_ordered hij)
    neg_ordered := fun i j hij => le_of_tendsto_of_tendsto (hb j) (hb i)
      (.of_forall fun N => (x N).neg_ordered hij)
    pos_sq_summable := hsa, neg_sq_summable := hsb, square_sum_le := hs }
  exact ⟨ω, rfl, rfl, rfl, rfl, ha, hb, hγ, hδ⟩

end OV
