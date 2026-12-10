module

public import OV.Forward
public import OV.Fatou
public import OV.Jets
public import OV.Injectivity
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

/-- Passing to any sequence of indices tending to infinity preserves (5). -/
theorem Converges.subsequence {size : ℕ → ℕ} {x : (N : ℕ) → Tuple (size N)} {ω : Parameters}
    (h : Converges x ω) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Converges (fun n => x (φ n)) ω := by
  intro u hu z hz
  obtain ⟨t, ht, he⟩ := h u hu z hz
  exact ⟨t, ht, hφ.eventually he⟩

/-- Every subsequence of a convergent polynomial sequence has a further subsequence
whose full padded reciprocal-root coordinates converge to an admissible parameter point. -/
theorem Converges.coordinate_subsequence {size : ℕ → ℕ}
    {x : (N : ℕ) → Tuple (size N)} {ω : Parameters} (h : Converges x ω)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ (ms : ℕ → ℕ) (ν : Parameters),
      Conditions (fun n => x (ns (ms n))) ν ∧ E ν = E ω := by
  obtain ⟨hγ, hδ⟩ := h.moments
  let B := ω.delta + 2
  let S : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
    {p | (∀ i, p.1 i ∈ Set.Icc 0 B) ∧ (∀ i, p.2 i ∈ Set.Icc 0 B)}
  have hS : IsCompact S :=
    (isCompact_pi_infinite (fun _ : ℕ => isCompact_Icc)).prod
      (isCompact_pi_infinite (fun _ : ℕ => isCompact_Icc))
  have hbounded : ∀ᶠ n in atTop, ((x (ns n)).pos, (x (ns n)).neg) ∈ S := by
    have hs := (hδ.comp hns).eventually_le_const (lt_add_one ω.delta)
    filter_upwards [hs] with n hn
    change (x (ns n)).sumSq ≤ ω.delta + 1 at hn
    have hω := ω.delta_nonneg
    constructor
    · intro i
      refine ⟨(x (ns n)).pos_nonneg i, ?_⟩
      have hi := (x (ns n)).pos_sq_le_sumSq i
      dsimp [B]
      nlinarith [sq_nonneg ((x (ns n)).pos i - 1)]
    · intro i
      refine ⟨(x (ns n)).neg_nonneg i, ?_⟩
      have hi := (x (ns n)).neg_sq_le_sumSq i
      dsimp [B]
      nlinarith [sq_nonneg ((x (ns n)).neg i - 1)]
  obtain ⟨v, hv, ms, hms, hlim⟩ := hS.tendsto_subseq' hbounded.frequently
  have hp : ∀ i, Tendsto (fun n => (x (ns (ms n))).pos i) atTop (𝓝 (v.1 i)) := by
    intro i
    exact tendsto_pi_nhds.mp ((continuous_fst.tendsto v).comp hlim) i
  have hn : ∀ i, Tendsto (fun n => (x (ns (ms n))).neg i) atTop (𝓝 (v.2 i)) := by
    intro i
    exact tendsto_pi_nhds.mp ((continuous_snd.tendsto v).comp hlim) i
  have hindices := hns.comp hms.tendsto_atTop
  obtain ⟨ν, _, _, _, _, hν⟩ := parameters_of_limits hp hn (hγ.comp hindices) (hδ.comp hindices)
  have hνpoly := hν.converges
  have hωpoly := h.subsequence hindices
  have he : E ν = E ω := by
    ext z
    exact tendsto_nhds_unique (hνpoly.tendsto_at (Set.mem_univ z))
      (hωpoly.tendsto_at (Set.mem_univ z))
  exact ⟨ms, ν, hν, he⟩

/-- Converse implication in Proposition 2.5. Compactness and repeated cancellation
of canonical factors replace the paper's invocation of Hurwitz's theorem. -/
theorem Converges.conditions {size : ℕ → ℕ} {x : (N : ℕ) → Tuple (size N)} {ω : Parameters}
    (h : Converges x ω) : Conditions x ω := by
  obtain ⟨hγ, hδ⟩ := h.moments
  refine ⟨?_, ?_, hγ, hδ⟩
  · intro i
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, ν, hν, he⟩ := h.coordinate_subsequence hns
    obtain ⟨hp, hn⟩ := E_coordinates_injective he
    exact ⟨ms, by simpa only [hp] using hν.1 i⟩
  · intro i
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, ν, hν, he⟩ := h.coordinate_subsequence hns
    obtain ⟨hp, hn⟩ := E_coordinates_injective he
    exact ⟨ms, by simpa only [hn] using hν.2.1 i⟩

end OV
