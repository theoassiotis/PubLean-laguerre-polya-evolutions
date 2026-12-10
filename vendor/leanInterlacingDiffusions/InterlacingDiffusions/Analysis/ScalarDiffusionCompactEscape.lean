module

public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorLifetime

/-! Finite interior lifetime entails actual escape from every interior compact
set along the constructed spatial exit sequence. No Feller endpoint type is
inferred from this pathwise interior maximality property. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions

/-- Every interior compact set is eventually strictly inside the constructed
nested interval exhaustion. -/
theorem ScalarInteriorExhaustion.eventually_contains_compact {I : Set ℝ} {x : ℝ}
    (E : ScalarInteriorExhaustion I x) {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I) :
    ∃ N : ℕ, ∀ n, N ≤ n → K ⊆ Ioo (E.lower n) (E.upper n) := by
  obtain ⟨N, hN⟩ := hK.elim_directed_cover (fun n => Ioo (E.lower n) (E.upper n))
    (fun _ => isOpen_Ioo)
    (fun y hy => mem_iUnion.mpr (E.covers y (hKI hy)))
    (Monotone.directed_le (fun m n h => Ioo_subset_Ioo (E.lower_antitone h) (E.upper_monotone h)))
  refine ⟨N, fun n hn => hN.trans ?_⟩
  exact Ioo_subset_Ioo (E.lower_antitone hn) (E.upper_monotone hn)

namespace Stochastic.ScalarInteriorFamily
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- At a finite interior lifetime, the actual exit states eventually lie
outside every compact subset of I. Thus the finite lifetime cannot be caused
by the growing artificial finite horizons. -/
theorem finite_lifetime_compact_escape : ∀ᵐ ω ∂P, ∀ L : ℝ≥0,
    F.lifetime ω = (L : WithTop ℝ≥0) → ∀ K : Set ℝ, IsCompact K → K ⊆ I →
      ∃ N : ℕ, ∀ n, N ≤ n → F.path (F.clock n ω) ω ∉ K := by
  filter_upwards [F.finite_lifetime_spatial_exit] with ω he L hL K hK hKI
  obtain ⟨N, hN⟩ := E.eventually_contains_compact hK hKI
  obtain ⟨M, hM⟩ := scalarInteriorHorizon_covers L
  refine ⟨max N M, ?_⟩
  intro n hn hmem
  have htime : L < scalarInteriorHorizon n :=
    hM.trans_le (scalarInteriorHorizon_monotone ((le_max_right N M).trans hn))
  have hstrict := hN n ((le_max_left N M).trans hn) hmem
  rcases he L hL n htime with hl | hu
  · rw [hl] at hstrict
    exact (lt_irrefl _ hstrict.1)
  · rw [hu] at hstrict
    exact (lt_irrefl _ hstrict.2)

end Stochastic.ScalarInteriorFamily
end InterlacingDiffusions
