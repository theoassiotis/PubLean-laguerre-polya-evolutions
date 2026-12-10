module

public import InterlacingDiffusions.Analysis.ScalarDiffusionSmoothStep

/-! Actual finite-lifetime nonoscillation under (R). Countably many genuine
smooth-step trace constructions yield one event valid for all interior real
level pairs and every finite lifetime, with no source endpoint law assumed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace InterlacingDiffusions

theorem scalarSmoothStep_nonoscillation {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    {p q z : ℝ} (hpq : p<q)
    (h : Tendsto (fun t => scalarSmoothStep p q (X t)) l (𝓝 z)) :
    (∀ᶠ t in l,X t<q) ∨ (∀ᶠ t in l,p<X t) := by
  by_cases hz : z≤1/2
  · left
    have he := h.eventually (isOpen_Iio.mem_nhds (show z<(3/4 : ℝ) by linarith))
    filter_upwards [he] with t ht
    by_contra! hq
    rw [scalarSmoothStep_one hpq hq] at ht
    norm_num at ht
  · right
    have he := h.eventually (isOpen_Ioi.mem_nhds (show (1/4 : ℝ)<z by linarith))
    filter_upwards [he] with t ht
    by_contra! hp
    rw [scalarSmoothStep_zero hpq hp] at ht
    norm_num at ht

end InterlacingDiffusions

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily
open LaguerreGeneral.Internal
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

theorem finite_lifetime_nonoscillation_at_levels
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) (p q : ℝ) (hpq : p<q) (hI : Icc p q ⊆ I)
    (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0,L≤T → F.lifetime ω=(L : WithTop ℝ≥0) →
      (∀ᶠ t in 𝓝[<] L,F.path t ω<q) ∨ (∀ᶠ t in 𝓝[<] L,p<F.path t ω) := by
  obtain ⟨trace,hm,htrace⟩ := F.exists_smoothStep_finite_lifetime_trace hnull R p q hpq hI T
  exact htrace.mono fun ω h L hLT hL => scalarSmoothStep_nonoscillation hpq (h L hLT hL)

/-- One full event works for every real pair of interior levels and every
finite actual lifetime. Artificial deterministic horizons are removed by a
countable cover; real level pairs are handled by rational separating tests. -/
theorem finite_lifetime_nonoscillation
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) :
    ∀ᵐ ω ∂P, ∀ L : ℝ≥0,F.lifetime ω=(L : WithTop ℝ≥0) →
      ∀ p q : ℝ,p<q → Icc p q ⊆ I →
        (∀ᶠ t in 𝓝[<] L,F.path t ω<q) ∨ (∀ᶠ t in 𝓝[<] L,p<F.path t ω) := by
  have he (n : ℕ) (p q : ℚ) : ∀ᵐ ω ∂P,
      (p : ℝ)<q → Icc (p : ℝ) (q : ℝ) ⊆ I →
      ∀ L : ℝ≥0,L≤scalarInteriorHorizon n → F.lifetime ω=(L : WithTop ℝ≥0) →
        (∀ᶠ t in 𝓝[<] L,F.path t ω<(q : ℝ)) ∨ (∀ᶠ t in 𝓝[<] L,(p : ℝ)<F.path t ω) := by
    by_cases hpq : (p : ℝ)<q
    · by_cases hI : Icc (p : ℝ) (q : ℝ) ⊆ I
      · exact (F.finite_lifetime_nonoscillation_at_levels hnull R p q hpq hI
          (scalarInteriorHorizon n)).mono fun _ h _ _ => h
      · exact Eventually.of_forall fun _ _ hh => False.elim (hI hh)
    · exact Eventually.of_forall fun _ hh => False.elim (hpq hh)
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => he n p q]
    with ω he L hL p q hpq hI
  obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers L
  obtain ⟨r,hpr,hrq⟩ := exists_rat_btwn hpq
  obtain ⟨s,hrs,hsq⟩ := exists_rat_btwn hrq
  have hIrs : Icc (r : ℝ) (s : ℝ) ⊆ I := (Icc_subset_Icc hpr.le hsq.le).trans hI
  rcases he n r s hrs hIrs L hn.le hL with h | h
  · exact Or.inl (h.mono fun _ ht => ht.trans hsq)
  · exact Or.inr (h.mono fun _ ht => hpr.trans ht)

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
