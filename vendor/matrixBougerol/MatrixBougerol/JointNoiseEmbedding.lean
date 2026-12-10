module

public import MatrixBougerol.DeterministicExponentialIto

/-! Embedding the canonical integral of either tagged driver subfamily into
one common finite driver family. All integrals use the same filtration. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal MatrixBougerol.DeterministicExponentialIto

namespace MatrixBougerol.JointNoiseEmbedding

/-- A coefficient on one driver block, extended by zero to the other block. -/
def taggedCoeff {Ω J : Type*} (tag : Bool) (K : J → ℝ≥0 → Ω → ℝ)
    (p : Bool × J) : ℝ≥0 → Ω → ℝ :=
  if p.1 = tag then K p.2 else fun _ _ => 0

lemma taggedCoeff_adapted {Ω J : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (tag : Bool) (K : J → ℝ≥0 → Ω → ℝ)
    (hKa : ∀ j, StronglyAdapted ℱ (K j)) (p : Bool × J) :
    StronglyAdapted ℱ (taggedCoeff tag K p) := by
  by_cases hp : p.1 = tag
  · simpa only [taggedCoeff, hp, ite_true] using hKa p.2
  · simp only [taggedCoeff, hp, ite_false]
    exact fun _ => stronglyMeasurable_const

lemma taggedCoeff_continuous {Ω J : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (tag : Bool) (K : J → ℝ≥0 → Ω → ℝ)
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω)) (p : Bool × J) :
    ∀ᵐ ω ∂P, Continuous (fun t => taggedCoeff tag K p t ω) := by
  by_cases hp : p.1 = tag
  · simpa only [taggedCoeff, hp, ite_true] using hKc p.2
  · simp only [taggedCoeff, hp, ite_false]
    exact Eventually.of_forall fun _ => continuous_const

variable {Ω J : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (B : (Bool × J) → ℝ≥0 → Ω → ℝ) (hB : ∀ p, IsBrownianReal (B p) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ p, StronglyAdapted ℱ (B p))
  (hind : ∀ p s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B p t ω - B p s ω) inferInstance) (ℱ s) P)
  (tag : Bool) (K : J → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
  (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))

/-- Every integral in the unused block really vanishes, on one event for all
times. This uses the canonical integral of zero, not a formal zero symbol. -/
theorem tagged_ito_eq_zero (p : Bool × J) (hp : p.1 ≠ tag) :
    ∀ᵐ ω ∂P, ∀ T,
      continuousLocalIto (hB p) ℱ (hBa p) (hind p) (taggedCoeff tag K p)
        (taggedCoeff_adapted ℱ tag K hKa p) (taggedCoeff_continuous tag K hKc p) T ω = 0 := by
  apply continuousLocalIto_of_zero
  intro t ω
  simp only [taggedCoeff, hp, ite_false]

/-- The common-family canonical integral sum equals the selected subfamily
sum, simultaneously for all times. Distinct-driver independence is not used
by this linear embedding, and the filtration is identical on both sides. -/
theorem tagged_sum_ito [Fintype J] :
    ∀ᵐ ω ∂P, ∀ T,
      (∑ p, continuousLocalIto (hB p) ℱ (hBa p) (hind p) (taggedCoeff tag K p)
        (taggedCoeff_adapted ℱ tag K hKa p) (taggedCoeff_continuous tag K hKc p) T ω) =
      ∑ j, continuousLocalIto (hB (tag, j)) ℱ (hBa (tag, j)) (hind (tag, j))
        (K j) (hKa j) (hKc j) T ω := by
  have hzero (j : J) := tagged_ito_eq_zero B hB ℱ hBa hind tag K hKa hKc (!tag, j)
    (by cases tag <;> intro h <;> cases h)
  filter_upwards [ae_all_iff.mpr hzero] with ω hω
  intro T
  have hpoint (p : Bool × J) :
      continuousLocalIto (hB p) ℱ (hBa p) (hind p) (taggedCoeff tag K p)
        (taggedCoeff_adapted ℱ tag K hKa p) (taggedCoeff_continuous tag K hKc p) T ω =
      if p.1 = tag then continuousLocalIto (hB (tag, p.2)) ℱ (hBa (tag, p.2))
        (hind (tag, p.2)) (K p.2) (hKa p.2) (hKc p.2) T ω else 0 := by
    rcases p with ⟨b, j⟩
    cases tag <;> cases b
    · rfl
    · exact hω j T
    · exact hω j T
    · rfl
  simp_rw [hpoint]
  cases tag <;> simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero]

/-- An actual SDE residual expressed with the selected driver block is also
the canonical common-family SDE residual for its zero-extended coefficients. -/
theorem tagged_sde [Fintype J] (X a : ℝ≥0 → Ω → ℝ)
    (hXI : ∀ T, (fun ω => X T ω - X 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB (tag, j)) ℱ (hBa (tag, j)) (hind (tag, j))
        (K j) (hKa j) (hKc j) T ω) :
    ∀ T, (fun ω => X T ω - X 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P]
      fun ω => ∑ p, continuousLocalIto (hB p) ℱ (hBa p) (hind p) (taggedCoeff tag K p)
        (taggedCoeff_adapted ℱ tag K hKa p) (taggedCoeff_continuous tag K hKc p) T ω := by
  intro T
  exact (hXI T).trans ((tagged_sum_ito B hB ℱ hBa hind tag K hKa hKc).mono
    fun _ h => (h T).symm)

/-- The same SDE embedding preserves a single probability-one event on which
the actual residual equality holds at every time. -/
theorem tagged_sde_allTime [Fintype J] (X a : ℝ≥0 → Ω → ℝ)
    (hXI : ∀ᵐ ω ∂P, ∀ T, X T ω - X 0 ω -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =
      ∑ j, continuousLocalIto (hB (tag, j)) ℱ (hBa (tag, j)) (hind (tag, j))
        (K j) (hKa j) (hKc j) T ω) :
    ∀ᵐ ω ∂P, ∀ T, X T ω - X 0 ω -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =
      ∑ p, continuousLocalIto (hB p) ℱ (hBa p) (hind p) (taggedCoeff tag K p)
        (taggedCoeff_adapted ℱ tag K hKa p) (taggedCoeff_continuous tag K hKc p) T ω := by
  filter_upwards [hXI, tagged_sum_ito B hB ℱ hBa hind tag K hKa hKc] with ω hω he
  intro T
  exact (hω T).trans (he T).symm

end MatrixBougerol.JointNoiseEmbedding
