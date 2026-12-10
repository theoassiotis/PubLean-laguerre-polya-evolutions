module

public import MatrixBougerol.PicardLawTransportCanonical

/-! Joint laws of all finite Picard histories. Every induction step uses
actual canonical integrals and the actual ordinary integral recurrence. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.PicardLawTransportStep
open MatrixBougerol.PicardLawTransportBrownian MatrixBougerol.CanonicalItoLawTransport

namespace MatrixBougerol.PicardLawTransportInduction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {n m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ}

theorem canonical_step_eq_history
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (hb : ∀ i, Continuous (fun z => b z i))
    (hσ : ∀ i a, Continuous (fun z => σ z i a))
    (x₀ : Fin n → ℝ) (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (k : ℕ)
    (hXa : StronglyAdapted ℱ (X k))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hrec : ∀ᵐ ω ∂P, ∀ T i, X (k + 1) T ω i = x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => σ (X k t ω) i a)
        (fun t => (hσ i a).comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ h => (hσ i a).comp h) T ω) :
    (fun ω => stepOutput x₀ b k (canonicalObservation hB ℱ hBa hind σ hσ X k hXa hXc ω))
      =ᵐ[P] picardHistory B X (k + 1) := by
  have hd (i) := (adaptedTimePrimitive_spec P (fun t ω => b (X k t ω) i)
    (hXc.mono fun _ h => (hb i).comp h)).1
  filter_upwards [hrec, ae_all_iff.mpr hd] with ω hr hdω
  funext z
  rcases z with p | ⟨j, T, i⟩
  · rfl
  · by_cases hj : j ≤ k
    · have hj' : j ≤ k + 1 := hj.trans (Nat.le_succ k)
      simp only [stepOutput, ite_eq_left hj, canonicalObservation, itoObservation,
        picardHistory, min_eq_left hj, min_eq_left hj']
    · have hj' : k + 1 ≤ j := by omega
      simp only [stepOutput, ite_eq_right hj, picardHistory, min_eq_right hj']
      rw [hr T i]
      simp only [canonicalObservation, itoObservation, picardHistory, min_self,
        adaptedTimePrimitive, uniformTimeWeightSum]
      change x₀ i + adaptedTimePrimitive (fun t ω => b (X k t ω) i) T ω + _ = _
      rw [hdω i T]

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {C : Fin m → ℝ≥0 → Ω' → ℝ}

/-- All finite joint Picard history laws agree across independent Brownian
models, under genuine actual canonical recurrences. Convergence of the
iterates is not an input to this induction. -/
theorem picard_history_identDistrib
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (hBi : iIndepFun (fun a ω t => B a t ω) P)
    (hC : ∀ a, IsBrownianReal (C a) Q) (𝒢 : Filtration ℝ≥0 mΩ')
    (hCa : ∀ a, StronglyAdapted 𝒢 (C a))
    (hinc : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C a t ω - C a s ω) inferInstance) (𝒢 s) Q)
    (hCi : iIndepFun (fun a ω t => C a t ω) Q)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (hb : ∀ i, Continuous (fun z => b z i))
    (hσ : ∀ i a, Continuous (fun z => σ z i a))
    (x₀ : Fin n → ℝ) (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (Y : ℕ → ℝ≥0 → Ω' → Fin n → ℝ)
    (hX0 : X 0 = fun _ _ => x₀) (hY0 : Y 0 = fun _ _ => x₀)
    (hXa : ∀ k, StronglyAdapted ℱ (X k)) (hYa : ∀ k, StronglyAdapted 𝒢 (Y k))
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hYc : ∀ k, ∀ᵐ ω ∂Q, Continuous (fun t => Y k t ω))
    (hXrec : ∀ᵐ ω ∂P, ∀ k T i, X (k + 1) T ω i = x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => σ (X k t ω) i a)
        (fun t => (hσ i a).comp_stronglyMeasurable (hXa k t))
        ((hXc k).mono fun _ h => (hσ i a).comp h) T ω)
    (hYrec : ∀ᵐ ω ∂Q, ∀ k T i, Y (k + 1) T ω i = x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y k r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hC a) 𝒢 (hCa a) (hinc a)
        (fun t ω => σ (Y k t ω) i a)
        (fun t => (hσ i a).comp_stronglyMeasurable (hYa k t))
        ((hYc k).mono fun _ h => (hσ i a).comp h) T ω) :
    ∀ k, IdentDistrib (picardHistory B X k) (picardHistory C Y k) P Q := by
  intro k
  induction k with
  | zero =>
      have hdriver := brownian_family_identDistrib
        (fun a => (hB a).toIsPreBrownianReal) (fun a => (hC a).toIsPreBrownianReal)
        (fun a t => ((hBa a t).mono (ℱ.le t)).measurable)
        (fun a t => ((hCa a t).mono (𝒢.le t)).measurable) hBi hCi
      let F := fun f : Fin m → ℝ≥0 → ℝ => fun z : HistoryIndex n m =>
        match z with | .inl (a, t) => f a t | .inr (_, _, i) => x₀ i
      have hm : Measurable F := by
        apply Measurable.of_eval
        intro z
        rcases z with ⟨a, t⟩ | ⟨j, t, i⟩
        · exact (measurable_pi_apply t).comp (measurable_pi_apply a)
        · exact measurable_const
      convert hdriver.comp hm using 1 <;>
        funext ω z <;> cases z <;> simp [F, picardHistory, hX0, hY0]
  | succ k ih =>
      have ho := canonical_picard_step_identDistrib hB ℱ hBa hind hC 𝒢 hCa hinc
        b σ hb hσ x₀ X Y k (hXa k) (hYa k) (hXc k) (hYc k) ih
      have hx := canonical_step_eq_history hB ℱ hBa hind b σ hb hσ x₀ X k (hXa k) (hXc k)
        (hXrec.mono fun _ h => h k)
      have hy := canonical_step_eq_history hC 𝒢 hCa hinc b σ hb hσ x₀ Y k (hYa k) (hYc k)
        (hYrec.mono fun _ h => h k)
      exact (IdentDistrib.of_ae_eq ho.aemeasurable_fst hx).symm.trans
        (ho.trans (IdentDistrib.of_ae_eq ho.aemeasurable_snd hy))

end MatrixBougerol.PicardLawTransportInduction
