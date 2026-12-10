module

public import MatrixBougerol.PicardLawTransportMaps
public import MatrixBougerol.CanonicalItoLawTransport






@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.PicardLawTransportMaps
open MatrixBougerol.CanonicalItoLawTransport

namespace MatrixBougerol.PicardLawTransportStep

abbrev HistoryIndex (n m : ℕ) := (Fin m × ℝ≥0) ⊕ (ℕ × ℝ≥0 × Fin n)

def picardHistory {Ω : Type*} {n m : ℕ} (B : Fin m → ℝ≥0 → Ω → ℝ)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (k : ℕ) (ω : Ω) : HistoryIndex n m → ℝ
  | .inl (a, t) => B a t ω
  | .inr (j, t, i) => X (min j k) t ω i

def historyState {n m : ℕ} (f : HistoryIndex n m → ℝ) (k : ℕ)
    (t : ℝ≥0) (i : Fin n) : ℝ := f (.inr (k, t, i))

theorem measurable_historyState {n m : ℕ} (k : ℕ) :
    Measurable (fun f : HistoryIndex n m → ℝ => historyState f k) := by
  apply Measurable.of_eval
  intro t
  exact Measurable.of_eval fun i => measurable_pi_apply _

noncomputable def stepInput {n m : ℕ} (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (k : ℕ) (f : HistoryIndex n m → ℝ) :
    ((Fin n × Fin m) → ℝ≥0 → ℝ) ×
      ((Fin n × Fin m) → ℝ≥0 → ℝ) × (HistoryIndex n m → ℝ) :=
  (fun p t => f (.inl (p.2, t)), fun p t => σ (historyState f k t) p.1 p.2, f)

theorem measurable_stepInput {n m : ℕ} (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (hσ : ∀ i a, Continuous (fun z => σ z i a)) (k : ℕ) :
    Measurable (stepInput σ k) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun p => Measurable.of_eval fun t => measurable_pi_apply _
  · apply Measurable.prodMk
    · apply Measurable.of_eval
      intro p
      apply Measurable.of_eval
      intro t
      exact (hσ p.1 p.2).measurable.comp (Measurable.of_eval fun i => measurable_pi_apply _)
    · exact measurable_id

noncomputable def stepOutput {n m : ℕ} (x₀ : Fin n → ℝ)
    (b : (Fin n → ℝ) → Fin n → ℝ) (k : ℕ)
    (f : (((Fin n × Fin m) × ℝ≥0) ⊕ HistoryIndex n m) → ℝ) : HistoryIndex n m → ℝ
  | .inl p => f (.inr (.inl p))
  | .inr (j, t, i) => if j ≤ k then f (.inr (.inr (j, t, i))) else
      x₀ i + adaptedTimePrimitive
        (fun s (g : (((Fin n × Fin m) × ℝ≥0) ⊕ HistoryIndex n m) → ℝ) =>
          b (fun l => g (.inr (.inr (k, s, l)))) i) t f +
        ∑ a : Fin m, f (.inl ((i, a), t))

theorem measurable_stepOutput {n m : ℕ} (x₀ : Fin n → ℝ)
    (b : (Fin n → ℝ) → Fin n → ℝ)
    (hb : ∀ i, Continuous (fun z => b z i)) (k : ℕ) :
    Measurable (stepOutput (m := m) x₀ b k) := by
  classical
  apply Measurable.of_eval
  intro p
  rcases p with p | ⟨j, t, i⟩
  · exact measurable_pi_apply _
  · by_cases hj : j ≤ k
    · simpa only [stepOutput, ite_eq_left hj] using
        (measurable_pi_apply (Sum.inr (Sum.inr (j, t, i))) :
          Measurable (fun f : (((Fin n × Fin m) × ℝ≥0) ⊕ HistoryIndex n m) → ℝ =>
            f (.inr (.inr (j, t, i)))))
    · simp only [stepOutput, ite_eq_right hj]
      apply Measurable.add
      · apply Measurable.add measurable_const
        apply Measurable.limsup
        intro l
        apply Finset.measurable_fun_sum
        intro a ha
        apply Measurable.mul_const
        exact (hb i).measurable.comp (Measurable.of_eval fun q => measurable_pi_apply _)
      · exact Finset.measurable_sum _ fun a _ => measurable_pi_apply _

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} {C : Fin m → ℝ≥0 → Ω' → ℝ}

noncomputable def canonicalObservation
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (hσ : ∀ i a, Continuous (fun z => σ z i a))
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (k : ℕ)
    (hXa : StronglyAdapted ℱ (X k))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X k t ω)) (ω : Ω) :
    (((Fin n × Fin m) × ℝ≥0) ⊕ HistoryIndex n m) → ℝ :=
  fun z => itoObservation (fun p : Fin n × Fin m => hB p.2) ℱ
    (fun p => hBa p.2) (fun p => hind p.2)
    (fun p t ω => σ (X k t ω) p.1 p.2)
    (fun p t => (hσ p.1 p.2).comp_stronglyMeasurable (hXa t))
    (fun p => hXc.mono fun _ h => (hσ p.1 p.2).comp h)
    (fun r ω => picardHistory B X k ω r) z ω

/-- Equal complete history laws give equal laws after one literal canonical
Picard step, including the whole retained history. -/
theorem canonical_picard_step_identDistrib
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (hC : ∀ a, IsBrownianReal (C a) Q) (𝒢 : Filtration ℝ≥0 mΩ')
    (hCa : ∀ a, StronglyAdapted 𝒢 (C a))
    (hinc : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C a t ω - C a s ω) inferInstance) (𝒢 s) Q)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (hb : ∀ i, Continuous (fun z => b z i))
    (hσ : ∀ i a, Continuous (fun z => σ z i a))
    (x₀ : Fin n → ℝ) (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (Y : ℕ → ℝ≥0 → Ω' → Fin n → ℝ) (k : ℕ)
    (hXa : StronglyAdapted ℱ (X k)) (hYa : StronglyAdapted 𝒢 (Y k))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y k t ω))
    (hhist : IdentDistrib (picardHistory B X k) (picardHistory C Y k) P Q) :
    IdentDistrib
      (fun ω => stepOutput x₀ b k
        (canonicalObservation hB ℱ hBa hind σ hσ X k hXa hXc ω))
      (fun ω => stepOutput x₀ b k
        (canonicalObservation hC 𝒢 hCa hinc σ hσ Y k hYa hYc ω)) P Q := by
  have hsX (ω : Ω) : historyState (picardHistory B X k ω) k = fun t => X k t ω := by
    funext t i
    simp only [historyState, picardHistory, min_self]
  have hsY (ω : Ω') : historyState (picardHistory C Y k ω) k = fun t => Y k t ω := by
    funext t i
    simp only [historyState, picardHistory, min_self]
  have hi := hhist.comp (measurable_stepInput σ hσ k)
  change IdentDistrib
    (fun ω => ((fun (p : Fin n × Fin m) t => B p.2 t ω),
      (fun (p : Fin n × Fin m) t => σ (historyState (picardHistory B X k ω) k t) p.1 p.2), picardHistory B X k ω))
    (fun ω => ((fun (p : Fin n × Fin m) t => C p.2 t ω),
      (fun (p : Fin n × Fin m) t => σ (historyState (picardHistory C Y k ω) k t) p.1 p.2), picardHistory C Y k ω)) P Q at hi
  simp only [hsX, hsY] at hi
  have ho := continuousLocalIto_joint_path_identDistrib
    (fun p : Fin n × Fin m => hB p.2) ℱ (fun p => hBa p.2) (fun p => hind p.2)
    (fun p : Fin n × Fin m => hC p.2) 𝒢 (fun p => hCa p.2) (fun p => hinc p.2)
    (fun p t ω => σ (X k t ω) p.1 p.2)
    (fun p t => (hσ p.1 p.2).comp_stronglyMeasurable (hXa t))
    (fun p => hXc.mono fun _ h => (hσ p.1 p.2).comp h)
    (fun p t ω => σ (Y k t ω) p.1 p.2)
    (fun p t => (hσ p.1 p.2).comp_stronglyMeasurable (hYa t))
    (fun p => hYc.mono fun _ h => (hσ p.1 p.2).comp h)
    (fun r ω => picardHistory B X k ω r) (fun r ω => picardHistory C Y k ω r) hi
  exact ho.comp (measurable_stepOutput x₀ b hb k)

end MatrixBougerol.PicardLawTransportStep
