module

public import LaguerrePolyaEvolutions.ConditionalUniqueness
public import Mathlib.Probability.Kernel.Composition.Comp

/-! The Chapman–Kolmogorov law in Proposition 3.5 follows by applying the
original-filtration identities to deterministic-start weak solutions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

/-- Existence from each deterministic state and the common original-filtration transition
identities give a Borel Markov semigroup, acting on every weak solution. -/
theorem exists_markovSemigroup_of_terminalIdentities {S : Type} [TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S] {value : S → Entire} {L : Drift}
    {Q : Entire → ℂ → ℂ → ℂ} (K : Time → Kernel S S) (hK : ∀ t, IsMarkovKernel (K t))
    (hE : ∀ g : S, ∃ μ : PathLaw S, AdmitsLaw value L Q g μ)
    (hM : ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
      (X : Ω → Path S), WeakSolution value L Q P F X →
      OriginalFiltrationMarkovTerminals (fun r t => K (t - r)) (P : Measure Ω) F X) :
    ∃ J : Time → Kernel S S, (∀ t, IsMarkovKernel (J t)) ∧ J 0 = Kernel.id ∧
      (∀ r t, J (r + t) = J t ∘ₖ J r) ∧
      ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
        (X : Ω → Path S), WeakSolution value L Q P F X →
          OriginalFiltrationMarkov (fun r t => J (t - r)) (P : Measure Ω) F X := by
  let J (t : Time) := if t = 0 then Kernel.id else K t
  have hJ (t : Time) : IsMarkovKernel (J t) := by
    unfold J
    split_ifs
    · infer_instance
    · exact hK t
  have hJ0 : J 0 = Kernel.id := by simp [J]
  have hadapt {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {F : Filtration Time m} {X : Ω → Path S} (hX : WeakSolution value L Q P F X) :
      Adapted F (fun t ω => X ω t) := by
    intro t
    rw [BorelSpace.measurable_eq (α := S)]
    exact hX.2.2.1 t
  have hTerm {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
      (X : Ω → Path S) (hX : WeakSolution value L Q P F X) :
      OriginalFiltrationMarkovTerminals (fun r t => J (t - r)) (P : Measure Ω) F X := by
    intro r t hrt A hA
    have hne : t - r ≠ 0 := (tsub_pos_of_lt hrt).ne'
    simpa only [J, ite_eq_right hne] using hM P F X hX r t hrt hA
  refine ⟨J, hJ, hJ0, ?_, fun P F X hX =>
    (hTerm P F X hX).toMarkov (hadapt hX) (fun r t _ => hJ (t - r))⟩
  intro r t
  by_cases ht : t = 0
  · subst t
    simp [hJ0]
  have ht0 : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
  apply Kernel.ext
  intro g
  obtain ⟨μ, Ω, m, P, F, X, hX, hstart, _⟩ := hE g
  let _ : MeasurableSpace Ω := m
  have hmap0 : ((P : Measure Ω).map (fun ω => X ω 0)) = Measure.dirac g := by
    rw [Measure.map_congr hstart, Measure.map_const, measure_univ, one_smul]
  have hstate (s : Time) : ((P : Measure Ω).map (fun ω => X ω s)) = J s g := by
    by_cases hs : s = 0
    · subst s
      rw [hJ0, Kernel.id_apply]
      exact hmap0
    · have hs0 : 0 < s := lt_of_le_of_ne bot_le (Ne.symm hs)
      have h := hTerm P F X hX 0 s hs0 (MeasurableSet.univ : MeasurableSet[F 0] univ)
      simp only [Measure.restrict_univ, tsub_zero, hmap0, Measure.dirac_bind (J s).measurable] at h
      exact h
  have hrt : r < r + t := lt_add_of_pos_right r ht0
  have h := hTerm P F X hX r (r + t) hrt (MeasurableSet.univ : MeasurableSet[F r] univ)
  simp only [Measure.restrict_univ, add_tsub_cancel_left, hstate (r + t), hstate r] at h
  rw [Kernel.comp_apply]
  exact h

/-- The positive Markov-semigroup conclusion of Proposition 3.5. -/
theorem exists_positive_markovSemigroup_of_probeDuality (θ : ℝ) (κ : PositiveBranch)
    (D : Time → (n : ℕ) → (Fin n → PositiveRational) → EPlus → ℝ)
    (hDm : ∀ T n q, Measurable (D T n q))
    (hD : ProbeTestDuality Subtype.val (positiveDrift θ κ) Q positiveRationalProduct D)
    (hE : ∀ g : EPlus, ∃ μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift θ κ) Q g μ) :
    ∃ K : Time → Kernel EPlus EPlus, (∀ T, IsMarkovKernel (K T)) ∧ K 0 = Kernel.id ∧
      (∀ r t, K (r + t) = K t ∘ₖ K r) ∧
      ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
        (X : Ω → Path EPlus), WeakSolution Subtype.val (positiveDrift θ κ) Q P F X →
        OriginalFiltrationMarkov (fun r t => K (t - r)) (P : Measure Ω) F X := by
  obtain ⟨K, hK, hM⟩ := exists_positive_markovFamily_of_probeDuality θ κ D hDm hD hE
  exact exists_markovSemigroup_of_terminalIdentities K hK hE hM

/-- The signed Markov-semigroup conclusion of Proposition 3.5. -/
theorem exists_signed_markovSemigroup_of_probeDuality (a b : ℝ)
    (D : Time → (n : ℕ) → (Fin n → NonzeroRational) → E → ℂ)
    (hDm : ∀ T n q, Measurable (D T n q))
    (hD : ProbeTestDuality Subtype.val (signedDrift a b) QHP signedRationalProduct D)
    (hE : ∀ g : E, ∃ μ : PathLaw E, AdmitsLaw Subtype.val (signedDrift a b) QHP g μ) :
    ∃ K : Time → Kernel E E, (∀ T, IsMarkovKernel (K T)) ∧ K 0 = Kernel.id ∧
      (∀ r t, K (r + t) = K t ∘ₖ K r) ∧
      ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
        (X : Ω → Path E), WeakSolution Subtype.val (signedDrift a b) QHP P F X →
        OriginalFiltrationMarkov (fun r t => K (t - r)) (P : Measure Ω) F X := by
  obtain ⟨K, hK, hM⟩ := exists_signed_markovFamily_of_probeDuality a b D hDm hD hE
  exact exists_markovSemigroup_of_terminalIdentities K hK hE hM

end LaguerrePolyaEvolutions
