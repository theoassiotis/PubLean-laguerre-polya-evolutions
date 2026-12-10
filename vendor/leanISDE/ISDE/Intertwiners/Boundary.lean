import ISDE.Intertwiners.FellerKernel

/-! The probability-measure part of the boundary construction in Theorem 2.6
of arXiv:2408.00717v2. The Borel identification in Definition 2.3 supplies the
boundary law with the specified coherent finite marginals. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ISDE

variable {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
  {S : Type*} [MeasurableSpace S]

/-- The coherent probability sequences in (24), indexed from zero. -/
abbrev CoherentFamily (L : ∀ n, Kernel (E (n + 1)) (E n)) :=
  ↥{m : ∀ n, ProbabilityMeasure (E n) |
    ∀ n, L n ∘ₘ (m (n + 1) : Measure (E (n + 1))) = (m n : Measure (E n))}

/-- The measurable boundary data in Definition 2.3. The (C_0) conditions
are supplied separately where the Feller property is deduced. -/
structure ProbabilityBoundary (L : ∀ n, Kernel (E (n + 1)) (E n)) (S : Type*)
    [MeasurableSpace S] where
  link (n : ℕ) : Kernel S (E n)
  link_markov (n : ℕ) : IsMarkovKernel (link n)
  link_consistent (n : ℕ) : L n ∘ₖ link (n + 1) = link n
  identify : ProbabilityMeasure S ≃ᵐ CoherentFamily L
  identify_apply (μ : ProbabilityMeasure S) (n : ℕ) :
    ((identify μ).val n : Measure (E n)) = link n ∘ₘ (μ : Measure S)

namespace ProbabilityBoundary

variable {L : ∀ n, Kernel (E (n + 1)) (E n)} (B : ProbabilityBoundary L S)

theorem probabilityMeasure_ext {μ ν : ProbabilityMeasure S}
    (h : ∀ n, B.link n ∘ₘ (μ : Measure S) = B.link n ∘ₘ (ν : Measure S)) : μ = ν := by
  apply B.identify.injective
  apply Subtype.ext
  funext n
  apply Subtype.ext
  change ((B.identify μ).val n : Measure (E n)) = ((B.identify ν).val n : Measure (E n))
  rw [B.identify_apply, B.identify_apply, h]

theorem markovKernel_ext {κ η : Kernel S S} [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ n, B.link n ∘ₖ κ = B.link n ∘ₖ η) : κ = η := by
  ext x A hA
  have hμ : (⟨κ x, inferInstance⟩ : ProbabilityMeasure S) = ⟨η x, inferInstance⟩ := by
    apply B.probabilityMeasure_ext
    intro n
    change B.link n ∘ₘ κ x = B.link n ∘ₘ η x
    rw [← Kernel.comp_apply, ← Kernel.comp_apply, h]
  exact congrArg (fun (μ : ProbabilityMeasure S) => (μ : Measure S) A) hμ

variable (P : ∀ n, MarkovSemigroup (E n))
variable (hP : ∀ n t, L n ∘ₖ (P (n + 1)).kernel t = (P n).kernel t ∘ₖ L n)

private noncomputable def evolvedLevels (t : Time) (x : S) : CoherentFamily L :=
  ⟨fun n =>
    letI := B.link_markov n
    letI := (P n).markov t
    ⟨((P n).kernel t ∘ₖ B.link n) x, inferInstance⟩, by
      intro n
      change L n ∘ₘ (((P (n + 1)).kernel t ∘ₖ B.link (n + 1)) x) =
        ((P n).kernel t ∘ₖ B.link n) x
      rw [← Kernel.comp_apply, ← Kernel.comp_assoc, hP, Kernel.comp_assoc,
        B.link_consistent]⟩

private theorem measurable_evolvedLevels (t : Time) :
    Measurable (B.evolvedLevels P hP t) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro n
  exact (((P n).kernel t ∘ₖ B.link n).measurable).subtype_mk

/-- Recover the boundary transition law from its evolved finite laws. -/
noncomputable def boundaryTransition (t : Time) : Kernel S S :=
  ⟨fun x => (B.identify.symm (B.evolvedLevels P hP t x) : Measure S),
    measurable_subtype_coe.comp
      (B.identify.symm.measurable.comp (B.measurable_evolvedLevels P hP t))⟩

instance boundaryTransition_markov (t : Time) : IsMarkovKernel (B.boundaryTransition P hP t) :=
  ⟨fun x => (B.identify.symm (B.evolvedLevels P hP t x)).prop⟩

theorem boundaryTransition_intertwines (t : Time) (n : ℕ) :
    B.link n ∘ₖ B.boundaryTransition P hP t = (P n).kernel t ∘ₖ B.link n := by
  ext x A hA
  have he := congrArg
    (fun (m : CoherentFamily L) => (m.val n : Measure (E n)))
    (B.identify.apply_symm_apply (B.evolvedLevels P hP t x))
  rw [B.identify_apply] at he
  change B.link n ∘ₘ (B.boundaryTransition P hP t x) = ((P n).kernel t ∘ₖ B.link n) x at he
  rw [Kernel.comp_apply]
  exact congrArg (fun μ : Measure (E n) => μ A) he

/-- The boundary transition family is a Markov semigroup. Its action on the
links is fixed by the finite semigroups. -/
noncomputable def boundaryMarkovSemigroup : MarkovSemigroup S where
  kernel := B.boundaryTransition P hP
  markov := fun _ => inferInstance
  zero := by
    apply B.markovKernel_ext
    intro n
    rw [B.boundaryTransition_intertwines, (P n).zero, Kernel.id_comp, Kernel.comp_id]
  add s t := by
    apply B.markovKernel_ext
    intro n
    rw [B.boundaryTransition_intertwines, (P n).add, Kernel.comp_assoc,
      ← B.boundaryTransition_intertwines P hP s n, ← Kernel.comp_assoc,
      ← B.boundaryTransition_intertwines P hP t n, Kernel.comp_assoc]

theorem boundaryMarkovSemigroup_intertwines (t : Time) (n : ℕ) :
    B.link n ∘ₖ (B.boundaryMarkovSemigroup P hP).kernel t =
      (P n).kernel t ∘ₖ B.link n :=
  B.boundaryTransition_intertwines P hP t n

theorem boundaryMarkovSemigroup_unique (Q : MarkovSemigroup S)
    (hQ : ∀ n t, B.link n ∘ₖ Q.kernel t = (P n).kernel t ∘ₖ B.link n)
    (t : Time) : Q.kernel t = (B.boundaryMarkovSemigroup P hP).kernel t := by
  letI := Q.markov t
  letI := (B.boundaryMarkovSemigroup P hP).markov t
  apply B.markovKernel_ext
  intro n
  rw [hQ, B.boundaryMarkovSemigroup_intertwines]

end ProbabilityBoundary

end ISDE
