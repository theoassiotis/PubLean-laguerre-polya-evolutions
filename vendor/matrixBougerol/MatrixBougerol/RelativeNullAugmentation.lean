module

public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! Augmentation by ambient-measurable null sets, without completing the ambient
probability space. This internal filtration choice preserves independence and
makes ambient-measurable modifications exactly adapted. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory MeasurableSpace TopologicalSpace
open scoped symmDiff

namespace MatrixBougerol.RelativeNullAugmentation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)

/-- The completion relative to the fixed ambient measurable space. -/
@[instance_reducible] def relativeCompletion (m : MeasurableSpace Ω) : MeasurableSpace Ω :=
  mΩ ⊓ eventuallyMeasurableSpace m (ae P)

theorem relativeCompletion_le (m : MeasurableSpace Ω) : relativeCompletion P m ≤ mΩ :=
  inf_le_left

theorem le_relativeCompletion (m : MeasurableSpace Ω) (hm : m ≤ mΩ) :
    m ≤ relativeCompletion P m :=
  le_inf hm le_eventuallyMeasurableSpace

theorem measurableSet_relativeCompletion_iff (m : MeasurableSpace Ω) (s : Set Ω) :
    MeasurableSet[relativeCompletion P m] s ↔
      MeasurableSet[mΩ] s ∧ ∃ t : Set Ω, MeasurableSet[m] t ∧ s =ᵐ[P] t :=
  Iff.rfl

theorem measurableSet_null (m : MeasurableSpace Ω) {s : Set Ω}
    (hs : MeasurableSet[mΩ] s) (hP : P s = 0) : MeasurableSet[relativeCompletion P m] s :=
  ⟨hs, ∅, MeasurableSet.empty, ae_eq_empty.mpr hP⟩

/-- This is exactly adjoining every ambient-measurable null set, rather than
adjoining arbitrary subsets of null sets outside the ambient sigma algebra. -/
theorem relativeCompletion_eq_sup_generateFrom (m : MeasurableSpace Ω) (hm : m ≤ mΩ) :
    relativeCompletion P m =
      m ⊔ MeasurableSpace.generateFrom {s : Set Ω | MeasurableSet[mΩ] s ∧ P s = 0} := by
  apply le_antisymm
  · intro s hs
    rcases hs with ⟨hs, t, ht, hst⟩
    have hd : MeasurableSet[m ⊔ MeasurableSpace.generateFrom {s : Set Ω | MeasurableSet[mΩ] s ∧ P s = 0}]
        (s ∆ t) :=
      (show MeasurableSpace.generateFrom {s : Set Ω | MeasurableSet[mΩ] s ∧ P s = 0} ≤
        m ⊔ MeasurableSpace.generateFrom {s : Set Ω | MeasurableSet[mΩ] s ∧ P s = 0} from le_sup_right)
        _ (measurableSet_generateFrom
          ⟨hs.symmDiff (hm _ ht), measure_symmDiff_eq_zero_iff.mpr hst⟩)
    have ht' : MeasurableSet[m ⊔ MeasurableSpace.generateFrom {s : Set Ω | MeasurableSet[mΩ] s ∧ P s = 0}] t :=
      (show m ≤ m ⊔ MeasurableSpace.generateFrom {s : Set Ω | MeasurableSet[mΩ] s ∧ P s = 0}
        from le_sup_left) _ ht
    have heq : t ∆ (s ∆ t) = s := by
      ext x
      simp only [mem_symmDiff]
      tauto
    exact heq ▸ ht'.symmDiff hd
  · apply sup_le (le_relativeCompletion P m hm)
    exact generateFrom_le fun s hs => measurableSet_null P m hs.1 hs.2

theorem relativeCompletion_mono {m n : MeasurableSpace Ω} (hmn : m ≤ n) :
    relativeCompletion P m ≤ relativeCompletion P n := by
  intro s hs
  rcases hs with ⟨hs, t, ht, hst⟩
  exact ⟨hs, t, hmn _ ht, hst⟩

/-- Independence survives adjoining ambient-measurable null sets to the right
sigma algebra. This generic statement includes scalar, pair and vector noise. -/
theorem indep_relativeCompletion_right {m n : MeasurableSpace Ω}
    (h : Indep m n P) : Indep m (relativeCompletion P n) P := by
  rw [Indep_iff] at h ⊢
  intro s t hs ht
  rcases ht with ⟨_, u, hu, htu⟩
  have heq : s ∩ t =ᵐ[P] s ∩ u := by
    filter_upwards [htu] with ω hω
    simp only [mem_inter_iff]
    rw [hω]
  rw [measure_congr heq, h s u hs hu, measure_congr htu]

theorem indep_relativeCompletion_left {m n : MeasurableSpace Ω}
    (h : Indep m n P) : Indep (relativeCompletion P m) n P :=
  (indep_relativeCompletion_right P h.symm).symm

theorem indep_relativeCompletion {m n : MeasurableSpace Ω}
    (h : Indep m n P) : Indep (relativeCompletion P m) (relativeCompletion P n) P :=
  indep_relativeCompletion_left P (indep_relativeCompletion_right P h)

/-- A genuinely ambient-measurable modification becomes exactly measurable in
the relative completion. No completeness assumption on P is used. -/
theorem measurable_of_ae_eq {E : Type*} [MeasurableSpace E]
    (m : MeasurableSpace Ω) {X Y : Ω → E} (hX : Measurable[mΩ] X)
    (hY : Measurable[m] Y) (hXY : X =ᵐ[P] Y) :
    Measurable[relativeCompletion P m] X := by
  intro s hs
  exact ⟨hX hs, Y ⁻¹' s, hY hs, hXY.preimage s⟩

theorem stronglyMeasurable_of_ae_eq {E : Type*} [TopologicalSpace E]
    [PseudoMetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (m : MeasurableSpace Ω) {X Y : Ω → E} (hX : Measurable[mΩ] X)
    (hY : StronglyMeasurable[m] Y) (hXY : X =ᵐ[P] Y) :
    StronglyMeasurable[relativeCompletion P m] X :=
  (measurable_of_ae_eq P m hX hY.measurable hXY).stronglyMeasurable

/-- An actual filtration on the original ambient measurable space. -/
def relativeFiltration {ι : Type*} [Preorder ι] (ℱ : Filtration ι mΩ) : Filtration ι mΩ where
  seq t := relativeCompletion P (ℱ t)
  mono' _ _ h := relativeCompletion_mono P (ℱ.mono h)
  le' t := relativeCompletion_le P (ℱ t)

theorem le_relativeFiltration {ι : Type*} [Preorder ι] (ℱ : Filtration ι mΩ) :
    ℱ ≤ relativeFiltration P ℱ :=
  fun t => le_relativeCompletion P (ℱ t) (ℱ.le t)

theorem stronglyAdapted_mono {ι E : Type*} [Preorder ι] [TopologicalSpace E]
    (ℱ : Filtration ι mΩ) (X : ι → Ω → E) (hX : StronglyAdapted ℱ X) :
    StronglyAdapted (relativeFiltration P ℱ) X :=
  fun t => (hX t).mono (le_relativeFiltration P ℱ t)

theorem stronglyAdapted_of_measurable_modifications
    {ι E : Type*} [Preorder ι] [TopologicalSpace E] [PseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (ℱ : Filtration ι mΩ) (X : ι → Ω → E) (hX : ∀ t, Measurable[mΩ] (X t))
    (hV : ∀ t, ∃ V : Ω → E, StronglyMeasurable[ℱ t] V ∧ X t =ᵐ[P] V) :
    StronglyAdapted (relativeFiltration P ℱ) X := by
  intro t
  obtain ⟨V, hVa, hXV⟩ := hV t
  exact stronglyMeasurable_of_ae_eq (mΩ := mΩ) P (ℱ t) (hX t) hVa hXV

theorem indep_relativeFiltration {ι : Type*} [Preorder ι]
    (ℱ : Filtration ι mΩ) (m : MeasurableSpace Ω) (t : ι) (h : Indep m (ℱ t) P) :
    Indep m (relativeFiltration P ℱ t) P :=
  indep_relativeCompletion_right P h

end MatrixBougerol.RelativeNullAugmentation
