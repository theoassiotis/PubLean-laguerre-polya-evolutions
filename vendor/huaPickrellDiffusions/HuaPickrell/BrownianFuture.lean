module

public import HuaPickrell.ShiftedBasis
public import Mathlib.Probability.Independence.Process.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.IdentDistribIndep
import Mathlib.Tactic

/-! Entire future fields are independent of the full supplied Brownian filtration. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal NNReal

namespace HuaPickrell
namespace BrownianFuture

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Sequential independence can be accumulated on the left without replacing
the supplied past by a natural filtration. -/
theorem indep_sup_left_of_indep {m₁ m₂ m₀ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₀ : m₀ ≤ mΩ)
    (h₁ : Indep m₁ m₀ μ) (h₂ : Indep m₂ (m₁ ⊔ m₀) μ) :
    Indep (m₁ ⊔ m₂) m₀ μ := by
  let π : Set (Set Ω) := {s | ∃ A B : Set Ω,
    MeasurableSet[m₁] A ∧ MeasurableSet[m₂] B ∧ s = A ∩ B}
  have hπ : IsPiSystem π := by
    rintro s ⟨A, B, hA, hB, rfl⟩ t ⟨C, E, hC, hE, rfl⟩ _
    exact ⟨A ∩ C, B ∩ E, hA.inter hC, hB.inter hE, by ext; simp; tauto⟩
  have hgen : m₁ ⊔ m₂ = MeasurableSpace.generateFrom π := by
    apply le_antisymm
    · apply sup_le
      · intro A hA
        apply measurableSet_generateFrom
        exact ⟨A, univ, hA, MeasurableSet.univ, by simp⟩
      · intro B hB
        apply measurableSet_generateFrom
        exact ⟨univ, B, MeasurableSet.univ, hB, by simp⟩
    · apply MeasurableSpace.generateFrom_le
      rintro s ⟨A, B, hA, hB, rfl⟩
      have hA' : MeasurableSet[m₁ ⊔ m₂] A := (MeasurableSpace.le_def.mp le_sup_left) A hA
      have hB' : MeasurableSet[m₁ ⊔ m₂] B := (MeasurableSpace.le_def.mp le_sup_right) B hB
      exact hA'.inter hB'
  have hsets : IndepSets π {s | MeasurableSet[m₀] s} μ := by
    rintro s A ⟨B, C, hB, hC, rfl⟩ hA
    have hBA := h₁ B A hB hA
    have hB' : MeasurableSet[m₁ ⊔ m₀] B := (MeasurableSpace.le_def.mp le_sup_left) B hB
    have hA' : MeasurableSet[m₁ ⊔ m₀] A := (MeasurableSpace.le_def.mp le_sup_right) A hA
    have hCBA := h₂ C (B ∩ A) hC (hB'.inter hA')
    have hCB := h₂ C B hC ((MeasurableSpace.le_def.mp le_sup_left) B hB)
    have he : (B ∩ C) ∩ A = C ∩ (B ∩ A) := by ext; simp; tauto
    filter_upwards [hBA, hCBA, hCB] with a hBA hCBA hCB
    rw [he, hCBA, hBA, Set.inter_comm B C, hCB]
    ring
  exact hsets.indep (sup_le hm₁ hm₂) hm₀ hπ (@isPiSystem_measurableSet Ω m₀)
    hgen (@MeasurableSpace.generateFrom_measurableSet Ω m₀).symm

variable {n : ℕ}

/-- One future vector; the time index is outside the coordinate index. -/
def vector (D : BrownianBasis n Ω μ) (r t : Time) (ω : Ω) : Fin n → ℝ :=
  fun i => D.B i (r + t) ω - D.B i r ω

omit [IsProbabilityMeasure μ] in
theorem vector_measurable_at (D : BrownianBasis n Ω μ) (r t : Time) :
    Measurable[D.filtration (r + t)] (vector D r t) :=
  @Measurable.of_eval Ω (Fin n) (fun _ => ℝ) (D.filtration (r + t))
    (fun _ => inferInstance) (vector D r t) (fun i => ((D.shift r).adapted i t).measurable)

omit [IsProbabilityMeasure μ] in
theorem vector_measurable (D : BrownianBasis n Ω μ) (r t : Time) :
    Measurable (vector D r t) :=
  (vector_measurable_at D r t).mono (D.filtration.le _) le_rfl

@[instance_reducible] noncomputable def sampleSpace (D : BrownianBasis n Ω μ) (r : Time) (S : Finset Time) :
    MeasurableSpace Ω := ⨆ t ∈ S, MeasurableSpace.comap (vector D r t) inferInstance

omit [IsProbabilityMeasure μ] in
theorem sampleSpace_le_at (D : BrownianBasis n Ω μ) (r u : Time) (S : Finset Time)
    (hS : ∀ t ∈ S, t ≤ u) : sampleSpace D r S ≤ D.filtration (r + u) := by
  apply iSup₂_le
  intro t ht
  exact (vector_measurable_at D r t).comap_le.trans (D.filtration.mono (add_le_add le_rfl (hS t ht)))

omit [IsProbabilityMeasure μ] in
theorem sampleSpace_le (D : BrownianBasis n Ω μ) (r : Time) (S : Finset Time) :
    sampleSpace D r S ≤ mΩ := by
  apply iSup₂_le
  intro t _
  exact (vector_measurable D r t).comap_le

omit [IsProbabilityMeasure μ] in
theorem sampleSpace_mono (D : BrownianBasis n Ω μ) (r : Time) :
    Monotone (sampleSpace D r) := by
  intro S T hST
  apply iSup₂_le
  intro t ht
  exact le_iSup_of_le t (le_iSup_of_le (hST ht) le_rfl)

omit [IsProbabilityMeasure μ] in
@[simp] theorem sampleSpace_empty (D : BrownianBasis n Ω μ) (r : Time) :
    sampleSpace D r ∅ = ⊥ := by simp [sampleSpace]

omit [IsProbabilityMeasure μ] in
@[simp] theorem sampleSpace_singleton (D : BrownianBasis n Ω μ) (r t : Time) :
    sampleSpace D r {t} = MeasurableSpace.comap (vector D r t) inferInstance := by simp [sampleSpace]

omit [IsProbabilityMeasure μ] in
@[simp] theorem sampleSpace_insert (D : BrownianBasis n Ω μ) (r t : Time) (S : Finset Time) :
    sampleSpace D r (insert t S) =
      MeasurableSpace.comap (vector D r t) inferInstance ⊔ sampleSpace D r S := by
  simp [sampleSpace, Finset.mem_insert, iSup_or, iSup_sup_eq]

def increment (D : BrownianBasis n Ω μ) (u v : Time) (ω : Ω) : Fin n → ℝ :=
  fun i => D.B i v ω - D.B i u ω

@[instance_reducible] def incrementSpace (D : BrownianBasis n Ω μ) (u v : Time) :
    MeasurableSpace Ω := MeasurableSpace.comap (increment D u v) inferInstance

/-- Chronological finite future observations are independent of the full supplied past. -/
theorem finite_future_indep (D : BrownianBasis n Ω μ) (r : Time) (S : Finset Time) :
    Indep (sampleSpace D r S) (D.filtration r) μ := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simpa using (indep_bot_left (m' := D.filtration r) (μ := μ))
  | insert t S hmax ih =>
    by_cases hS : S = ∅
    · subst S
      simp only [Finset.insert_empty, sampleSpace_singleton]
      exact D.incrementIndependent r (r + t) (le_add_of_nonneg_right (bot_le : (0 : Time) ≤ t))
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      let u := S.max' hne
      have hu : u ∈ S := S.max'_mem hne
      have hut : u ≤ t := (hmax u hu).le
      have hOld : sampleSpace D r S ≤ D.filtration (r + u) :=
        sampleSpace_le_at D r u S (fun a ha => S.le_max' a ha)
      have hPast : D.filtration r ≤ D.filtration (r + u) :=
        D.filtration.mono (le_add_of_nonneg_right (bot_le : (0 : Time) ≤ u))
      have hI : Indep (incrementSpace D (r + u) (r + t))
          (sampleSpace D r S ⊔ D.filtration r) μ :=
        indep_of_indep_of_le_right
          (D.incrementIndependent (r + u) (r + t) (add_le_add le_rfl hut)) (sup_le hOld hPast)
      have hIm : Measurable (increment D (r + u) (r + t)) := by
        apply Measurable.of_eval
        intro i
        exact (((D.adapted i (r + t)).mono (D.filtration.le _)).measurable).sub
          (((D.adapted i (r + u)).mono (D.filtration.le _)).measurable)
      have hJoin := indep_sup_left_of_indep (sampleSpace_le D r S) hIm.comap_le
        (D.filtration.le r) ih hI
      have hPrev : Measurable[sampleSpace D r S] (vector D r u) :=
        measurable_iff_comap_le.mpr (le_iSup_of_le u (le_iSup_of_le hu le_rfl))
      have hInc : Measurable[incrementSpace D (r + u) (r + t)] (increment D (r + u) (r + t)) :=
        measurable_iff_comap_le.mpr le_rfl
      have hNew : Measurable[sampleSpace D r S ⊔ incrementSpace D (r + u) (r + t)]
          (vector D r t) := by
        have hAdd := (hPrev.mono le_sup_left le_rfl).add (hInc.mono le_sup_right le_rfl)
        have he : vector D r t = fun ω => vector D r u ω + increment D (r + u) (r + t) ω := by
          funext ω i
          simp only [vector, increment, Pi.add_apply]
          ring
        rw [he]
        exact hAdd
      apply indep_of_indep_of_le_left hJoin
      rw [sampleSpace_insert]
      exact sup_le hNew.comap_le le_sup_left

/-- The whole product-measurable future increment field is independent of the
full supplied filtration at the restart time, not merely of the natural past. -/
theorem future_indep (D : BrownianBasis n Ω μ) (r : Time) :
    Indep (MeasurableSpace.comap (fun ω (t : Time) (i : Fin n) =>
      D.B i (r + t) ω - D.B i r ω) inferInstance) (D.filtration r) μ := by
  have hbig := indep_iSup_of_monotone (fun S : Finset Time => finite_future_indep D r S)
    (sampleSpace_le D r) (D.filtration.le r) (sampleSpace_mono D r)
  have hm : @Measurable Ω (Time → Fin n → ℝ)
      (⨆ S : Finset Time, sampleSpace D r S) inferInstance
      (fun ω t => vector D r t ω) := by
    apply @Measurable.of_eval Ω Time (fun _ => Fin n → ℝ)
      (⨆ S : Finset Time, sampleSpace D r S) (fun _ => inferInstance)
    intro t
    apply measurable_iff_comap_le.mpr
    apply le_iSup_of_le ({t} : Finset Time)
    rw [sampleSpace_singleton]
  exact indep_of_indep_of_le_left hbig hm.comap_le

/-- The coordinate-first path format used by the Brownian-basis contract. -/
theorem curried_future_indep (D : BrownianBasis n Ω μ) (r : Time) :
    Indep (MeasurableSpace.comap (fun ω (i : Fin n) (t : Time) =>
      D.B i (r + t) ω - D.B i r ω) inferInstance) (D.filtration r) μ := by
  have ht : Measurable (fun f : Time → Fin n → ℝ => fun i t => f t i) := by fun_prop
  have hm : Measurable[MeasurableSpace.comap (fun ω t => vector D r t ω) inferInstance]
      (fun ω t => vector D r t ω) := measurable_iff_comap_le.mpr le_rfl
  exact indep_of_indep_of_le_left (future_indep D r) (ht.comp hm).comap_le

/-- Any random initial state measurable at the restart time is independent of
all future Brownian coordinates and times together. -/
theorem future_indepFun_of_measurable (D : BrownianBasis n Ω μ) (r : Time)
    {E : Type*} [MeasurableSpace E] (Y : Ω → E) (hY : Measurable[D.filtration r] Y) :
    IndepFun (fun ω (t : Time) (i : Fin n) => D.B i (r + t) ω - D.B i r ω) Y μ :=
  indep_of_indep_of_le_right (future_indep D r) hY.comap_le

theorem curried_future_indepFun_of_measurable (D : BrownianBasis n Ω μ) (r : Time)
    {E : Type*} [MeasurableSpace E] (Y : Ω → E) (hY : Measurable[D.filtration r] Y) :
    IndepFun (fun ω (i : Fin n) (t : Time) => D.B i (r + t) ω - D.B i r ω) Y μ :=
  indep_of_indep_of_le_right (curried_future_indep D r) hY.comap_le

/-- A single entire centered future coordinate has the same product-measurable
path law as its original Brownian coordinate. -/
theorem scalar_future_identDistrib (D : BrownianBasis n Ω μ) (r : Time) (i : Fin n) :
    IdentDistrib (fun ω (t : Time) => D.B i (r + t) ω - D.B i r ω)
      (fun ω (t : Time) => D.B i t ω) μ μ := by
  have hX : Measurable (fun ω (t : Time) => D.B i (r + t) ω - D.B i r ω) :=
    Measurable.of_eval fun t =>
      (((D.shift r).adapted i t).mono ((D.shift r).filtration.le t)).measurable
  have hY : Measurable (fun ω (t : Time) => D.B i t ω) :=
    Measurable.of_eval fun t => ((D.adapted i t).mono (D.filtration.le t)).measurable
  refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
  apply (map_eq_iff_forall_finset_map_restrict_eq hX.aemeasurable hY.aemeasurable).mpr
  intro S
  exact ((D.shift r).brownian i).hasLaw S |>.map_eq.trans ((D.brownian i).hasLaw S).map_eq.symm

/-- Independence of coordinate paths upgrades the scalar Brownian law to the
joint path law, without any natural-filtration restriction. -/
theorem curried_future_identDistrib (D : BrownianBasis n Ω μ) (r : Time) :
    IdentDistrib (fun ω (i : Fin n) (t : Time) => D.B i (r + t) ω - D.B i r ω)
      (fun ω (i : Fin n) (t : Time) => D.B i t ω) μ μ :=
  IdentDistrib.pi (scalar_future_identDistrib D r) (D.shift r).independentPaths D.independentPaths

/-- Law invariance for the time-first whole future field. -/
theorem future_identDistrib (D : BrownianBasis n Ω μ) (r : Time) :
    IdentDistrib (fun ω (t : Time) (i : Fin n) => D.B i (r + t) ω - D.B i r ω)
      (fun ω (t : Time) (i : Fin n) => D.B i t ω) μ μ := by
  have ht : Measurable (fun f : Fin n → Time → ℝ => fun t i => f i t) := by fun_prop
  exact (curried_future_identDistrib D r).comp ht

/-- Explicit equality of whole-field laws, available directly for restart kernels. -/
theorem map_future_eq_map (D : BrownianBasis n Ω μ) (r : Time) :
    μ.map (fun ω (t : Time) (i : Fin n) => D.B i (r + t) ω - D.B i r ω) =
      μ.map (fun ω (t : Time) (i : Fin n) => D.B i t ω) :=
  (future_identDistrib D r).map_eq

/-- The exact product law used to restart from an arbitrary measurable random
state: its law is paired with the original joint Brownian-path law. -/
theorem joint_law_of_measurable (D : BrownianBasis n Ω μ) (r : Time)
    {E : Type*} [MeasurableSpace E] (Y : Ω → E) (hY : Measurable[D.filtration r] Y) :
    μ.map (fun ω => (Y ω, fun (t : Time) (i : Fin n) => D.B i (r + t) ω - D.B i r ω)) =
      (μ.map Y).prod (μ.map (fun ω (t : Time) (i : Fin n) => D.B i t ω)) := by
  have hYm : Measurable Y := hY.mono (D.filtration.le r) le_rfl
  have h := (future_indepFun_of_measurable D r Y hY).symm.map_prod_eq_prod_map_map
    hYm.aemeasurable (future_identDistrib D r).aemeasurable_fst
  rw [map_future_eq_map] at h
  exact h

end BrownianFuture
end HuaPickrell
