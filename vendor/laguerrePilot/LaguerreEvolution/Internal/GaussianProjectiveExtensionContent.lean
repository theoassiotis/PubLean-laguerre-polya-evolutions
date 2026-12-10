module

public import LaguerreEvolution.Internal.GaussianProjectiveExtensionCompact
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace LaguerreGeneral.Internal.GaussianProjectiveExtension

/-- A finite additive content admitting inner approximations from a compact system
is continuous at the empty set. -/
theorem tendsto_zero_of_compact_approximation {α : Type*} {C S : Set (Set α)}
    (hC : IsSetRing C) (m : AddContent ℝ≥0∞ C) (hS : IsCompactSystem S) (hSC : S ⊆ C)
    (happrox : ∀ s ∈ C, ∀ ε : ℝ≥0∞, ε ≠ 0 →
      ∃ t ∈ S, t ⊆ s ∧ m (s \ t) < ε)
    {s : ℕ → Set α} (hs : ∀ n, s n ∈ C) (hmono : Antitone s)
    (hempty : (⋂ n, s n) = ∅) : Tendsto (fun n => m (s n)) atTop (𝓝 0) := by
  classical
  apply (ENNReal.tendsto_atTop_zero_iff_le_of_antitone
    (fun i j hij => addContent_mono hC.isSetSemiring (hs j) (hs i) (hmono hij))).2
  intro ε hε
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose t htS hts htδ using fun n => happrox (s n) (hs n) (δ n) (hδpos n).ne'
  have hte : (⋂ n, t n) = ∅ := by
    apply subset_empty_iff.mp
    rw [← hempty]
    exact iInter_mono hts
  obtain ⟨N, hN⟩ := hS t htS hte
  let E : ℕ → Set α := fun n => s n \ t n
  have hE (n : ℕ) : E n ∈ C := hC.sdiff_mem (hs n) (hSC (htS n))
  have hcover : s N ⊆ ⋃ i ≤ N, E i := by
    intro x hxs
    by_contra hx
    have hxall : x ∈ dissipate t N := by
      simp only [dissipate, mem_iInter]
      intro i hi
      by_contra hxt
      exact hx (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hmono hi hxs, hxt⟩⟩)
    rw [hN] at hxall
    exact hxall
  refine ⟨N, ?_⟩
  calc
    m (s N) ≤ m (⋃ i ≤ N, E i) := addContent_mono hC.isSetSemiring (hs N)
      (by simpa using hC.biUnion_mem (Finset.range (N + 1)) fun i _ => hE i) hcover
    _ ≤ ∑ i ∈ Finset.range (N + 1), m (E i) := by
      rw [show (⋃ i ≤ N, E i) = ⋃ i ∈ Finset.range (N + 1), E i by simp]
      exact addContent_biUnion_le hC (fun i _ => hE i)
    _ ≤ ∑ i ∈ Finset.range (N + 1), δ i := Finset.sum_le_sum fun i _ => (htδ i).le
    _ ≤ ∑' i, δ i := ENNReal.sum_le_tsum _
    _ ≤ ε := hδsum.le

/-- Inner regularity of the finite-dimensional measures supplies compact-cylinder
approximations with arbitrarily small content error. -/
theorem compact_approximation_real {ι : Type*}
    {P : (I : Finset ι) → Measure (I → ℝ)} [∀ I, IsFiniteMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P) (s : Set (ι → ℝ))
    (hs : s ∈ measurableCylinders (fun _ : ι => ℝ))
    (ε : ℝ≥0∞) (hε : ε ≠ 0) :
    ∃ t ∈ closedCompactCylinders (fun _ : ι => ℝ), t ⊆ s ∧
      projectiveFamilyContent hP (s \ t) < ε := by
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  obtain ⟨K, hKS, hK, herr⟩ := hS.exists_isCompact_sdiff_lt (μ := P I) (measure_ne_top _ _) hε
  refine ⟨cylinder I K, cylinder_mem_closedCompactCylinders (X := fun _ : ι => ℝ)
    I K hK.isClosed hK,
    preimage_mono hKS, ?_⟩
  rw [sdiff_cylinder_same, projectiveFamilyContent_cylinder hP
    (hS.diff hK.isClosed.measurableSet)]
  exact herr

/-- The cylindrical content of a finite real projective family is countably subadditive. -/
theorem isSigmaSubadditive_real {ι : Type*}
    {P : (I : Finset ι) → Measure (I → ℝ)} [∀ I, IsFiniteMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P) :
    (projectiveFamilyContent hP).IsSigmaSubadditive := by
  apply isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
  intro f hf hUf hdis
  apply addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders
    (projectiveFamilyContent hP) (fun _ _ => projectiveFamilyContent_ne_top hP) _ hf hUf hdis
  intro s hs hmono hempty
  exact tendsto_zero_of_compact_approximation isSetRing_measurableCylinders
    (projectiveFamilyContent hP) (isCompactSystem_closedCompactCylinders_real ι)
    (fun _ => mem_measurableCylinders_of_mem_closedCompactCylinders)
    (compact_approximation_real hP) hs hmono hempty

/-- Kolmogorov extension for finite projective families with real coordinates. -/
noncomputable def realProjectiveLimit {ι : Type*}
    {P : (I : Finset ι) → Measure (I → ℝ)} [∀ I, IsFiniteMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P) : Measure (ι → ℝ) :=
  (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.symm.le (isSigmaSubadditive_real hP)

/-- The constructed measure has all of the prescribed finite-dimensional marginals. -/
theorem isProjectiveLimit_realProjectiveLimit {ι : Type*}
    {P : (I : Finset ι) → Measure (I → ℝ)} [∀ I, IsFiniteMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P) :
    IsProjectiveLimit (realProjectiveLimit hP) P := by
  intro I
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (Finset.measurable_restrict I) hs]
  change realProjectiveLimit hP (cylinder I s) = P I s
  calc
    _ = projectiveFamilyContent hP (cylinder I s) :=
      AddContent.measure_eq (projectiveFamilyContent hP) isSetSemiring_measurableCylinders
        generateFrom_measurableCylinders.symm (isSigmaSubadditive_real hP)
        ((mem_measurableCylinders _).mpr ⟨I, s, hs, rfl⟩)
    _ = P I s := projectiveFamilyContent_cylinder hP hs

end LaguerreGeneral.Internal.GaussianProjectiveExtension
