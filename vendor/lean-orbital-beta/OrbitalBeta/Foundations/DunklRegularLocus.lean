module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Baire.Lemmas

/-! Openness and density of the actual coordinate-noncollision loci in complex
Pi space. Individual hyperplanes use the proper-linear-subspace interior lemma;
finite intersections require no completeness or analytic-kernel hypothesis. -/
@[expose] public section
noncomputable section
open Set
namespace OrbitalBeta.Foundations
variable {σ : Type*}

/-- Points where coordinate i differs from every other coordinate. -/
def dunklRegularFor (i : σ) : Set (σ → ℂ) :=
  {z | ∀ j, j ≠ i → z i ≠ z j}

/-- Points where all coordinates are pairwise distinct. -/
def dunklRegularLocus : Set (σ → ℂ) := {z | Function.Injective z}

/-- The actual coordinate-difference linear functional. -/
def dunklCoordinateDifference (i j : σ) : (σ → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj i : (σ → ℂ) →ₗ[ℂ] ℂ)-(LinearMap.proj j : (σ → ℂ) →ₗ[ℂ] ℂ)

@[simp] lemma dunklCoordinateDifference_apply (i j : σ) (z : σ → ℂ) :
    dunklCoordinateDifference i j z = z i-z j := rfl

lemma isOpen_coordinate_ne (i j : σ) : IsOpen {z : σ → ℂ | z i ≠ z j} :=
  by
    have hc : Continuous (fun z : σ → ℂ => z i-z j) :=
      (continuous_apply i).sub (continuous_apply j)
    have ho : IsOpen {z : σ → ℂ | z i-z j ≠ 0} :=
      (isOpen_ne (x := (0 : ℂ))).preimage hc
    simpa only [sub_ne_zero] using ho

/-- Distinct coordinate functionals have a dense non-equality set, even on
an infinite product space. -/
lemma dense_coordinate_ne {i j : σ} (hij : i ≠ j) : Dense {z : σ → ℂ | z i ≠ z j} := by
  classical
  let L := dunklCoordinateDifference i j
  have hproper : L.ker ≠ ⊤ := by
    intro ht
    have hx : Pi.single i (1 : ℂ) ∈ L.ker := by rw [ht]; trivial
    change (Pi.single i (1 : ℂ) : σ → ℂ) i-(Pi.single i (1 : ℂ) : σ → ℂ) j = 0 at hx
    simp [Ne.symm hij] at hx
  have hi : interior (L.ker : Set (σ → ℂ)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hproper (L.ker.eq_top_of_nonempty_interior' ⟨z,hz⟩)
  have hd := interior_eq_empty_iff_dense_compl.mp hi
  convert hd using 1
  ext z
  simp [L, LinearMap.mem_ker, sub_eq_zero]

lemma dunklRegularFor_eq_iInter (i : σ) :
    dunklRegularFor i = ⋂ j : σ, {z : σ → ℂ | j = i ∨ z i ≠ z j} := by
  ext z
  simp only [dunklRegularFor, Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · intro hz j
    by_cases hj : j = i
    · exact Or.inl hj
    · exact Or.inr (hz j hj)
  · intro hz j hj
    exact (hz j).resolve_left hj

lemma dunklRegularLocus_eq_iInter :
    dunklRegularLocus (σ := σ) = ⋂ i : σ, dunklRegularFor i := by
  ext z
  simp only [dunklRegularLocus, Set.mem_ofPred_eq, Set.mem_iInter, dunklRegularFor]
  constructor
  · intro hz i j hji hij
    exact hji (hz hij).symm
  · intro hz i j hij
    by_contra hne
    exact hz i j (Ne.symm hne) hij

variable [Fintype σ]

/-- The regular set for an individual coordinate is open. -/
theorem isOpen_dunklRegularFor (i : σ) : IsOpen (dunklRegularFor i) := by
  rw [dunklRegularFor_eq_iInter]
  apply isOpen_iInter_of_finite
  intro j
  by_cases hji : j = i
  · simp [hji]
  · simpa only [hji, false_or] using isOpen_coordinate_ne i j

private lemma dense_iInter_finite_open {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (s : ι → Set X) (ho : ∀ i, IsOpen (s i)) (hd : ∀ i, Dense (s i)) :
    Dense (⋂ i, s i) := by
  rw [← Set.sInter_range]
  exact (Set.finite_range s).dense_sInter (by simpa using ho) (by simpa using hd)

/-- The regular set for an individual coordinate is dense. -/
theorem dense_dunklRegularFor (i : σ) : Dense (dunklRegularFor i) := by
  rw [dunklRegularFor_eq_iInter]
  apply dense_iInter_finite_open
  · intro j
    by_cases hji : j = i
    · simp [hji]
    · simpa only [hji, false_or] using isOpen_coordinate_ne i j
  · intro j
    by_cases hji : j = i
    · simp [hji]
    · simpa only [hji, false_or] using dense_coordinate_ne (Ne.symm hji)

/-- The complete noncollision locus is open, including empty or singleton index types. -/
theorem isOpen_dunklRegularLocus : IsOpen (dunklRegularLocus (σ := σ)) := by
  rw [dunklRegularLocus_eq_iInter]
  exact isOpen_iInter_of_finite isOpen_dunklRegularFor

/-- The complete noncollision locus is dense, including empty or singleton index types. -/
theorem dense_dunklRegularLocus : Dense (dunklRegularLocus (σ := σ)) := by
  rw [dunklRegularLocus_eq_iInter]
  exact dense_iInter_finite_open _ isOpen_dunklRegularFor dense_dunklRegularFor

end OrbitalBeta.Foundations
