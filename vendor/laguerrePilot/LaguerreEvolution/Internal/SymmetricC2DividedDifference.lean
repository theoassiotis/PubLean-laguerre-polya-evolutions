module

public import LaguerreEvolution.Internal.HadamardCoordinateDivision
public import LaguerreEvolution.Internal.VectorItoDerivatives
import Mathlib.Tactic

/-! The interaction numerator of an actual globally C² symmetric function admits an
explicit continuous divided difference on all real coordinate vectors. -/

@[expose] public section

open Set MeasureTheory

namespace LaguerreGeneral.Internal

noncomputable def symmetricC2InteractionNumerator {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  x i * (1 - x i) * vectorPartial f i x -
    x j * (1 - x j) * vectorPartial f j x

noncomputable def symmetricC2DividedDifference {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  coordinateHadamardQuotient (symmetricC2InteractionNumerator f i j) i j x

lemma vectorPartial_eq_of_permutation_symmetry {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (i j : Fin n) (hij : i ≠ j) (x : Fin n → ℝ) (hx : x i = x j) :
    vectorPartial f i x = vectorPartial f j x := by
  have hpath (t : ℝ) :
      (x + t • Pi.single i (1 : ℝ)) ∘ Equiv.swap i j = x + t • Pi.single j 1 := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [hij, Ne.symm hij, hx]
    · by_cases hkj : k = j
      · subst k
        simp [hx]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  have heq : (fun t : ℝ => f (x + t • Pi.single i 1)) =
      (fun t : ℝ => f (x + t • Pi.single j 1)) := by
    funext t
    rw [← hsym (Equiv.swap i j) (x + t • Pi.single i 1), hpath]
  have hder (k : Fin n) : HasDerivAt (fun t : ℝ => f (x + t • Pi.single k 1))
      (vectorPartial f k x) 0 := by
    have hd := (hf.differentiable (by norm_num) x).hasFDerivAt
    have hd' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single k (1 : ℝ)) := by
      simpa using hd
    convert hd'.comp_hasDerivAt 0
      (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add x) using 1 <;>
      simp [vectorPartial, Function.comp_def]
  have hi := hder i
  rw [heq] at hi
  exact hi.unique (hder j)

lemma symmetricC2InteractionNumerator_contDiff {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin n) :
    ContDiff ℝ 1 (symmetricC2InteractionNumerator f i j) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hp (k : Fin n) : ContDiff ℝ 1 (vectorPartial f k) := hd.clm_apply contDiff_const
  exact (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).mul (contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin n => ℝ) i))).mul (hp i)).sub
    (((contDiff_apply ℝ (fun _ : Fin n => ℝ) j).mul (contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin n => ℝ) j))).mul (hp j))

lemma symmetricC2InteractionNumerator_eq_zero {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (i j : Fin n) (hij : i ≠ j) (x : Fin n → ℝ) (hx : x i = x j) :
    symmetricC2InteractionNumerator f i j x = 0 := by
  have hp := vectorPartial_eq_of_permutation_symmetry f (hf.of_le (by norm_num))
    hsym i j hij x hx
  simp [symmetricC2InteractionNumerator, hx, hp]

lemma symmetricC2DividedDifference_continuous {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin n) :
    Continuous (symmetricC2DividedDifference f i j) :=
  coordinateHadamardQuotient_continuous _
    (symmetricC2InteractionNumerator_contDiff f hf i j) i j

lemma symmetricC2DividedDifference_mul {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (i j : Fin n) (hij : i ≠ j) (x : Fin n → ℝ) :
    symmetricC2InteractionNumerator f i j x =
      (x i - x j) * symmetricC2DividedDifference f i j x :=
  coordinateHadamardQuotient_mul _ (symmetricC2InteractionNumerator_contDiff f hf i j)
    i j hij (symmetricC2InteractionNumerator_eq_zero f hf hsym i j hij) x

lemma symmetricC2DividedDifference_eq_div {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (i j : Fin n) (hij : i ≠ j) (x : Fin n → ℝ) (hx : x i ≠ x j) :
    symmetricC2DividedDifference f i j x =
      (x i * (1 - x i) * vectorPartial f i x -
        x j * (1 - x j) * vectorPartial f j x) / (x i - x j) :=
  coordinateHadamardQuotient_eq_div _ (symmetricC2InteractionNumerator_contDiff f hf i j)
    i j hij (symmetricC2InteractionNumerator_eq_zero f hf hsym i j hij) x hx


lemma symmetricC2DividedDifference_bounded_on_cube {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : Fin n → ℝ) 1,
      |symmetricC2DividedDifference f i j x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (symmetricC2DividedDifference_continuous f hf i j).abs.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hC (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)

end LaguerreGeneral.Internal
