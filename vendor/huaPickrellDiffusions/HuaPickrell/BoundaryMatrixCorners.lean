module

public import HuaPickrell.BoundaryMatrixHaar
public import OrbitalBeta.Foundations.CoherentCorrespondence
public import OrbitalBeta.Foundations.JointDiagonalVector

/-! # Finite Hermitian corner arrays and their matrix diagonals

The conditional corner-array induction follows `OV.MatrixFiniteArrays` in the bundled `OV` modules. It lands in
Orbital Beta's actual finite backward prefix. The difference of traces of
successive corners is the literal Hermitian matrix diagonal.

-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace HuaPickrell.BoundaryMatrix

open OrbitalBeta.Draft
open OrbitalBeta.Foundations

/-- The ordered eigenvalue rows of all nonempty leading corners. -/
def spectralCorners : (n : ℕ) → Hermitian n → OrbitalPrefix n
  | 0, _ => ()
  | n + 1, A => (spectralCorners n (corner (Nat.le_succ n) A), spectrum A)

theorem measurable_spectralCorners (n : ℕ) : Measurable (spectralCorners n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.comp (measurable_corner _)).prodMk (measurable_spectrum _)

private theorem orbitalKernel_ae_spectrum (n : ℕ) (x : Row n) :
    ∀ᵐ A ∂orbitalKernel n x, spectrum A = x := by
  apply (ae_map_iff (measurable_spectrum n).aemeasurable (measurableSet_singleton x)).mp
  rw [orbitalKernel_spectrum]
  exact ae_eq_dirac id

/-- Every finite corner array of a Haar orbit has the actual beta-two backward
product, including its deterministic top row. -/
theorem orbitalKernel_map_spectralCorners (t : PositiveTheta) (ht : t.val = 1) (k : ℕ) :
    (orbitalKernel (k + 1)).map (spectralCorners (k + 1)) =
      finiteOrbital (OrbitalBeta.dixonAnderson (.finite t)) k := by
  induction k with
  | zero =>
      ext x : 1
      rw [Kernel.map_apply _ (measurable_spectralCorners 1), finiteOrbital_zero]
      change (orbitalKernel 1 x).map ((fun b : Row 1 => ((), b)) ∘ spectrum) = _
      have h : Measurable (fun b : Row 1 => ((), b)) := measurable_const.prodMk measurable_id
      rw [← Measure.map_map h (measurable_spectrum 1), orbitalKernel_spectrum, Measure.map_dirac' h]
  | succ k ih =>
      ext x : 1
      rw [Kernel.map_apply _ (measurable_spectralCorners _), finiteOrbital_succ_apply]
      let append : OrbitalPrefix (k + 1) → OrbitalPrefix (k + 2) := fun p => (p, x)
      have ha : Measurable append := measurable_id.prodMk measurable_const
      have hm : (orbitalKernel (k + 2) x).map (spectralCorners (k + 2)) =
          ((orbitalKernel (k + 2) x).map (corner (Nat.le_succ (k + 1)))).map
            (append ∘ spectralCorners (k + 1)) := by
        rw [Measure.map_map (ha.comp (measurable_spectralCorners _)) (measurable_corner _)]
        apply Measure.map_congr
        filter_upwards [orbitalKernel_ae_spectrum (k + 2) x] with A hA
        change (spectralCorners (k + 1) (corner (Nat.le_succ (k + 1)) A), spectrum A) =
          (spectralCorners (k + 1) (corner (Nat.le_succ (k + 1)) A), x)
        rw [hA]
      rw [hm, ← Kernel.map_apply _ (measurable_corner _),
        orbitalKernel_map_corner (haarRowDirichlet (k + 1) (Fin.last (k + 1)) t ht)]
      rw [← Measure.map_map ha (measurable_spectralCorners _), Kernel.comp_apply,
        Measure.map_comp _ _ (measurable_spectralCorners _), ih, ← Kernel.comp_apply]

theorem spectral_mixture_corners (t : PositiveTheta) (ht : t.val = 1) (k : ℕ)
    (ν : Measure (Row (k + 1))) :
    (orbitalKernel (k + 1) ∘ₘ ν).map (spectralCorners (k + 1)) =
      finiteOrbital (OrbitalBeta.dixonAnderson (.finite t)) k ∘ₘ ν := by
  rw [Measure.map_comp _ _ (measurable_spectralCorners _), orbitalKernel_map_spectralCorners t ht k]

 
def realDiagonal {n : ℕ} (A : Hermitian n) : Fin n → ℝ :=
  fun i => (A.val i i).re

theorem continuous_realDiagonal (n : ℕ) : Continuous (@realDiagonal n) := by
  have h : Continuous (Subtype.val : Hermitian n → Matrix (Fin n) (Fin n) ℂ) := continuous_subtype_val
  exact continuous_pi fun i => Complex.continuous_re.comp (h.matrix_elem i i)

theorem measurable_realDiagonal (n : ℕ) : Measurable (@realDiagonal n) :=
  (continuous_realDiagonal n).measurable

theorem real_trace_eq_rowSum {n : ℕ} (A : Hermitian n) :
    A.val.trace.re = rowSum (spectrum A) := by
  have h := congrArg Complex.re A.property.trace_eq_sum_eigenvalues
  simp only [Complex.re_sum] at h
  rw [h]
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
  calc
    _ = ∑ i : Fin (Fintype.card (Fin n)), A.property.eigenvalues₀ i :=
      Equiv.sum_comp e _
    _ = _ := (Equiv.sum_comp (finCongr (Fintype.card_fin n).symm)
      (fun i => A.property.eigenvalues₀ i)).symm

/-- The trace-difference vector of the corner prefix is the original
coordinate-wise diagonal of the Hermitian matrix. -/
theorem prefixDiagonalVector_spectralCorners (k : ℕ) (A : Hermitian (k + 1)) :
    prefixDiagonalVector k (spectralCorners (k + 1) A) = realDiagonal A := by
  induction k with
  | zero =>
      funext i
      rw [Fin.eq_zero i]
      change (spectrum A).val 0 = (A.val 0 0).re
      simpa [Matrix.trace, rowSum, Fin.sum_univ_one] using (real_trace_eq_rowSum A).symm
  | succ k ih =>
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · unfold prefixDiagonalVector
        rw [prefixDiagonal_last]
        change rowSum (spectrum A) - rowSum (spectrum (corner (Nat.le_succ (k + 1)) A)) = _
        rw [← real_trace_eq_rowSum, ← real_trace_eq_rowSum]
        simp only [Matrix.trace, Complex.re_sum, Matrix.diag_apply, realDiagonal]
        rw [Fin.sum_univ_castSucc (fun j : Fin (k + 2) => (A.val j j).re)]
        change _ + _ - (∑ j : Fin (k + 1), (A.val j.castSucc j.castSucc).re) = _
        ring
      · unfold prefixDiagonalVector
        rw [prefixDiagonal_castSucc]
        exact congrFun (ih (corner (Nat.le_succ (k + 1)) A)) j

/-- At beta two the Hermitian orbit mixture of a coherent row marginal has
exactly the same joint diagonal law as the finite coherent prefix. -/
theorem coherent_spectralMixture_diagonal (t : PositiveTheta) (ht : t.val = 1)
    (M : Law) (hM : Coherent (OrbitalBeta.dixonAnderson (.finite t)) M) (k : ℕ) :
    (orbitalKernel (k + 1) ∘ₘ
      (lawRowMarginals M k : Measure (Row (k + 1)))).map realDiagonal =
        (prefixJointDiagonalLaw M k : Measure (Fin (k + 1) → ℝ)) := by
  have hd : realDiagonal = prefixDiagonalVector k ∘ spectralCorners (k + 1) :=
    funext fun A => (prefixDiagonalVector_spectralCorners k A).symm
  rw [hd, ← Measure.map_map (measurable_prefixDiagonalVector _) (measurable_spectralCorners _),
    spectral_mixture_corners t ht k, prefixJointDiagonalLaw, ProbabilityMeasure.toMeasure_map]
  congr 1
  show prefixMarginal _ _ _ = Measure.map (arrayPrefix k) (M : Measure Array)
  exact (coherent_prefix_marginal _ M hM k).symm

end HuaPickrell.BoundaryMatrix
