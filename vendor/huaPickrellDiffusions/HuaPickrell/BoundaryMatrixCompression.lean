module

public import HuaPickrell.BoundaryMatrixCore
public import OrbitalBeta.Boundary.DixonAnderson
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Compression of finite Hermitian Haar orbital laws

The adjugate and block-unitary computations follow `OV.HermitianCompression`,
`OV.UnitaryExtension` and `OV.MatrixCompressionLaws` in the bundled `OV` modules. The native
Orbital Beta Dixon–Anderson kernel is identified through its checked
characteristic-polynomial description, including repeated eigenvalues.

-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Finset Polynomial

namespace HuaPickrell.BoundaryMatrix

open OrbitalBeta.Draft
open OrbitalBeta.Foundations

/-- Restriction to the upper-left principal corner. -/
def corner {m n : ℕ} (h : m ≤ n) (A : Hermitian n) : Hermitian m :=
  ⟨A.val.submatrix (Fin.castLE h) (Fin.castLE h), A.property.submatrix (Fin.castLE h)⟩

theorem continuous_corner {m n : ℕ} (h : m ≤ n) : Continuous (corner h) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (Fin.castLE h j)).comp
    ((continuous_apply (Fin.castLE h i)).comp continuous_subtype_val)

theorem measurable_corner {m n : ℕ} (h : m ≤ n) : Measurable (corner h) :=
  (continuous_corner h).measurable

@[simp] theorem corner_self {n : ℕ} (A : Hermitian n) : corner (le_refl n) A = A := rfl

theorem corner_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (A : Hermitian n) :
    corner hkm (corner hmn A) = corner (hkm.trans hmn) A := rfl

private theorem adjugate_unitary {n : ℕ} (U : UnitaryMatrix n) :
    Matrix.adjugate (U : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.det (U : Matrix (Fin n) (Fin n) ℂ) • star (U : Matrix (Fin n) (Fin n) ℂ) := by
  have hU : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  calc
    _ = (Matrix.adjugate (U : Matrix (Fin n) (Fin n) ℂ) * U) *
        star (U : Matrix (Fin n) (Fin n) ℂ) := by rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    _ = _ := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

private theorem adjugate_conjugate {n : ℕ} (U : UnitaryMatrix n) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.adjugate ((U : Matrix (Fin n) (Fin n) ℂ) * A * star (U : Matrix (Fin n) (Fin n) ℂ)) =
      (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.adjugate A * star (U : Matrix (Fin n) (Fin n) ℂ) := by
  have hd := congrArg Matrix.det (Unitary.coe_mul_star_self U)
  simp only [Matrix.det_mul, Matrix.det_one, Unitary.coe_star] at hd
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
  have hs := adjugate_unitary (star U)
  simp only [Unitary.coe_star, star_star] at hs
  rw [hs, adjugate_unitary U]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hd, one_smul, Matrix.mul_assoc]

/-- The weights of a row of a unitary matrix are its squared entry moduli. -/
def rowWeights {n : ℕ} (i : Fin n) (U : UnitaryMatrix n) : Fin n → ℝ :=
  fun j => ‖(U : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2

theorem continuous_rowWeights {n : ℕ} (i : Fin n) :
    Continuous (fun U : UnitaryMatrix n => rowWeights i U) := by
  apply continuous_pi
  intro j
  have hu : Continuous (Subtype.val : UnitaryMatrix n → Matrix (Fin n) (Fin n) ℂ) :=
    continuous_subtype_val
  exact (hu.matrix_elem i j).norm.pow 2

private theorem scalar_sub_conjugate_diagonal {n : ℕ} (U : UnitaryMatrix n)
    (x : Fin n → ℝ) (t : ℂ) :
    Matrix.scalar (Fin n) t - (conjugate U (diagonal x)).val =
      (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun j => t - (x j : ℂ)) *
        star (U : Matrix (Fin n) (Fin n) ℂ) := by
  have hU : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  have hd : Matrix.diagonal (fun j => t - (x j : ℂ)) =
      t • (1 : Matrix (Fin n) (Fin n) ℂ) - (diagonal x).val := by
    ext i j
    by_cases h : i = j <;> simp [h, diagonal]
  rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hU]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.scalar]

private theorem det_principal_minor_eq_adjugate {n : ℕ} (A : Hermitian (n + 1)) (t : ℂ) :
    Matrix.det (Matrix.scalar (Fin n) t - (corner (Nat.le_succ n) A).val) =
      Matrix.adjugate (Matrix.scalar (Fin (n + 1)) t - A.val) (Fin.last n) (Fin.last n) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]
  have hcast : Fin.castLE (Nat.le_succ n) = (Fin.castSucc : Fin n → Fin (n + 1)) := rfl
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Fin.succAbove_last,
    corner, hcast, Matrix.scalar_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp
  · have hc : (i.castSucc : Fin (n + 1)) ≠ j.castSucc :=
      fun he => h (Fin.castSucc_injective n he)
    simp [h, hc]

private theorem conjugate_diagonal_entry {n : ℕ} (U : UnitaryMatrix n)
    (d : Fin n → ℂ) (i : Fin n) :
    ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
      star (U : Matrix (Fin n) (Fin n) ℂ)) i i =
        ∑ j, (rowWeights i U j : ℂ) * d j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def, rowWeights]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (U : Matrix (Fin n) (Fin n) ℂ) i j * d j *
      starRingEnd ℂ ((U : Matrix (Fin n) (Fin n) ℂ) i j) =
      ((U : Matrix (Fin n) (Fin n) ℂ) i j *
        starRingEnd ℂ ((U : Matrix (Fin n) (Fin n) ℂ) i j)) * d j by ring,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem compression_charpoly_eval {n : ℕ} (x : Row (n + 1))
    (U : UnitaryMatrix (n + 1)) (t : ℝ) :
    (corner (Nat.le_succ n) (conjugate U (diagonal x.val))).val.charpoly.eval (t : ℂ) =
      (((deletionPolynomial x (rowWeights (Fin.last n) U)).eval t : ℝ) : ℂ) := by
  classical
  rw [Matrix.eval_charpoly, det_principal_minor_eq_adjugate, scalar_sub_conjugate_diagonal,
    adjugate_conjugate, Matrix.adjugate_diagonal, conjugate_diagonal_entry]
  simp only [deletionPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_sub]

/-- The compressed spectrum has the weighted-deletion coefficients for every
unitary and every top row, including top rows with coincidences. -/
theorem compression_rowCoefficients {n : ℕ} (x : Row (n + 1))
    (U : UnitaryMatrix (n + 1)) :
    rowCoefficients (spectrum (corner (Nat.le_succ n) (conjugate U (diagonal x.val)))) =
      deletionCoefficients x (rowWeights (Fin.last n) U) := by
  have hp : rowPolynomial (spectrum (corner (Nat.le_succ n) (conjugate U (diagonal x.val)))) =
      deletionPolynomial x (rowWeights (Fin.last n) U) := by
    apply Polynomial.funext
    intro t
    apply Complex.ofReal_injective
    have hc := compression_charpoly_eval x U t
    rw [← charpoly_spectrum] at hc
    simpa only [← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply] using hc
  funext d
  change (rowPolynomial _).coeff d = (deletionPolynomial _ _).coeff d
  rw [hp]

def blockUnitary {n : ℕ} (U : UnitaryMatrix n) :
    unitary (Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ) :=
  ⟨Matrix.fromBlocks (U : Matrix (Fin n) (Fin n) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (Matrix.fromBlocks (U : Matrix (Fin n) (Fin n) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
      Matrix.fromBlocks (U : Matrix (Fin n) (Fin n) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hU : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_one,
      Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.one_mul, Matrix.fromBlocks_one] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => Matrix.fromBlocks M 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) hU⟩

/-- The block-diagonal embedding of the smaller unitary group. -/
def extendUnitary {n : ℕ} (U : UnitaryMatrix n) : UnitaryMatrix (n + 1) := by
  let e := Matrix.reindexRingEquiv ℂ (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))
  refine ⟨e (blockUnitary U).val, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change e (star (blockUnitary U).val) * e (blockUnitary U).val = 1
  rw [← map_mul, Unitary.coe_star_mul_self, map_one]

@[simp] theorem extendUnitary_castSucc {n : ℕ} (U : UnitaryMatrix n) (i j : Fin n) :
    (extendUnitary U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc j.castSucc =
      (U : Matrix (Fin n) (Fin n) ℂ) i j := by
  simp [extendUnitary, blockUnitary, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castSucc]

@[simp] theorem extendUnitary_castSucc_last {n : ℕ} (U : UnitaryMatrix n) (i : Fin n) :
    (extendUnitary U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc (Fin.last n) = 0 := by
  simp [extendUnitary, blockUnitary, Matrix.reindex_apply,
    finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last]

@[simp] theorem extendUnitary_last_castSucc {n : ℕ} (U : UnitaryMatrix n) (i : Fin n) :
    (extendUnitary U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Fin.last n) i.castSucc = 0 := by
  simp [extendUnitary, blockUnitary, Matrix.reindex_apply,
    finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last]

theorem corner_conjugate_extend {n : ℕ} (U : UnitaryMatrix n) (A : Hermitian (n + 1)) :
    corner (Nat.le_succ n) (conjugate (extendUnitary U) A) =
      conjugate U (corner (Nat.le_succ n) A) := by
  apply Subtype.ext
  ext i j
  change ((extendUnitary U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * A.val *
      star (extendUnitary U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) i.castSucc j.castSucc =
    ((U : Matrix (Fin n) (Fin n) ℂ) * (corner (Nat.le_succ n) A).val *
      star (U : Matrix (Fin n) (Fin n) ℂ)) i j
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_castSucc,
    extendUnitary_castSucc, extendUnitary_castSucc_last, zero_mul, mul_zero,
    star_zero, add_zero]
  rfl

theorem invariant_corner {n : ℕ} (μ : Measure (Hermitian (n + 1)))
    (hμ : UnitarilyInvariant μ) :
    UnitarilyInvariant (μ.map (corner (Nat.le_succ n))) := by
  intro U
  rw [Measure.map_map (measurable_conjugate U) (measurable_corner _)]
  have hf : conjugate U ∘ corner (Nat.le_succ n) =
      corner (Nat.le_succ n) ∘ conjugate (extendUnitary U) := by
    funext A
    exact (corner_conjugate_extend U A).symm
  rw [hf, ← Measure.map_map (measurable_corner _) (measurable_conjugate _), hμ]

/-- The beta-two branching identity follows from the last-row law of Haar
unitaries. The weight hypothesis is a pushforward to the native raw Dirichlet
law, independently of the spectral row. -/
theorem orbitalKernel_corner_spectrum {k : ℕ} {t : PositiveTheta}
    (hw : (unitaryHaar (k + 2)).map (rowWeights (Fin.last (k + 1))) =
      dirichletWeights (k + 2) t) (x : Row (k + 2)) :
    ((orbitalKernel (k + 2) x).map (corner (Nat.le_succ (k + 1)))).map spectrum =
      OrbitalBeta.dixonAnderson (.finite t) k x := by
  apply map_rowCoefficients_injective (k + 1)
  rw [(OrbitalBeta.dixonAnderson_spec (.finite t)).2 k x |>.2, orbitalKernel_apply,
    Measure.map_map (measurable_corner _) (measurable_conjugate_right _),
    Measure.map_map (measurable_spectrum _) ((measurable_corner _).comp (measurable_conjugate_right _)),
    Measure.map_map (measurable_rowCoefficients _)
      ((measurable_spectrum _).comp ((measurable_corner _).comp (measurable_conjugate_right _)))]
  have hf : rowCoefficients ∘ (spectrum ∘ (corner (Nat.le_succ (k + 1)) ∘
      fun U => conjugate U (diagonal x.val))) =
      deletionCoefficients x ∘ rowWeights (Fin.last (k + 1)) :=
    funext (compression_rowCoefficients x)
  rw [hf]
  change Measure.map (deletionCoefficients x ∘ rowWeights (Fin.last (k + 1))) _ =
    Measure.map (deletionCoefficients x) (dirichletWeights _ t)
  rw [← Measure.map_map (measurable_deletionCoefficients x)
    (continuous_rowWeights _).measurable, hw]

theorem orbitalKernel_map_corner {k : ℕ} {t : PositiveTheta}
    (hw : (unitaryHaar (k + 2)).map (rowWeights (Fin.last (k + 1))) =
      dirichletWeights (k + 2) t) :
    (orbitalKernel (k + 2)).map (corner (Nat.le_succ (k + 1))) =
      orbitalKernel (k + 1) ∘ₖ OrbitalBeta.dixonAnderson (.finite t) k := by
  ext x : 1
  rw [Kernel.map_apply _ (measurable_corner _), Kernel.comp_apply]
  have : IsProbabilityMeasure ((orbitalKernel (k + 2) x).map (corner (Nat.le_succ (k + 1)))) :=
    inferInstance
  rw [← orbitalKernel_corner_spectrum hw x]
  exact (invariant_eq_spectral_mixture _ (invariant_corner _ (orbitalKernel_invariant _ x))).symm

end HuaPickrell.BoundaryMatrix
