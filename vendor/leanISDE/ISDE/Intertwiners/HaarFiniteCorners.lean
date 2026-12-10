import ISDE.Intertwiners.HaarGaussianGamma
import ISDE.Intertwiners.AdjacentDensity
import OrbitalBetaRandomEntire.CoherenceAdapter
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The finite Haar principal corners of Definition 2.12 in
arXiv:2408.00717v2. The unitary-extension and invariant compression
calculations are from `OV.UnitaryExtension` and the finite fragment of
`OV.MatrixCompressionLaws` in the bundled `OV` library. 
-/


open Matrix MeasureTheory

namespace OV.MatrixModel

def blockUnitary {N : ℕ} (U : UnitaryMatrix N) :
    unitary (Matrix (Fin N ⊕ Fin 1) (Fin N ⊕ Fin 1) ℂ) :=
  ⟨Matrix.fromBlocks (U : Matrix (Fin N) (Fin N) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (Matrix.fromBlocks (U : Matrix (Fin N) (Fin N) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
      Matrix.fromBlocks (U : Matrix (Fin N) (Fin N) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hU : star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_one,
      Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.one_mul, Matrix.fromBlocks_one] using
      congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => Matrix.fromBlocks M 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) hU⟩

def extendUnitary {N : ℕ} (U : UnitaryMatrix N) : UnitaryMatrix (N + 1) := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin N ⊕ Fin 1 ≃ Fin (N + 1))
  let A := (blockUnitary U).val
  refine ⟨e A, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  have hs : e (star A) = star (e A) := rfl
  rw [← hs, ← map_mul, Matrix.mem_unitaryGroup_iff'.mp (blockUnitary U).property, map_one]

@[simp] theorem extendUnitary_castSucc {N : ℕ} (U : UnitaryMatrix N) (i j : Fin N) :
    (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i.castSucc j.castSucc =
      (U : Matrix (Fin N) (Fin N) ℂ) i j := by
  simp [extendUnitary, blockUnitary, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    finSumFinEquiv_symm_apply_castSucc]

@[simp] theorem extendUnitary_castSucc_last {N : ℕ} (U : UnitaryMatrix N) (i : Fin N) :
    (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i.castSucc (Fin.last N) = 0 := by
  simp [extendUnitary, blockUnitary, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last]

@[simp] theorem extendUnitary_last_castSucc {N : ℕ} (U : UnitaryMatrix N) (i : Fin N) :
    (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (Fin.last N) i.castSucc = 0 := by
  simp [extendUnitary, blockUnitary, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last]

@[simp] theorem extendUnitary_last_last {N : ℕ} (U : UnitaryMatrix N) :
    (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (Fin.last N) (Fin.last N) = 1 := by
  simp [extendUnitary, blockUnitary, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, finSumFinEquiv_symm_last]

theorem restrict_conjugate_extend {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian (N + 1)) :
    restrict (Nat.le_succ N) (conjugate (extendUnitary U) A) =
      conjugate U (restrict (Nat.le_succ N) A) := by
  apply Subtype.ext
  ext i j
  change ((extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * A.val *
      star (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) i.castSucc j.castSucc =
    ((U : Matrix (Fin N) (Fin N) ℂ) * (restrict (Nat.le_succ N) A).val *
      star (U : Matrix (Fin N) (Fin N) ℂ)) i j
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_castSucc,
    extendUnitary_castSucc, extendUnitary_castSucc_last, zero_mul, mul_zero,
    star_zero, add_zero]
  rfl

end OV.MatrixModel



open Matrix MeasureTheory ProbabilityTheory

namespace OV.MatrixModel

theorem invariant_restrict {N : ℕ} (μ : Measure (Hermitian (N + 1)))
    (hμ : UnitarilyInvariant μ) : UnitarilyInvariant (μ.map (restrict (Nat.le_succ N))) := by
  intro U
  have hU : Measurable (conjugate U) :=
    ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  have heU : Measurable (conjugate (extendUnitary U)) :=
    ((continuous_conjugate (N + 1)).comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.map_map hU (continuous_restrict _).measurable]
  have he : conjugate U ∘ restrict (Nat.le_succ N) =
      restrict (Nat.le_succ N) ∘ conjugate (extendUnitary U) := by
    funext A
    exact (restrict_conjugate_extend U A).symm
  rw [he, ← Measure.map_map (continuous_restrict _).measurable heU, hμ]

theorem matrixOrbitalKernel_compression (N : ℕ) (x : Tuple (N + 1)) :
    (matrixOrbitalKernel (N + 1) x).map (restrict (Nat.le_succ N)) =
      matrixOrbitalKernel N ∘ₘ (Orbital.dixonAndersonKernel N 1 (by norm_num) x) := by
  have hi := invariant_restrict (matrixOrbitalKernel (N + 1) x)
    (matrixOrbitalKernel_invariant (N + 1) x)
  have he := (invariant_eq_spectral_mixture
    ((matrixOrbitalKernel (N + 1) x).map (restrict (Nat.le_succ N))) hi).symm
  rw [Measure.map_map (measurable_eigenvalues N) (continuous_restrict _).measurable] at he
  change (matrixOrbitalKernel (N + 1) x).map (restrict (Nat.le_succ N)) =
    matrixOrbitalKernel N ∘ₘ ((matrixOrbitalKernel (N + 1) x).map
      (fun A => eigenvalues (restrict (Nat.le_succ N) A))) at he
  rw [matrixOrbitalKernel_compression_spectrum] at he
  exact he

theorem matrixOrbitalKernel_compression_kernel (N : ℕ) :
    (matrixOrbitalKernel (N + 1)).map (restrict (Nat.le_succ N)) =
      matrixOrbitalKernel N ∘ₖ Orbital.dixonAndersonKernel N 1 (by norm_num) := by
  ext x : 1
  rw [Kernel.map_apply _ (continuous_restrict _).measurable, Kernel.comp_apply]
  exact matrixOrbitalKernel_compression N x

theorem spectralMixture_compression (N : ℕ) (ν : Measure (Tuple (N + 1))) :
    (matrixOrbitalKernel (N + 1) ∘ₘ ν).map (restrict (Nat.le_succ N)) =
      matrixOrbitalKernel N ∘ₘ (Orbital.dixonAndersonKernel N 1 (by norm_num) ∘ₘ ν) := by
  rw [Measure.map_comp _ _ (continuous_restrict _).measurable,
    matrixOrbitalKernel_compression_kernel, Measure.comp_assoc]

end OV.MatrixModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation
open OV.MatrixModel OrbitalBetaRandomEntire

/-- The actual ordered corner law. The top row parametrizes the conjugation
of its diagonal matrix by normalized unitary Haar measure. -/
noncomputable def haarCornerRowLaw (k N : ℕ) (hk : k ≤ N) (x : Row N) : Measure (Row k) :=
  (matrixOrbitalKernel N (toTuple x)).map (fun A => ofTuple (eigenvalues (restrict hk A)))

theorem haarCornerRowLaw_eq_Haar (k N : ℕ) (hk : k ≤ N) (x : Row N) :
    haarCornerRowLaw k N hk x =
      (unitaryHaar N).map (fun U => ofTuple (eigenvalues (restrict hk (conjugate U (diagonal (toTuple x)))))) := by
  have hConj : Measurable (fun U : UnitaryMatrix N => conjugate U (diagonal (toTuple x))) :=
    ((continuous_conjugate N).comp (continuous_id.prodMk continuous_const)).measurable
  have hCorner : Measurable (fun A : Hermitian N => ofTuple (eigenvalues (restrict hk A))) :=
    (measurable_ofTuple k).comp ((measurable_eigenvalues k).comp (continuous_restrict hk).measurable)
  rw [haarCornerRowLaw, matrixOrbitalKernel_apply, Measure.map_map hCorner hConj]
  rfl

/-- The adjacent Haar law equals the checked theta-one link at every top
row, including repeated eigenvalues. -/
theorem haarCornerRowLaw_adjacent (n : ℕ) (x : Row (n + 2)) :
    haarCornerRowLaw (n+1) (n+2) (Nat.le_succ (n+1)) x =
      dixonAnderson (.finite thetaOne) n x := by
  have hc : Measurable (fun A : Hermitian (n+2) => eigenvalues (restrict (Nat.le_succ (n+1)) A)) :=
    (measurable_eigenvalues (n+1)).comp (continuous_restrict _).measurable
  change (matrixOrbitalKernel (n+2) (toTuple x)).map
    (ofTuple ∘ fun A => eigenvalues (restrict (Nat.le_succ (n+1)) A)) = _
  rw [← Measure.map_map (measurable_ofTuple (n+1)) hc, matrixOrbitalKernel_compression_spectrum]
  exact native_dixonAnderson_map_ofTuple thetaOne n (toTuple x)

private theorem haarCornerRowLaw_same_rank (N : ℕ) (x : Row N) :
    haarCornerRowLaw N N le_rfl x = Measure.dirac x := by
  have hc : Measurable (fun A : Hermitian N => eigenvalues (restrict le_rfl A)) :=
    (measurable_eigenvalues N).comp (continuous_restrict _).measurable
  have hs : (fun A : Hermitian N => eigenvalues (restrict le_rfl A)) = eigenvalues := rfl
  change (matrixOrbitalKernel N (toTuple x)).map (ofTuple ∘ fun A => eigenvalues (restrict le_rfl A)) = _
  rw [← Measure.map_map (measurable_ofTuple N) hc, hs, matrixOrbitalKernel_spectrum,
    Measure.map_dirac' (measurable_ofTuple N)]
  rfl

private theorem haarCornerRowLaw_succ_top (k N : ℕ) (hk : k ≤ N+1) (x : Row (N+2)) :
    haarCornerRowLaw k (N+2) (hk.trans (Nat.le_succ (N+1))) x =
      (dixonAnderson (.finite thetaOne) N x).bind (haarCornerRowLaw k (N+1) hk) := by
  let A : Hermitian (N+1) → Row k := fun H => ofTuple (eigenvalues (restrict hk H))
  let μ := OV.Orbital.dixonAndersonKernel (N+1) 1 (by norm_num) (toTuple x)
  have hA : Measurable A := (measurable_ofTuple k).comp
    ((measurable_eigenvalues k).comp (continuous_restrict hk).measurable)
  have hr : Measurable (restrict (Nat.le_succ (N+1)) : Hermitian (N+2) → Hermitian (N+1)) :=
    (continuous_restrict _).measurable
  have he : (fun H : Hermitian (N+2) =>
      ofTuple (eigenvalues (restrict (hk.trans (Nat.le_succ (N+1))) H))) =
        A ∘ restrict (Nat.le_succ (N+1)) := by
    funext H
    simp only [A, Function.comp_def, restrict_comp]
  have hm : Measurable (haarCornerRowLaw k (N+1) hk) := by
    have heq : haarCornerRowLaw k (N+1) hk = fun y =>
        ((matrixOrbitalKernel (N+1)).map A) (toTuple y) :=
      funext fun y => (Kernel.map_apply _ hA (toTuple y)).symm
    rw [heq]
    exact (Kernel.measurable ((matrixOrbitalKernel (N+1)).map A)).comp (measurable_toTuple (N+1))
  calc
    _ = (((matrixOrbitalKernel (N+2) (toTuple x)).map (restrict (Nat.le_succ (N+1)))).map A) := by
      rw [haarCornerRowLaw, he, Measure.map_map hA hr]
    _ = (matrixOrbitalKernel (N+1) ∘ₘ μ).map A := by
      rw [matrixOrbitalKernel_compression]
    _ = μ.bind (fun b => (matrixOrbitalKernel (N+1) b).map A) := by
      rw [Measure.map_comp _ _ hA]
      exact congrArg μ.bind (funext fun b => Kernel.map_apply _ hA b)
    _ = (μ.map ofTuple).bind (haarCornerRowLaw k (N+1) hk) := by
      rw [Measure.bind_map (measurable_ofTuple (N+1)).aemeasurable hm.aemeasurable]
      rfl
    _ = _ := by
      rw [show μ.map ofTuple = dixonAnderson (.finite thetaOne) N x from
        native_dixonAnderson_map_ofTuple thetaOne N (toTuple x)]

/-- Every finite-rank Haar corner is the actual iterated theta-one link in
Definition 2.12, on the complete descending row spaces. -/
theorem haarCornerRowLaw_eq_finiteDACorner (k N : ℕ) (hk : k ≤ N) (x : Row (N+1)) :
    haarCornerRowLaw (k+1) (N+1) (Nat.succ_le_succ hk) x = finiteDACorner k N hk x := by
  induction N with
  | zero =>
    have he : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    rw [haarCornerRowLaw_same_rank, finiteDACorner, finiteOrbitalRowKernel_refl, Kernel.id_apply]
  | succ N ih =>
    by_cases h : k = N+1
    · subst k
      rw [haarCornerRowLaw_same_rank, finiteDACorner, finiteOrbitalRowKernel_refl, Kernel.id_apply]
    have hk' : k ≤ N := by omega
    rw [haarCornerRowLaw_succ_top (k+1) N (Nat.succ_le_succ hk') x, finiteDACorner,
      finiteOrbitalRowKernel_succ_top _ _ _ hk', Kernel.comp_apply]
    have hFn : haarCornerRowLaw (k+1) (N+1) (Nat.succ_le_succ hk') =
        (finiteDACorner k N hk' : Row (N+1) → Measure (Row (k+1))) :=
      funext (ih hk')
    rw [hFn]
    rfl

/-- The paper's positive adjacent link has the exact Haar law when read in
the ambient ordered row space. -/
theorem map_positiveDALink_eq_haarCornerRowLaw (n : ℕ) (x : WFin (n+2)) :
    (positiveDALink n x).map orbitalRow =
      haarCornerRowLaw (n+1) (n+2) (Nat.le_succ (n+1)) (orbitalRow x) := by
  rw [map_positiveDALink, haarCornerRowLaw_adjacent]

/-- Lemma 2.13 at strictly decreasing top rows. The factorial and
Vandermonde use the descending convention on the original row coordinates. -/
theorem haarCornerRowLaw_adjacent_density (n : ℕ) (x : Row (n+2))
    (hx : StrictAnti x.val) :
    (haarCornerRowLaw (n+1) (n+2) (Nat.le_succ (n+1)) x).map
      (Subtype.val : Row (n+1) → Fin (n+1) → ℝ) =
    (volume.restrict (decreasingInterlacingRegion x)).withDensity
      (fun y => ENNReal.ofReal (((n+1).factorial : ℝ) * descendingVandermonde y /
        descendingVandermonde x.val)) := by
  rw [haarCornerRowLaw_adjacent]
  exact dixonAnderson_thetaOne_adjacent_density n x hx

end ISDE
