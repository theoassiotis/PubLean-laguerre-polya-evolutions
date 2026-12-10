module

public import OV.HermitianSpaces
public import OV.OrbitalRootMap
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! # Continuity of ordered Hermitian eigenvalues, including collisions -/

@[expose] public section

open Filter Finset MeasureTheory Set Matrix
open scoped Topology

namespace OV.MatrixModel

noncomputable def entryNormSum {N : ℕ} (A : Hermitian N) : ℝ := ∑ i, ∑ j, ‖A.val i j‖

theorem continuous_entryNormSum (N : ℕ) : Continuous (@entryNormSum N) := by
  change Continuous (fun A : Hermitian N => ∑ i : Fin N, ∑ j : Fin N, ‖A.val i j‖)
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  have hm : Continuous (Subtype.val : Hermitian N → Matrix (Fin N) (Fin N) ℂ) :=
    continuous_subtype_val
  exact (hm.matrix_elem i j).norm

theorem eigenvalue_norm_le_entryNormSum {N : ℕ} (A : Hermitian N) (i : Fin N) :
    |A.property.eigenvalues i| ≤ entryNormSum A := by
  have hm : (A.property.eigenvalues i : ℂ) ∈ spectrum ℂ A.val := by
    rw [A.property.spectrum_eq_image_range]
    exact ⟨_, ⟨i, rfl⟩, rfl⟩
  have hlin : (A.property.eigenvalues i : ℂ) ∈ spectrum ℂ (Matrix.toLin' A.val) := by
    change (A.property.eigenvalues i : ℂ) ∈
      spectrum ℂ ((Matrix.toLinAlgEquiv (Pi.basisFun ℂ (Fin N))) A.val)
    rwa [AlgEquiv.spectrum_eq]
  have heg := Module.End.HasEigenvalue.of_mem_spectrum hlin
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball heg
  simp only [Metric.mem_closedBall, dist_eq_norm] at hk
  have hrow : ‖(A.property.eigenvalues i : ℂ)‖ ≤ ∑ j, ‖A.val k j‖ := by
    calc
      _ ≤ ‖(A.property.eigenvalues i : ℂ) - A.val k k‖ + ‖A.val k k‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ (∑ j ∈ univ.erase k, ‖A.val k j‖) + ‖A.val k k‖ := by linarith [hk]
      _ = _ := Finset.sum_erase_add _ _ (mem_univ k)
  have htotal : (∑ j, ‖A.val k j‖) ≤ entryNormSum A :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (mem_univ k)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hrow.trans htotal

theorem exists_library_eigenvalue {N : ℕ} (A : Hermitian N) (i : Fin N) :
    ∃ j : Fin N, (eigenvalues A).x i = A.property.eigenvalues j := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  refine ⟨e (Fin.cast (Fintype.card_fin N).symm i), ?_⟩
  simp only [eigenvalues, Matrix.IsHermitian.eigenvalues]
  change A.property.eigenvalues₀ _ = A.property.eigenvalues₀ (e.symm (e _))
  rw [e.symm_apply_apply]

theorem ordered_eigenvalue_norm_le {N : ℕ} (A : Hermitian N) (i : Fin N) :
    |(eigenvalues A).x i| ≤ entryNormSum A := by
  obtain ⟨j, hj⟩ := exists_library_eigenvalue A i
  rw [hj]
  exact eigenvalue_norm_le_entryNormSum A j

theorem charpoly_eval_eigenvalues {N : ℕ} (A : Hermitian N) (t : ℝ) :
    A.val.charpoly.eval (t : ℂ) = (((Orbital.rootPolynomial (eigenvalues A)).eval t : ℝ) : ℂ) := by
  rw [charpoly_eq]
  simp only [Orbital.rootPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Complex.ofReal_prod, Complex.ofReal_sub]

theorem continuous_charpoly_eval (N : ℕ) (z : ℂ) :
    Continuous (fun A : Hermitian N => A.val.charpoly.eval z) := by
  simp only [Matrix.eval_charpoly]
  exact (continuous_const.sub continuous_subtype_val).matrix_det

/-- Ordered eigenvalues are continuous even when several eigenvalues coincide. -/
theorem continuous_eigenvalues (N : ℕ) : Continuous (@eigenvalues N) := by
  apply continuous_iff_seqContinuous.mpr
  intro An A hA
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  let B := entryNormSum A + 1
  have hb : ∀ᶠ n in atTop, eigenvalues (An (ns n)) ∈
      {x : Tuple N | ∀ i, x.x i ∈ Icc (-B) B} := by
    have ht := ((continuous_entryNormSum N).tendsto A).comp (hA.comp hns)
    filter_upwards [ht.eventually_le_const (lt_add_one _)] with n hn i
    exact abs_le.mp ((ordered_eigenvalue_norm_le (An (ns n)) i).trans hn)
  obtain ⟨x, _, ms, hms, hlim⟩ := (Orbital.isCompact_tupleBox N (-B) B).tendsto_subseq' hb.frequently
  have he : Orbital.rootPolynomial x = Orbital.rootPolynomial (eigenvalues A) := by
    apply Polynomial.funext
    intro t
    apply Complex.ofReal_injective
    have hl := ((Orbital.continuous_root_eval N t).tendsto x).comp hlim
    have hlC := (Complex.continuous_ofReal.tendsto _).comp hl
    have hr := ((continuous_charpoly_eval N (t : ℂ)).tendsto A).comp
      (hA.comp (hns.comp hms.tendsto_atTop))
    rw [charpoly_eval_eigenvalues A t] at hr
    exact tendsto_nhds_unique hlC
      (hr.congr (fun n => charpoly_eval_eigenvalues (An (ns (ms n))) t))
  have hx := Orbital.rootPolynomial_injective N he
  exact ⟨ms, hx ▸ hlim⟩

theorem measurable_eigenvalues (N : ℕ) : Measurable (@eigenvalues N) :=
  (continuous_eigenvalues N).measurable

theorem measurable_corner_spectrum (N : ℕ) :
    Measurable (fun A : InfiniteHermitian => eigenvalues (corner N A)) :=
  (measurable_eigenvalues N).comp (measurable_corner N)

end OV.MatrixModel
