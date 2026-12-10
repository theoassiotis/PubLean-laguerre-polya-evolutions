import ISDE.Intertwiners.HaarFiniteCorners
import OrbitalBeta.Boundary.JointDiagonalInjectivity
import OrbitalBetaRandomEntire.FiniteMatrixDiagonalUniqueness
import OrbitalBetaRandomEntire.NativeRowExtension
import OrbitalBetaRandomEntire.PureDiagonalExport

/-! The joint matrix diagonal of the actual Haar spectral mixture.

The finite corner factorisation and the trace calculation are adapted from
`OV.MatrixFiniteArrays` and `OV.PureBoundaryIdentification` in the bundled `OV` library. The prefix is carried to the
receiving orbital-beta law by its checked finite-row equivalence. 
-/

open Matrix MeasureTheory ProbabilityTheory Set

namespace OV.MatrixModel

noncomputable def spectralCorners : (N : ℕ) → Hermitian N → Orbital.Rows N
  | 0 => eigenvalues
  | N + 1 => fun A => (eigenvalues A, spectralCorners N (restrict (Nat.le_succ N) A))

theorem measurable_spectralCorners (N : ℕ) : Measurable (spectralCorners N) := by
  induction N with
  | zero => exact measurable_eigenvalues 0
  | succ N ih => exact (measurable_eigenvalues _).prodMk (ih.comp (continuous_restrict _).measurable)

theorem matrixOrbitalKernel_ae_spectrum (N : ℕ) (x : Tuple N) :
    ∀ᵐ A ∂matrixOrbitalKernel N x, eigenvalues A = x := by
  have he : ∀ᵐ y ∂(matrixOrbitalKernel N x).map eigenvalues, y = x := by
    rw [matrixOrbitalKernel_spectrum]
    exact ae_eq_dirac id
  exact (ae_map_iff (measurable_eigenvalues N).aemeasurable
    (measurableSet_eq_fun measurable_id measurable_const)).mp he

theorem matrixOrbitalKernel_spectralCorners (N : ℕ) (x : Tuple N) :
    (matrixOrbitalKernel N x).map (spectralCorners N) = Orbital.orbitalKernel 1 zero_lt_one N x := by
  induction N with
  | zero =>
    rw [spectralCorners, matrixOrbitalKernel_spectrum]
    rfl
  | succ N ih =>
    have hmap : (matrixOrbitalKernel (N + 1) x).map (spectralCorners (N + 1)) =
        ((matrixOrbitalKernel (N + 1) x).map (restrict (Nat.le_succ N))).map
          ((Prod.mk x) ∘ spectralCorners N) := by
      have hm : Measurable ((Prod.mk x) ∘ spectralCorners N) :=
        measurable_prodMk_left.comp (measurable_spectralCorners N)
      rw [Measure.map_map hm (continuous_restrict _).measurable]
      apply Measure.map_congr
      filter_upwards [matrixOrbitalKernel_ae_spectrum (N + 1) x] with A hA
      change (eigenvalues A, spectralCorners N (restrict (Nat.le_succ N) A)) =
        (x, spectralCorners N (restrict (Nat.le_succ N) A))
      rw [hA]
    have hK : (matrixOrbitalKernel N).map (spectralCorners N) = Orbital.orbitalKernel 1 zero_lt_one N := by
      ext y : 1
      rw [Kernel.map_apply _ (measurable_spectralCorners N)]
      exact ih y
    rw [hmap, matrixOrbitalKernel_compression,
      ← Measure.map_map measurable_prodMk_left (measurable_spectralCorners N),
      Measure.map_comp _ _ (measurable_spectralCorners N), hK,
      Orbital.orbitalKernel_succ_apply, Kernel.comp_apply]

theorem eigenvalues_sum_eq_trace_re {N : ℕ} (A : Hermitian N) :
    (eigenvalues A).sum = A.val.trace.re := by
  have hs : (∑ i : Fin N, A.property.eigenvalues i) = (eigenvalues A).sum := by
    let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
    calc
      _ = ∑ i : Fin (Fintype.card (Fin N)), A.property.eigenvalues₀ i := Equiv.sum_comp e _
      _ = _ := (Equiv.sum_comp (finCongr (Fintype.card_fin N).symm)
        (fun i => A.property.eigenvalues₀ i)).symm
  rw [A.property.trace_eq_sum_eigenvalues]
  simpa using hs.symm

end OV.MatrixModel

namespace ISDE

open OV.MatrixModel OrbitalBetaRandomEntire OrbitalBetaRandomEntire.FiniteMatrix Approximation
open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

/-- The nested prefix of all actual principal-corner spectra of a matrix. -/
noncomputable def matrixSpectralPrefix (n : ℕ) (A : Hermitian (n + 1)) :
    OrbitalPrefix (n + 1) := nativeRowsToPrefix (n + 1) (spectralCorners (n + 1) A)

theorem measurable_matrixSpectralPrefix (n : ℕ) : Measurable (matrixSpectralPrefix n) :=
  (measurable_nativeRowsToPrefix (n + 1)).comp (measurable_spectralCorners (n + 1))

@[simp] theorem matrixSpectralPrefix_top (n : ℕ) (A : Hermitian (n + 1)) :
    (matrixSpectralPrefix n A).2 = ofTuple (eigenvalues A) := rfl

@[simp] theorem matrixSpectralPrefix_lower (n : ℕ) (A : Hermitian (n + 2)) :
    (matrixSpectralPrefix (n + 1) A).1 =
      matrixSpectralPrefix n (restrict (Nat.le_succ (n + 1)) A) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem matrixOrbitalKernel_map_matrixSpectralPrefix (n : ℕ) (x : Row (n + 1)) :
    (matrixOrbitalKernel (n + 1) (toTuple x)).map (matrixSpectralPrefix n) =
      orbitalBetaPrefix (.finite thetaOne) n x := by
  change ((matrixOrbitalKernel (n + 1) (toTuple x)).map
    (nativeRowsToPrefix (n + 1) ∘ spectralCorners (n + 1))) = _
  rw [← Measure.map_map (measurable_nativeRowsToPrefix _) (measurable_spectralCorners _),
    matrixOrbitalKernel_spectralCorners]
  simpa only [ofTuple_toTuple, thetaOne, orbitalBetaPrefix] using native_orbitalKernel_map_prefix thetaOne n (toTuple x)

private theorem rowSum_matrixSpectrum {N : ℕ} (A : Hermitian N) :
    rowSum (ofTuple (eigenvalues A)) = A.val.trace.re :=
  eigenvalues_sum_eq_trace_re A

/-- The entire trace-increment vector is the literal matrix diagonal. -/
theorem prefixDiagonalVector_matrixSpectralPrefix (n : ℕ) (A : Hermitian (n + 1)) :
    prefixDiagonalVector n (matrixSpectralPrefix n A) = realDiagonal A := by
  induction n with
  | zero =>
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change (ofTuple (eigenvalues A)).val 0 = (A.val 0 0).re
    calc
      _ = rowSum (ofTuple (eigenvalues A)) := (Fin.sum_univ_one _).symm
      _ = _ := by
        rw [rowSum_matrixSpectrum]
        change (∑ i : Fin 1, A.val i i).re = _
        rw [Fin.sum_univ_one]
  | succ n ih =>
    funext i
    change prefixDiagonal (n+1) i (matrixSpectralPrefix (n+1) A) = _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [prefixDiagonal_last, matrixSpectralPrefix_top, matrixSpectralPrefix_lower,
        matrixSpectralPrefix_top, rowSum_matrixSpectrum, rowSum_matrixSpectrum]
      change (∑ j : Fin (n+2), A.val j j).re -
        (∑ j : Fin (n+1), A.val j.castSucc j.castSucc).re = _
      rw [Fin.sum_univ_castSucc]
      simp [realDiagonal]
    · rw [prefixDiagonal_castSucc, matrixSpectralPrefix_lower]
      exact congrFun (ih (restrict (Nat.le_succ (n+1)) A)) j

/-- Conjugate each top row by normalized Haar and mix by the given row law. -/
noncomputable def haarSpectralMixture (n : ℕ) (μ : Measure (Row (n + 1))) :
    Measure (Hermitian (n + 1)) :=
  matrixOrbitalKernel (n + 1) ∘ₘ μ.map toTuple

instance haarSpectralMixture_isProbabilityMeasure (n : ℕ) (μ : Measure (Row (n+1)))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (haarSpectralMixture n μ) := by
  let : IsProbabilityMeasure (μ.map toTuple) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_toTuple _).aemeasurable).2 inferInstance
  unfold haarSpectralMixture
  infer_instance

theorem haarSpectralMixture_invariant (n : ℕ) (μ : Measure (Row (n+1))) :
    UnitarilyInvariant (haarSpectralMixture n μ) := by
  intro U
  have hU : Measurable (conjugate U) :=
    ((continuous_conjugate (n+1)).comp (continuous_const.prodMk continuous_id)).measurable
  unfold haarSpectralMixture
  rw [Measure.map_comp _ _ hU]
  congr 1
  ext x : 1
  rw [Kernel.map_apply _ hU]
  exact matrixOrbitalKernel_invariant (n+1) x U

theorem haarSpectralMixture_map_spectrum (n : ℕ) (μ : Measure (Row (n+1))) :
    (haarSpectralMixture n μ).map (fun A => ofTuple (eigenvalues A)) = μ := by
  unfold haarSpectralMixture
  change Measure.map (ofTuple ∘ eigenvalues) _ = _
  rw [← Measure.map_map (measurable_ofTuple _) (measurable_eigenvalues _),
    Measure.map_comp _ _ (measurable_eigenvalues _)]
  have hK : (matrixOrbitalKernel (n + 1)).map eigenvalues = Kernel.id := by
    ext x : 1
    rw [Kernel.map_apply _ (measurable_eigenvalues _), matrixOrbitalKernel_spectrum, Kernel.id_apply]
  rw [hK, Measure.id_comp, Measure.map_map (measurable_ofTuple _) (measurable_toTuple _)]
  exact Measure.map_id

theorem haarSpectralMixture_map_prefix (n : ℕ) (μ : Measure (Row (n+1))) :
    (haarSpectralMixture n μ).map (matrixSpectralPrefix n) =
      orbitalBetaPrefixMeasure (.finite thetaOne) n μ := by
  rw [haarSpectralMixture, Measure.map_comp _ _ (measurable_matrixSpectralPrefix n),
    orbitalBetaPrefixMeasure, finiteOrbitalMeasure,
    Measure.bind_map (measurable_toTuple _).aemeasurable (Kernel.aemeasurable _)]
  apply Measure.bind_congr_right
  refine ae_of_all _ fun x => ?_
  change ((matrixOrbitalKernel (n + 1)).map (matrixSpectralPrefix n)) (toTuple x) =
    orbitalBetaPrefix (.finite thetaOne) n x
  rw [Kernel.map_apply _ (measurable_matrixSpectralPrefix n)]
  exact matrixOrbitalKernel_map_matrixSpectralPrefix n x

theorem haarSpectralMixture_map_diagonal (n : ℕ) (μ : Measure (Row (n+1))) :
    (haarSpectralMixture n μ).map realDiagonal = finiteOrbitalJointDiagonalLaw thetaOne n μ := by
  rw [finiteOrbitalJointDiagonalLaw, ← haarSpectralMixture_map_prefix,
    Measure.map_map (measurable_prefixDiagonalVector _) (measurable_matrixSpectralPrefix _)]
  congr 1
  funext A
  exact (prefixDiagonalVector_matrixSpectralPrefix n A).symm

/-- A finite Haar orbit of the actual pure boundary row has iid diagonals,
by the checked factorisation of its coherently coupled corner array. -/
theorem haarSpectralMixture_boundary_map_diagonal (n : ℕ) (w : Omega) :
    (haarSpectralMixture n (boundaryDACorner n w)).map realDiagonal =
      Measure.pi (fun _ : Fin (n+1) => finiteDiagonalLaw thetaOne w) := by
  rw [haarSpectralMixture_map_diagonal]
  let M := unitaryOrbitalBoundary.pure w
  have hM : Coherent (dixonAnderson (.finite thetaOne)) M :=
    (unitaryOrbitalBoundary.classification.1 w).1
  have hm : (lawRowMarginals M n : Measure (Row (n+1))) = boundaryDACorner n w :=
    (boundaryDACorner_apply n w).symm
  have hd : diagonalLaw M = iidDiagonalLaw thetaOne w :=
    boundaryInterface_pure_diagonalLaw thetaOne w
  rw [← hm, finiteOrbitalJointDiagonalLaw_rowMarginal_eq thetaOne M hM, hd,
    map_initialCoordinates_iidDiagonalLaw]

end ISDE
