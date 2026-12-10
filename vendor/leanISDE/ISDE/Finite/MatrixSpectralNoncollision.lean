import ISDE.Finite.LogVandermondeBarrier
import ISDE.Finite.MatrixSpectralIto
import LaguerreEvolution.Internal.ClosedExitStoppedProcessControl
import LaguerreEvolution.Internal.JacobiClosedGapExit

/-! The logarithmic Vandermonde of the decreasing matrix spectrum
and its matrix-generator identity on the simple-spectrum locus. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ISDE.Finite

open ISDE.Approximation
open LaguerreGeneral.Internal

theorem secondFDeriv_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {f : F → G} {g : E → F} {z : E} (hf : ContDiffAt ℝ 2 f (g z))
    (hg : ContDiffAt ℝ 2 g z) (v w : E) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) z v w =
      fderiv ℝ (fderiv ℝ f) (g z) (fderiv ℝ g z v) (fderiv ℝ g z w) +
        fderiv ℝ f (g z) (fderiv ℝ (fderiv ℝ g) z v w) := by
  have hNear : fderiv ℝ (f ∘ g) =ᶠ[𝓝 z] fun x => (fderiv ℝ f (g x)).comp (fderiv ℝ g x) := by
    filter_upwards [(hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))),
      hg.eventually (by norm_num)] with x hfx hgx
    exact ((hfx.differentiableAt (by norm_num)).hasFDerivAt.comp x
      (hgx.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hgf := hg.differentiableAt (by norm_num)
  have hDf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hC := ((hDf.hasFDerivAt.comp z hgf.hasFDerivAt).clm_comp hDg.hasFDerivAt).fderiv
  rw [hNear.fderiv_eq]
  change (fderiv ℝ (fun y => ((fderiv ℝ f ∘ g) y).comp (fderiv ℝ g y)) z) v w = _
  rw [hC]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

theorem clm_apply_eq_coordinate_sum {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : (I → ℝ) →L[ℝ] E) (x : I → ℝ) :
    L x = ∑ i, x i • L (Pi.single i 1) := by
  have h (i : I) : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  conv_lhs => rw [← Finset.univ_sum_single x]
  simp only [map_sum, h, map_smul]

theorem hessian_sum_diagonal_covariance {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (H : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℝ) (s : J → I → ℝ) (v : I → ℝ)
    (hCov : ∀ i j, (∑ u, s u i * s u j) = if i = j then v i else 0) :
    (∑ u, H (s u) (s u)) = ∑ i, v i * H (Pi.single i 1) (Pi.single i 1) := by
  calc
    _ = ∑ u, ∑ i, ∑ j, (s u i * s u j) * H (Pi.single i 1) (Pi.single j 1) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [clm_apply_eq_coordinate_sum H (s u)]
      simp only [_root_.sum_apply, _root_.smul_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [clm_apply_eq_coordinate_sum (H (Pi.single i 1)) (s u)]
      simp only [smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, (∑ u, s u i * s u j) * H (Pi.single i 1) (Pi.single j 1) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp [hCov]

private theorem hasDerivAt_update {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun r => Function.update x i r) (Pi.single i 1) t := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id' t
  · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    exact hasDerivAt_const t (x j)

theorem coordinate_deriv_eq_fderiv {N : ℕ} (f : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) (i : Fin N) (hf : ContDiffAt ℝ 2 f x) :
    deriv (fun r => f (Function.update x i r)) (x i) = fderiv ℝ f x (Pi.single i 1) := by
  have hdf : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact (hf.differentiableAt (by norm_num)).hasFDerivAt
  exact (hdf.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv

theorem coordinate_deriv_two_eq_secondFDeriv {N : ℕ} (f : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) (i : Fin N) (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun r => f (Function.update x i r)) (x i) =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1) := by
  let g (r : ℝ) := Function.update x i r
  let L : ℝ →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Pi.single i 1)
  have hg : ContDiff ℝ 2 g := by
    apply contDiff_pi.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simp only [g, Function.update_self]
      exact contDiff_id
    · simp only [g, Function.update_of_ne hj]
      exact contDiff_const
  have hL : fderiv ℝ g = fun _ => L := funext fun r => (hasDerivAt_update x i r).hasFDerivAt.fderiv
  have hgx : g (x i) = x := by simp [g]
  have hfx : ContDiffAt ℝ 2 f (g (x i)) := by rw [hgx]; exact hf
  have hF : ContDiffAt ℝ 2 (f ∘ g) (x i) := hfx.comp _ hg.contDiffAt
  have hF₂ := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hD : deriv (deriv (f ∘ g)) (x i) =
      fderiv ℝ (fderiv ℝ (f ∘ g)) (x i) 1 1 := by
    have he := (hF₂.clm_apply (hasFDerivAt_const (1 : ℝ) (x i))).fderiv
    change fderiv ℝ (deriv (f ∘ g)) (x i) = _ at he
    rw [← fderiv_apply_one_eq_deriv, he]
    simp
  change iteratedDeriv 2 (f ∘ g) (x i) = _
  have h₂L : fderiv ℝ (fun _ : ℝ => L) (x i) = 0 := (hasFDerivAt_const L (x i)).fderiv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hD,
    secondFDeriv_comp hfx hg.contDiffAt, hgx, hL, h₂L]
  simp [L]

/-- The ordered row of eigenvalues as a function of the matrix SDE coordinates. -/
noncomputable def matrixCoordinateSpectrum {N : ℕ} (z : MatrixCoordinates N) : Fin N → ℝ :=
  fun i => matrixCoordinateEigenvalue i z

theorem continuous_matrixCoordinateSpectrum {N : ℕ} :
    Continuous (matrixCoordinateSpectrum : MatrixCoordinates N → Fin N → ℝ) :=
  continuous_pi continuous_matrixCoordinateEigenvalue

theorem contDiffAt_matrixCoordinateSpectrum {N : ℕ} (z : MatrixCoordinates N)
    (hz : StrictAnti (matrixCoordinateSpectrum z)) :
    ContDiffAt ℝ 2 matrixCoordinateSpectrum z :=
  contDiffAt_pi.mpr fun i => (contDiffAt_matrixCoordinateEigenvalue z hz i).of_le (by simp)

private theorem firstFDeriv_spectral_coordinate {N : ℕ} (z : MatrixCoordinates N)
    (hz : StrictAnti (matrixCoordinateSpectrum z)) (i : Fin N) (v : MatrixCoordinates N) :
    fderiv ℝ matrixCoordinateSpectrum z v i = fderiv ℝ (matrixCoordinateEigenvalue i) z v := by
  let p : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he := (p.hasFDerivAt.comp z
    ((contDiffAt_matrixCoordinateSpectrum z hz).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  change fderiv ℝ (matrixCoordinateEigenvalue i) z = _ at he
  rw [he]
  rfl

private theorem secondFDeriv_spectral_coordinate {N : ℕ} (z : MatrixCoordinates N)
    (hz : StrictAnti (matrixCoordinateSpectrum z)) (i : Fin N) (v w : MatrixCoordinates N) :
    fderiv ℝ (fderiv ℝ matrixCoordinateSpectrum) z v w i =
      fderiv ℝ (fderiv ℝ (matrixCoordinateEigenvalue i)) z v w := by
  let p : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he := secondFDeriv_comp (f := p) (g := matrixCoordinateSpectrum)
    p.contDiff.contDiffAt (contDiffAt_matrixCoordinateSpectrum z hz) v w
  change fderiv ℝ (fderiv ℝ (matrixCoordinateEigenvalue i)) z v w = _ at he
  have hp : fderiv ℝ (p : (Fin N → ℝ) → ℝ) = fun _ => p := funext fun _ => p.fderiv
  have h₂p : fderiv ℝ (fun _ : Fin N → ℝ => p) (matrixCoordinateSpectrum z) = 0 :=
    (hasFDerivAt_const p (matrixCoordinateSpectrum z)).fderiv
  rw [he, hp, h₂p]
  simp [p]

/-- The coordinate matrix generator on a locally smooth spectral test
is the unscaled interacting generator at the simple decreasing row. -/
theorem matrixCoordinateTestGenerator_comp_spectrum {N : ℕ} (η : ℝ)
    (f : (Fin N → ℝ) → ℝ) (z : MatrixCoordinates N) (hz : StrictAnti (matrixCoordinateSpectrum z))
    (hf : ContDiffAt ℝ 2 f (matrixCoordinateSpectrum z)) :
    matrixCoordinateTestGenerator η (f ∘ matrixCoordinateSpectrum) z =
      unscaledInteractingGenerator η f (matrixCoordinateSpectrum z) := by
  let x := matrixCoordinateSpectrum z
  let G := fderiv ℝ f x
  let H := fderiv ℝ (fderiv ℝ f) x
  let A (u : MatrixDriverIndex N) : MatrixCoordinates N := fun i => noiseCoordinate z i u
  let a := fderiv ℝ matrixCoordinateSpectrum z (driftCoordinate η z)
  let c (u : MatrixDriverIndex N) := fderiv ℝ (fderiv ℝ matrixCoordinateSpectrum) z (A u) (A u)
  let b := a + (1 / 2 : ℝ) • ∑ u, c u
  let s (u : MatrixDriverIndex N) := fderiv ℝ matrixCoordinateSpectrum z (A u)
  have hE := contDiffAt_matrixCoordinateSpectrum z hz
  have hb : b = unscaledInteractingDrift η x := by
    funext i
    simp only [b, a, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      firstFDeriv_spectral_coordinate z hz, secondFDeriv_spectral_coordinate z hz]
    exact coordinateTestGenerator_eigenvalue η z hz i
  have hCov (i j : Fin N) : (∑ u, s u i * s u j) = if i = j then (x i) ^ 2 else 0 := by
    simp only [s, firstFDeriv_spectral_coordinate z hz]
    exact coordinateTestNoise_eigenvalue_covariance z hz i j
  have hGen : matrixCoordinateTestGenerator η (f ∘ matrixCoordinateSpectrum) z =
      G b + (1 / 2 : ℝ) * ∑ u, H (s u) (s u) := by
    unfold matrixCoordinateTestGenerator
    rw [((hf.differentiableAt (by norm_num)).hasFDerivAt.comp z
      (hE.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    simp_rw [secondFDeriv_comp hf hE]
    simp only [G, H, b, a, c, s, x, A, ContinuousLinearMap.comp_apply,
      map_add, map_smul, map_sum, smul_eq_mul, Finset.sum_add_distrib]
    ring
  rw [hGen, hb, hessian_sum_diagonal_covariance H s (fun i => (x i) ^ 2) hCov,
    clm_apply_eq_coordinate_sum G, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold unscaledInteractingGenerator
  apply Finset.sum_congr rfl
  intro i _
  change unscaledInteractingDrift η x i * fderiv ℝ f x (Pi.single i 1) +
      (1 / 2 : ℝ) * ((x i) ^ 2 * fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1)) =
    (x i) ^ 2 / 2 * iteratedDeriv 2 (fun r => f (Function.update x i r)) (x i) +
      unscaledInteractingDrift η x i * deriv (fun r => f (Function.update x i r)) (x i)
  rw [coordinate_deriv_eq_fderiv f x i hf, coordinate_deriv_two_eq_secondFDeriv f x i hf]
  ring

/-- The descending Vandermonde is positive exactly at simple matrix spectra. -/
theorem matrixCoordinateVandermonde_pos_iff {N : ℕ} (z : MatrixCoordinates N) :
    0 < descendingVandermonde (matrixCoordinateSpectrum z) ↔ StrictAnti (matrixCoordinateSpectrum z) := by
  refine ⟨fun h => ?_, descendingVandermonde_pos⟩
  have hi : Function.Injective (matrixCoordinateSpectrum z) := by
    by_contra he
    exact h.ne' (descendingVandermonde_eq_zero_of_not_injective _ he)
  exact (antitone_orderedHermitianEigenvalues ((matrixCoordinates N).symm z)).strictAnti_of_injective hi

/-- The log barrier as an observable of the actual Hermitian coordinates. -/
noncomputable def matrixCoordinateLogVandermonde {N : ℕ} (z : MatrixCoordinates N) : ℝ :=
  Real.log (descendingVandermonde (matrixCoordinateSpectrum z))

theorem contDiffAt_matrixCoordinateLogVandermonde {N : ℕ} (z : MatrixCoordinates N)
    (hz : StrictAnti (matrixCoordinateSpectrum z)) :
    ContDiffAt ℝ 2 matrixCoordinateLogVandermonde z := by
  have hU : IsOpen {x : Fin N → ℝ | 0 < descendingVandermonde x} :=
    isOpen_lt continuous_const contDiff_descendingVandermonde.continuous
  have h := (contDiffOn_log_descendingVandermonde N).contDiffAt
    (hU.mem_nhds (descendingVandermonde_pos hz))
  exact (h.of_le (by simp)).comp z (contDiffAt_matrixCoordinateSpectrum z hz)

/-- The actual matrix generator of the logarithmic Vandermonde has the same
eigenvalue and nonnegative square sum as the finite particle generator. -/
theorem matrixCoordinateTestGenerator_logVandermonde {N : ℕ} (η : ℝ) (z : MatrixCoordinates N)
    (hz : StrictAnti (matrixCoordinateSpectrum z)) :
    matrixCoordinateTestGenerator η matrixCoordinateLogVandermonde z =
      vandermondeEigenvalue η N + (1 / 2) * ∑ i : Fin N,
        (matrixCoordinateSpectrum z i) ^ 2 *
          (∑ j ∈ univ.erase i, (matrixCoordinateSpectrum z i - matrixCoordinateSpectrum z j)⁻¹) ^ 2 := by
  have hU : IsOpen {x : Fin N → ℝ | 0 < descendingVandermonde x} :=
    isOpen_lt continuous_const contDiff_descendingVandermonde.continuous
  have hf : ContDiffAt ℝ 2 (Real.log ∘ descendingVandermonde) (matrixCoordinateSpectrum z) :=
    ((contDiffOn_log_descendingVandermonde N).contDiffAt
      (hU.mem_nhds (descendingVandermonde_pos hz))).of_le (by simp)
  exact (matrixCoordinateTestGenerator_comp_spectrum η (Real.log ∘ descendingVandermonde) z hz hf).trans
    (unscaledInteractingGenerator_log_descendingVandermonde η _ hz)

/-- A compactly supported C² cutoff agrees with the logarithmic matrix
observable on a neighborhood of any compact simple set. -/
theorem exists_matrixCoordinateLogVandermonde_cutoff {N : ℕ} {K : Set (MatrixCoordinates N)}
    (hK : IsCompact K) (hKs : ∀ z ∈ K, StrictAnti (matrixCoordinateSpectrum z)) :
    ∃ f : MatrixCoordinates N → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      ∀ z ∈ K, f =ᶠ[𝓝 z] matrixCoordinateLogVandermonde :=
  exists_contDiff_cutoff_on_matrixSimple hK hKs matrixCoordinateLogVandermonde
    contDiffAt_matrixCoordinateLogVandermonde

private theorem matrixCoordinateTestGenerator_congr_nhds {N : ℕ} {f g : MatrixCoordinates N → ℝ}
    (η : ℝ) {z : MatrixCoordinates N} (h : f =ᶠ[𝓝 z] g) :
    matrixCoordinateTestGenerator η f z = matrixCoordinateTestGenerator η g z := by
  unfold matrixCoordinateTestGenerator
  rw [h.fderiv_eq, (h.fderiv).fderiv_eq]

private theorem matrixCoordinateTestNoise_bound {N : ℕ} (f : MatrixCoordinates N → ℝ)
    (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) (u : MatrixDriverIndex N) :
    ∃ C : ℕ, ∀ z, ‖matrixCoordinateTestNoise f z u‖ ≤ (C : ℝ) := by
  obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuousOn (continuous_matrixCoordinateTestNoise f hf u).continuousOn
  refine ⟨⌈C⌉₊, fun z => ?_⟩
  by_cases hz : z ∈ tsupport f
  · exact (hC z hz).trans (Nat.le_ceil C)
  · rw [matrixCoordinateTestNoise, fderiv_of_notMem_tsupport ℝ hz]
    simp

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
variable {η : ℝ} {H₀ : Hermitian N}

noncomputable def matrixObservableNoiseIntegral (X : MatrixSDESolution D η H₀)
    (f : MatrixCoordinates N → ℝ) (hf : ContDiff ℝ 2 f) (u : MatrixDriverIndex N) :
    ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
    (fun t ω => matrixCoordinateTestNoise f (X.X t ω) u)
    (fun t => (continuous_matrixCoordinateTestNoise f hf u).comp_stronglyMeasurable (X.adapted t))
    (X.continuous.mono fun _ hc => (continuous_matrixCoordinateTestNoise f hf u).comp hc)

theorem matrixObservableNoiseIntegral_closedExit (X : MatrixSDESolution D η H₀)
    (f : MatrixCoordinates N → ℝ) (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    (g : ℝ≥0 → Ω → ℝ) (hga : StronglyAdapted D.filtration g) (hgc : ∀ᵐ ω ∂P, Continuous (fun t => g t ω))
    (T : ℝ≥0) (u : MatrixDriverIndex N) :
    let I := matrixObservableNoiseIntegral X f hf u
    let ρ := boundedClosedExitTime g T
    Integrable (fun ω => I (ρ ω) ω) P ∧ (∫ ω, I (ρ ω) ω ∂P) = 0 := by
  let I := matrixObservableNoiseIntegral X f hf u
  let ρ := boundedClosedExitTime g T
  change Integrable (fun ω => I (ρ ω) ω) P ∧ (∫ ω, I (ρ ω) ω ∂P) = 0
  let K := fun t ω => matrixCoordinateTestNoise f (X.X t ω) u
  have hKa : StronglyAdapted D.filtration K := fun t =>
    (continuous_matrixCoordinateTestNoise f hf u).comp_stronglyMeasurable (X.adapted t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    X.continuous.mono fun _ hc => (continuous_matrixCoordinateTestNoise f hf u).comp hc
  obtain ⟨C, hC⟩ := matrixCoordinateTestNoise_bound f hf hfs u
  obtain ⟨_, _, J, hJ, hI⟩ :=
    continuousLocalIto_spec (D.brownian u) D.filtration (D.adapted u) (D.independent u) K hKa hKc
  have hEq : ∀ᵐ ω ∂P, ∀ t, I t ω = J C t ω := by
    filter_upwards [hI] with ω hω t
    exact hω t C (fun s _ => hC (X.X s ω)) t le_rfl
  have hI0 : I 0 =ᵐ[P] 0 :=
    continuousLocalIto_zero_time (D.brownian u) D.filtration (D.adapted u) (D.independent u) K hKa hKc
  have hJ0 : J C 0 =ᵐ[P] 0 := by
    filter_upwards [hEq, hI0] with ω he hz
    exact (he 0).symm.trans hz
  have hStopped := continuous_martingale_closed_exit_mean D.filtration g hga hgc (J C)
    (hJ C).2.1 (hJ C).2.2.1 T
  have hEqStopped : (fun ω => I (ρ ω) ω) =ᵐ[P] fun ω => J C (ρ ω) ω :=
    hEq.mono fun ω he => he (ρ ω)
  refine ⟨hStopped.1.congr hEqStopped.symm, ?_⟩
  rw [integral_congr_ae hEqStopped, hStopped.2.2, integral_congr_ae hJ0]
  simp

/-- The descending Vandermonde as a continuous observable of the matrix. -/
noncomputable def matrixCoordinateVandermonde (z : MatrixCoordinates N) : ℝ :=
  descendingVandermonde (matrixCoordinateSpectrum z)

theorem continuous_matrixCoordinateVandermonde :
    Continuous (matrixCoordinateVandermonde : MatrixCoordinates N → ℝ) :=
  contDiff_descendingVandermonde.continuous.comp continuous_matrixCoordinateSpectrum

private noncomputable def matrixVandermondeContact (X : MatrixSDESolution D η H₀) (ε : ℝ) :
    ℝ≥0 → Ω → ℝ := fun t w => matrixCoordinateVandermonde (X.X t w) - ε

private noncomputable def matrixNormContact (X : MatrixSDESolution D η H₀) (R : ℝ) :
    ℝ≥0 → Ω → ℝ := fun t w => R - ‖X.X t w‖

private noncomputable def matrixVandermondeContactEvent (X : MatrixSDESolution D η H₀)
    (ε R : ℝ) (T : ℝ≥0) : Set Ω :=
  closedPrefixEvent (matrixVandermondeContact X ε) T \ closedPrefixEvent (matrixNormContact X R) T

private theorem stronglyAdapted_matrixVandermondeContact (X : MatrixSDESolution D η H₀) (ε : ℝ) :
    StronglyAdapted D.filtration (matrixVandermondeContact X ε) := fun t =>
  ((continuous_matrixCoordinateVandermonde.sub continuous_const).comp_stronglyMeasurable (X.adapted t))

private theorem stronglyAdapted_matrixNormContact (X : MatrixSDESolution D η H₀) (R : ℝ) :
    StronglyAdapted D.filtration (matrixNormContact X R) := fun t =>
  stronglyMeasurable_const.sub ((continuous_norm.comp_stronglyMeasurable (X.adapted t)))

private theorem measurableSet_matrixVandermondeContactEvent (X : MatrixSDESolution D η H₀)
    (ε R : ℝ) (T : ℝ≥0) : MeasurableSet (matrixVandermondeContactEvent X ε R T) :=
  ((D.filtration.le T) _ (closedPrefixEvent_measurable D.filtration _ (stronglyAdapted_matrixVandermondeContact X ε) T)).diff
    ((D.filtration.le T) _ (closedPrefixEvent_measurable D.filtration _ (stronglyAdapted_matrixNormContact X R) T))

set_option maxHeartbeats 1500000 in
private theorem matrixVandermondeContact_probability_bound (X : MatrixSDESolution D η H₀)
    (T : ℝ≥0) (R ε C : ℝ) (hε : 0 < ε)
    (hR0 : ‖matrixCoordinates N H₀‖ ≤ R)
    (hε0 : ε ≤ matrixCoordinateVandermonde (matrixCoordinates N H₀))
    (hC : ∀ z : MatrixCoordinates N, ‖z‖ ≤ R → StrictAnti (matrixCoordinateSpectrum z) →
      matrixCoordinateLogVandermonde z ≤ C) :
    P.real (matrixVandermondeContactEvent X ε R T) * (C - Real.log ε) ≤
      C - matrixCoordinateLogVandermonde (matrixCoordinates N H₀) +
        |vandermondeEigenvalue η N| * (T : ℝ) := by
  let z₀ := matrixCoordinates N H₀
  let K : Set (MatrixCoordinates N) :=
    Metric.closedBall 0 R ∩ {z | ε ≤ matrixCoordinateVandermonde z}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_matrixCoordinateVandermonde)
  have hKs (z : MatrixCoordinates N) (hz : z ∈ K) : StrictAnti (matrixCoordinateSpectrum z) :=
    (matrixCoordinateVandermonde_pos_iff z).mp (hε.trans_le hz.2)
  have hKn (z : MatrixCoordinates N) (hz : z ∈ K) : ‖z‖ ≤ R := by
    have hz' := hz.1
    rwa [Metric.mem_closedBall, dist_zero_right] at hz'
  have hz₀ : z₀ ∈ K := ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hR0, hε0⟩
  obtain ⟨f, hf, hfs, hfK⟩ := exists_matrixCoordinateLogVandermonde_cutoff hK hKs
  let a := matrixVandermondeContact X ε
  let b := matrixNormContact X R
  let g (t : ℝ≥0) (w : Ω) := min (b t w) (a t w)
  have hga : StronglyAdapted D.filtration g := fun t =>
    (continuous_fst.min continuous_snd : Continuous (fun p : ℝ × ℝ => min p.1 p.2)).comp_stronglyMeasurable
      ((stronglyAdapted_matrixNormContact X R t).prodMk (stronglyAdapted_matrixVandermondeContact X ε t))
  have hac : ∀ᵐ w ∂P, Continuous (fun t => a t w) :=
    X.continuous.mono fun _ hc => (continuous_matrixCoordinateVandermonde.comp hc).sub continuous_const
  have hbc : ∀ᵐ w ∂P, Continuous (fun t => b t w) :=
    X.continuous.mono fun _ hc => continuous_const.sub hc.norm
  have hgc : ∀ᵐ w ∂P, Continuous (fun t => g t w) := by
    filter_upwards [hac,hbc] with w ha hb
    exact hb.min ha
  let ρ := boundedClosedExitTime g T
  let A := matrixVandermondeContactEvent X ε R T
  have hAm : MeasurableSet A := measurableSet_matrixVandermondeContactEvent X ε R T
  have hCap : ∀ᵐ w ∂P, ∀ s ≤ ρ w, X.X s w ∈ K := by
    filter_upwards [X.initial,hgc] with w h0 hc s hs
    have h0' : 0 ≤ g 0 w := by
      change 0 ≤ min (R - ‖X.X 0 w‖) (matrixCoordinateVandermonde (X.X 0 w) - ε)
      rw [h0]
      exact le_min (sub_nonneg.mpr hR0) (sub_nonneg.mpr hε0)
    have hh := boundedClosedExitTime_nonneg_through g T w hc h0' s hs
    have hh' : 0 ≤ R - ‖X.X s w‖ ∧ 0 ≤ matrixCoordinateVandermonde (X.X s w) - ε :=
      le_min_iff.mp hh
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using sub_nonneg.mp hh'.1,
      sub_nonneg.mp hh'.2⟩
  let I := matrixObservableNoiseIntegral X f hf
  have hI (u : MatrixDriverIndex N) := matrixObservableNoiseIntegral_closedExit X f hf hfs g hga hgc T u
  let J (w : Ω) := ∑ u : MatrixDriverIndex N, I u (ρ w) w
  have hjI : Integrable J P := integrable_finsetSum _ (fun u _ => (hI u).1)
  have hj0 : (∫ w, J w ∂P) = 0 := by
    dsimp only [J]
    rw [integral_finsetSum _ (fun u _ => (hI u).1)]
    exact Finset.sum_eq_zero fun u _ => (hI u).2
  let Z (w : Ω) := f (X.X (ρ w) w) - C
  have hZMeas : AEStronglyMeasurable Z P := by
    have hm := closed_exit_stopped_vector_aestronglyMeasurable D.filtration g hga hgc
      _ X.X X.adapted X.continuous T T
    have he (w : Ω) : min T (ρ w) = ρ w := min_eq_right (boundedClosedExitTime_le g T w)
    change AEStronglyMeasurable (fun w => X.X (min T (ρ w)) w) P at hm
    simp only [he] at hm
    exact (hf.continuous.sub continuous_const).comp_aestronglyMeasurable hm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.continuous.sub continuous_const).continuousOn
  have hZi : Integrable Z P := by
    apply (integrable_const M).mono' hZMeas
    filter_upwards [hCap] with w hc
    exact hM _ (hc _ le_rfl)
  let c₀ := matrixCoordinateLogVandermonde z₀ - C - |vandermondeEigenvalue η N| * (T : ℝ)
  have hLower : ∀ᵐ w ∂P, c₀ + J w ≤ Z w := by
    filter_upwards [X.continuous,X.initial,hCap,X.ito_C2 f hf] with w hXc h0 hcap he
    let G (r : ℝ) := matrixCoordinateTestGenerator η f (X.X r.toNNReal w)
    have hGc : Continuous G := (continuous_matrixCoordinateTestGenerator η f hf).comp (hXc.comp continuous_real_toNNReal)
    have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (ρ w : ℝ)) :
        -|vandermondeEigenvalue η N| ≤ G r := by
      have hrρ : r.toNNReal ≤ ρ w := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hs := hcap _ hrρ
      change -|vandermondeEigenvalue η N| ≤ matrixCoordinateTestGenerator η f (X.X r.toNNReal w)
      rw [matrixCoordinateTestGenerator_congr_nhds η (hfK _ hs),
        matrixCoordinateTestGenerator_logVandermonde η _ (hKs _ hs)]
      exact (neg_abs_le _).trans (le_add_of_nonneg_right (by positivity))
    have hDrift : -|vandermondeEigenvalue η N| * (T : ℝ) ≤
        ∫ r in Ioc (0 : ℝ) (ρ w : ℝ), G r := by
      calc
        _ ≤ -|vandermondeEigenvalue η N| * (ρ w : ℝ) :=
          mul_le_mul_of_nonpos_left (NNReal.coe_le_coe.mpr (boundedClosedExitTime_le g T w)) (neg_nonpos.mpr (abs_nonneg _))
        _ = ∫ _ in (0 : ℝ)..(ρ w : ℝ), (-|vandermondeEigenvalue η N|) := by
          simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ r in (0 : ℝ)..(ρ w : ℝ), G r :=
          intervalIntegral.integral_mono_on (ρ w).coe_nonneg
            (continuous_const.intervalIntegrable _ _) (hGc.intervalIntegrable _ _) hd
        _ = _ := intervalIntegral.integral_of_le (ρ w).coe_nonneg
    have hIto := he (ρ w)
    change f (X.X (ρ w) w) - f (X.X 0 w) = J w + ∫ r in Ioc (0 : ℝ) (ρ w : ℝ), G r at hIto
    rw [h0, (hfK z₀ hz₀).eq_of_nhds] at hIto
    dsimp only [c₀, Z]
    linarith only [hIto, hDrift]
  have hAupper : ∀ᵐ w ∂P, Z w ≤ A.indicator (fun _ => Real.log ε - C) w := by
    filter_upwards [hac,hbc,hgc,hCap] with w hac hbc hgc hcap
    have hKw := hcap (ρ w) le_rfl
    have hpw : 0 < matrixCoordinateVandermonde (X.X (ρ w) w) := hε.trans_le hKw.2
    have hfz : f (X.X (ρ w) w) = matrixCoordinateLogVandermonde (X.X (ρ w) w) :=
      (hfK _ hKw).eq_of_nhds
    change f (X.X (ρ w) w) - C ≤ _
    rw [hfz]
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw]
      obtain ⟨s, hs, ha⟩ := (closedPrefixEvent_iff a T w hac).mp hw.1
      have hg : w ∈ closedPrefixEvent g T :=
        (closedPrefixEvent_iff g T w hgc).mpr ⟨s, hs, (min_le_right _ _).trans ha⟩
      have hgb := boundedClosedExitTime_contact_of_closedPrefixEvent g T w hgc hg
      have hbp : 0 < b (ρ w) w := lt_of_not_ge fun h =>
        hw.2 ((closedPrefixEvent_iff b T w hbc).mpr ⟨ρ w, boundedClosedExitTime_le g T w, h⟩)
      have hap : a (ρ w) w ≤ 0 := le_of_not_gt fun h => (not_lt_of_ge hgb) (lt_min hbp h)
      exact sub_le_sub_right (Real.log_le_log hpw (sub_nonpos.mp hap)) _
    · rw [Set.indicator_of_notMem hw]
      exact sub_nonpos.mpr (hC _ (hKn _ hKw) (hKs _ hKw))
  have hlo := integral_mono_ae ((integrable_const c₀).add hjI) hZi hLower
  simp only [Pi.add_apply] at hlo
  rw [integral_add (integrable_const _) hjI, hj0] at hlo
  simp only [integral_const, probReal_univ, one_smul, add_zero] at hlo
  have hhi := integral_mono_ae hZi ((integrable_const _).indicator hAm) hAupper
  rw [integral_indicator_const _ hAm, smul_eq_mul] at hhi
  dsimp only [c₀] at hlo
  linarith only [hlo, hhi]

private theorem matrixVandermondeContact_zero (X : MatrixSDESolution D η H₀)
    (T : ℝ≥0) (R : ℝ) (hn : ‖matrixCoordinates N H₀‖ ≤ R)
    (h0 : 0 < matrixCoordinateVandermonde (matrixCoordinates N H₀)) :
    P (matrixVandermondeContactEvent X 0 R T) = 0 := by
  let z₀ := matrixCoordinates N H₀
  let a₀ := matrixCoordinateLogVandermonde z₀
  let K := matrixCoordinateSpectrum '' Metric.closedBall (0 : MatrixCoordinates N) R
  have hK : IsCompact K := (isCompact_closedBall _ _).image continuous_matrixCoordinateSpectrum
  obtain ⟨C, hCp⟩ := exists_upperBound_log_descendingVandermonde_of_isCompact hK
  have hC (z : MatrixCoordinates N) (hz : ‖z‖ ≤ R) (hs : StrictAnti (matrixCoordinateSpectrum z)) :
      matrixCoordinateLogVandermonde z ≤ C := by
    apply hCp _ (mem_image_of_mem matrixCoordinateSpectrum ?_) hs
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hCa : a₀ ≤ C := hC z₀ hn ((matrixCoordinateVandermonde_pos_iff _).mp h0)
  let ε (m : ℕ) := Real.exp (a₀ - ((m : ℝ) + 1))
  have hε (m : ℕ) : 0 < ε m := Real.exp_pos _
  have hε0 (m : ℕ) : ε m ≤ matrixCoordinateVandermonde z₀ := by
    apply (Real.exp_le_exp.mpr (sub_le_self _ (by positivity : 0 ≤ (m : ℝ) + 1))).trans_eq
    exact Real.exp_log h0
  let A := matrixVandermondeContactEvent X 0 R T
  have hmono (m : ℕ) : P.real A ≤ P.real (matrixVandermondeContactEvent X (ε m) R T) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [X.continuous] with w hc hw
    have hc₁ : Continuous (fun t => matrixVandermondeContact X 0 t w) :=
      (continuous_matrixCoordinateVandermonde.comp hc).sub continuous_const
    have hc₂ : Continuous (fun t => matrixVandermondeContact X (ε m) t w) :=
      (continuous_matrixCoordinateVandermonde.comp hc).sub continuous_const
    obtain ⟨s, hs, ha⟩ := (closedPrefixEvent_iff _ T w hc₁).mp hw.1
    refine ⟨(closedPrefixEvent_iff _ T w hc₂).mpr ⟨s, hs, ?_⟩, hw.2⟩
    change matrixCoordinateVandermonde (X.X s w) - 0 ≤ 0 at ha
    change matrixCoordinateVandermonde (X.X s w) - ε m ≤ 0
    linarith only [ha, hε m]
  have hI (m : ℕ) : P.real A * ((m : ℝ) + 1) ≤ C - a₀ + |vandermondeEigenvalue η N| * (T : ℝ) := by
    have he : Real.log (ε m) = a₀ - ((m : ℝ) + 1) := Real.log_exp _
    have hd : (m : ℝ) + 1 ≤ C - Real.log (ε m) := by rw [he]; linarith only [hCa]
    refine (mul_le_mul (hmono m) hd (by positivity) measureReal_nonneg).trans ?_
    exact matrixVandermondeContact_probability_bound X T R (ε m) C (hε m) hn (hε0 m) hC
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! hp
  obtain ⟨m, hm⟩ := exists_nat_gt ((C - a₀ + |vandermondeEigenvalue η N| * (T : ℝ)) / P.real A)
  have hm' := (div_lt_iff₀ hp).mp hm
  nlinarith only [hm', hI m, hp]

/-- A matrix solution starting from a simple Hermitian spectrum has strictly
decreasing eigenvalues at every time on one full-probability event. -/
theorem MatrixSDESolution.ae_strict_orderedHermitianEigenvalues
    (X : MatrixSDESolution D η H₀) (h₀ : StrictAnti (orderedHermitianEigenvalues H₀)) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, StrictAnti (orderedHermitianEigenvalues (X.matrix t w)) := by
  have hstart : 0 < matrixCoordinateVandermonde (matrixCoordinates N H₀) := by
    apply (matrixCoordinateVandermonde_pos_iff _).mpr
    change StrictAnti (orderedHermitianEigenvalues ((matrixCoordinates N).symm (matrixCoordinates N H₀)))
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  let R (m : ℕ) := ‖matrixCoordinates N H₀‖ + (m : ℝ) + 1
  have hR (m : ℕ) : ‖matrixCoordinates N H₀‖ ≤ R m := by
    dsimp only [R]
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hNone (n m : ℕ) : ∀ᵐ w ∂P, w ∉ matrixVandermondeContactEvent X 0 (R m) (n : ℝ≥0) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      matrixVandermondeContact_zero X (n : ℝ≥0) (R m) (hR m) hstart
  filter_upwards [X.continuous, ae_all_iff.mpr (fun n => ae_all_iff.mpr (hNone n))] with w hw hnone
  intro t
  change StrictAnti (matrixCoordinateSpectrum (X.X t w))
  let n := ⌈t⌉₊
  have ht : t ≤ (n : ℝ≥0) := Nat.le_ceil t
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) (n : ℝ≥0))).exists_bound_of_continuousOn
    hw.continuousOn
  obtain ⟨m, hm⟩ := exists_nat_gt M
  have hn (s : ℝ≥0) (hs : s ≤ (n : ℝ≥0)) : ‖X.X s w‖ < R m :=
    (hM s ⟨bot_le, hs⟩).trans_lt (hm.trans_le (by
      dsimp only [R]
      linarith only [norm_nonneg (matrixCoordinates N H₀)]))
  by_contra hSimple
  have hzero : matrixCoordinateVandermonde (X.X t w) ≤ 0 := le_of_not_gt fun hp =>
    hSimple ((matrixCoordinateVandermonde_pos_iff _).mp hp)
  apply hnone n m
  have hc₁ : Continuous (fun s => matrixVandermondeContact X 0 s w) :=
    (continuous_matrixCoordinateVandermonde.comp hw).sub continuous_const
  have hc₂ : Continuous (fun s => matrixNormContact X (R m) s w) := continuous_const.sub hw.norm
  refine ⟨(closedPrefixEvent_iff _ _ w hc₁).mpr ⟨t, ht, ?_⟩, ?_⟩
  · simpa only [matrixVandermondeContact, sub_zero] using hzero
  · intro h
    obtain ⟨s, hs, hnorm⟩ := (closedPrefixEvent_iff _ _ w hc₂).mp h
    exact (not_le_of_gt (sub_pos.mpr (hn s hs))) hnorm

end ISDE.Finite
