import ISDE.Finite.HuaPickrellMatrixSpectrum
import ISDE.Finite.MatrixSpectralNoncollision
import HuaPickrell.VandermondeGenerator

/-! The logarithmic Vandermonde of the ordered matrix spectrum for
the Hua–Pickrell dynamics of (140), with its exact lower drift bound. -/

open Filter Finset
open scoped BigOperators ContDiff Matrix.Norms.L2Operator Topology

namespace ISDE.Finite

open Approximation
open MatrixBougerol.HuaPickrellInfinitesimalInvariance

variable {N : ℕ}

theorem contDiffAt_huaPickrellEigenvalue (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N) :
    ContDiffAt ℝ 2 (fun K : Hermitian N => orderedHermitianEigenvalues K i) H := by
  let e : Hermitian N ≃L[ℝ] MatrixCoordinates N :=
    (matrixCoordinates N).toLinearEquiv.toContinuousLinearEquiv
  have hComp (K : Hermitian N) : matrixCoordinateEigenvalue i (e K) =
      orderedHermitianEigenvalues K i := by
    change orderedHermitianEigenvalues ((matrixCoordinates N).symm ((matrixCoordinates N) K)) i = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hSimple : StrictAnti (fun j => matrixCoordinateEigenvalue j (e H)) := by
    change StrictAnti (fun j => orderedHermitianEigenvalues
      ((matrixCoordinates N).symm ((matrixCoordinates N) H)) j)
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hc := ((contDiffAt_matrixCoordinateEigenvalue (e H) hSimple i).of_le
    (show (2 : ℕ∞ω) ≤ ∞ by simp)).comp H e.contDiff.contDiffAt
  exact (funext hComp : matrixCoordinateEigenvalue i ∘ e = _ ) ▸ hc

theorem contDiffAt_huaPickrellSpectrum (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) :
    ContDiffAt ℝ 2 orderedHermitianEigenvalues H :=
  contDiffAt_pi.mpr fun i => contDiffAt_huaPickrellEigenvalue H hH i

private theorem fderiv_spectral_apply (H A : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N) :
    fderiv ℝ orderedHermitianEigenvalues H A i =
      fderiv ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K i) H A := by
  let p : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he := (p.hasFDerivAt.comp H
    ((contDiffAt_huaPickrellSpectrum H hH).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  change fderiv ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K i) H = _ at he
  rw [he]
  rfl

private theorem secondFDeriv_spectral_apply (H A B : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) (i : Fin N) :
    fderiv ℝ (fderiv ℝ orderedHermitianEigenvalues) H A B i =
      fderiv ℝ (fderiv ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K i)) H A B := by
  let p : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he := secondFDeriv_comp (f := p) (g := orderedHermitianEigenvalues)
    p.contDiff.contDiffAt (contDiffAt_huaPickrellSpectrum H hH) A B
  change fderiv ℝ (fderiv ℝ (fun K : Hermitian N => orderedHermitianEigenvalues K i)) H A B = _ at he
  have hp : fderiv ℝ (p : (Fin N → ℝ) → ℝ) = fun _ => p := funext fun _ => p.fderiv
  rw [he, hp, (hasFDerivAt_const p (orderedHermitianEigenvalues H)).fderiv]
  simp [p]

/-- The matrix generator on every locally smooth spectral observable has the
literal particle coefficients of (140). -/
theorem huaPickrellMatrixGenerator_comp_spectrum (s : ℂ) (f : (Fin N → ℝ) → ℝ)
    (H : Hermitian N) (hH : StrictAnti (orderedHermitianEigenvalues H))
    (hf : ContDiffAt ℝ 2 f (orderedHermitianEigenvalues H)) :
    noiseGenerator s (f ∘ orderedHermitianEigenvalues) H =
      ∑ i, (HuaPickrell.a (orderedHermitianEigenvalues H i) *
          iteratedDeriv 2 (fun t => f (Function.update (orderedHermitianEigenvalues H) i t))
            (orderedHermitianEigenvalues H i) +
        (HuaPickrell.drift s N (orderedHermitianEigenvalues H i) +
          ∑ j ∈ univ.erase i, 2 * HuaPickrell.a (orderedHermitianEigenvalues H i) /
            (orderedHermitianEigenvalues H i - orderedHermitianEigenvalues H j)) *
          deriv (fun t => f (Function.update (orderedHermitianEigenvalues H) i t))
            (orderedHermitianEigenvalues H i)) := by
  let x := orderedHermitianEigenvalues H
  let D := fderiv ℝ f x
  let D₂ := fderiv ℝ (fderiv ℝ f) x
  let A (u : MatrixDriver N) := noiseState H u
  let a := fderiv ℝ orderedHermitianEigenvalues H (driftState s H)
  let c (u : MatrixDriver N) := fderiv ℝ (fderiv ℝ orderedHermitianEigenvalues) H (A u) (A u)
  let b := a + (1 / 2 : ℝ) • ∑ u, c u
  let z (u : MatrixDriver N) := fderiv ℝ orderedHermitianEigenvalues H (A u)
  have hE := contDiffAt_huaPickrellSpectrum H hH
  have hb (i : Fin N) : b i =
      HuaPickrell.drift s N (x i) + ∑ j ∈ univ.erase i, 2 * HuaPickrell.a (x i) / (x i - x j) := by
    simp only [b, a, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      fderiv_spectral_apply H _ hH, secondFDeriv_spectral_apply H _ _ hH]
    exact huaPickrell_spectralGenerator s H hH i
  have hCov (i j : Fin N) :
      (∑ u, z u i * z u j) = if i = j then 2 * HuaPickrell.a (x i) else 0 := by
    simp only [z, fderiv_spectral_apply H _ hH]
    exact huaPickrell_spectralNoise_covariance H hH i j
  have hGen : noiseGenerator s (f ∘ orderedHermitianEigenvalues) H =
      D b + (1 / 2 : ℝ) * ∑ u, D₂ (z u) (z u) := by
    unfold noiseGenerator
    rw [((hf.differentiableAt (by norm_num)).hasFDerivAt.comp H
      (hE.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    simp_rw [secondFDeriv_comp hf hE]
    simp only [D, D₂, b, a, c, z, x, A, ContinuousLinearMap.comp_apply,
      map_add, map_smul, map_sum, smul_eq_mul, Finset.sum_add_distrib]
    ring
  rw [hGen, hessian_sum_diagonal_covariance D₂ z (fun i => 2 * HuaPickrell.a (x i)) hCov,
    clm_apply_eq_coordinate_sum D b, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change b i * fderiv ℝ f x (Pi.single i 1) + (1 / 2 : ℝ) *
    ((2 * HuaPickrell.a (x i)) * fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1)) =
    HuaPickrell.a (x i) * iteratedDeriv 2 (fun t => f (Function.update x i t)) (x i) +
      (HuaPickrell.drift s N (x i) + ∑ j ∈ univ.erase i, 2 * HuaPickrell.a (x i) / (x i - x j)) *
        deriv (fun t => f (Function.update x i t)) (x i)
  rw [coordinate_deriv_eq_fderiv f x i hf, coordinate_deriv_two_eq_secondFDeriv f x i hf, hb]
  ring

private noncomputable def vandermondeSign (N : ℕ) : ℝ :=
  ∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, (-1 : ℝ)

private theorem descendingVandermonde_eq_signed_huaPickrell (x : Fin N → ℝ) :
    descendingVandermonde x = vandermondeSign N * HuaPickrell.vandermonde x := by
  rw [descendingVandermonde_eq_product]
  unfold vandermondeSign HuaPickrell.vandermonde
  have h (i : Fin N) : univ.filter (i < ·) = Ioi i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_Ioi]
  simp_rw [h, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  ring

private theorem huaPickrell_generator_descendingVandermonde (s : ℂ) (x : Fin N → ℝ) :
    (∑ i, HuaPickrell.generator s N (fun t => descendingVandermonde (Function.update x i t)) (x i)) =
      HuaPickrell.eigenvalue s N * descendingVandermonde x := by
  have hScale (i : Fin N) :
      HuaPickrell.generator s N (fun t => descendingVandermonde (Function.update x i t)) (x i) =
        vandermondeSign N * HuaPickrell.generator s N
          (fun t => HuaPickrell.vandermonde (Function.update x i t)) (x i) := by
    simp_rw [descendingVandermonde_eq_signed_huaPickrell]
    unfold HuaPickrell.generator
    simp only [deriv_const_mul_field']
    ring
  rw [descendingVandermonde_eq_signed_huaPickrell]
  simp_rw [hScale]
  rw [← Finset.mul_sum, HuaPickrell.generator_vandermonde]
  ring

/-- The simple-spectrum barrier on the original Hermitian state space. -/
noncomputable def huaPickrellMatrixLogVandermonde (H : Hermitian N) : ℝ :=
  Real.log (descendingVandermonde (orderedHermitianEigenvalues H))

theorem contDiffAt_huaPickrellMatrixLogVandermonde (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) :
    ContDiffAt ℝ 2 huaPickrellMatrixLogVandermonde H := by
  have hU : IsOpen {x : Fin N → ℝ | 0 < descendingVandermonde x} :=
    isOpen_lt continuous_const contDiff_descendingVandermonde.continuous
  have hf : ContDiffAt ℝ 2 (Real.log ∘ descendingVandermonde) (orderedHermitianEigenvalues H) :=
    ((contDiffOn_log_descendingVandermonde N).contDiffAt
      (hU.mem_nhds (descendingVandermonde_pos hH))).of_le (by simp)
  exact hf.comp H (contDiffAt_huaPickrellSpectrum H hH)

theorem huaPickrellMatrixLogVandermonde_generator (s : ℂ) (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) :
    let x := orderedHermitianEigenvalues H
    noiseGenerator s huaPickrellMatrixLogVandermonde H = HuaPickrell.eigenvalue s N +
      ∑ i, HuaPickrell.a (x i) * (∑ j ∈ univ.erase i, (x i - x j)⁻¹)^2 := by
  let x := orderedHermitianEigenvalues H
  let S (i : Fin N) := ∑ j ∈ univ.erase i, (x i - x j)⁻¹
  have hU : IsOpen {x : Fin N → ℝ | 0 < descendingVandermonde x} :=
    isOpen_lt continuous_const contDiff_descendingVandermonde.continuous
  have hf : ContDiffAt ℝ 2 (Real.log ∘ descendingVandermonde) x :=
    ((contDiffOn_log_descendingVandermonde N).contDiffAt
      (hU.mem_nhds (descendingVandermonde_pos hH))).of_le (by simp)
  have hΔ := (descendingVandermonde_pos hH).ne'
  change noiseGenerator s ((Real.log ∘ descendingVandermonde) ∘ orderedHermitianEigenvalues) H =
    HuaPickrell.eigenvalue s N + ∑ i, HuaPickrell.a (x i) * (S i)^2
  rw [huaPickrellMatrixGenerator_comp_spectrum s _ H hH hf]
  calc
    _ = ∑ i, (HuaPickrell.generator s N
      (fun t => descendingVandermonde (Function.update x i t)) (x i) / descendingVandermonde x +
        HuaPickrell.a (x i) * (S i)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply]
      rw [deriv_log_descendingVandermonde_coordinate x hH i,
        iteratedDeriv_two_log_descendingVandermonde_coordinate x hH i,
        HuaPickrell.generator, deriv_descendingVandermonde_coordinate x hH.injective i]
      simp only [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_zero]
      simp only [div_eq_mul_inv, ← Finset.mul_sum, S, x]
      field_simp [hΔ]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, huaPickrell_generator_descendingVandermonde,
        mul_div_cancel_right₀ _ hΔ]

theorem huaPickrellMatrixLogVandermonde_generator_lower (s : ℂ) (H : Hermitian N)
    (hH : StrictAnti (orderedHermitianEigenvalues H)) :
    HuaPickrell.eigenvalue s N ≤ noiseGenerator s huaPickrellMatrixLogVandermonde H := by
  rw [huaPickrellMatrixLogVandermonde_generator s H hH]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (by unfold HuaPickrell.a; positivity) (sq_nonneg _))

end ISDE.Finite
