import InverseWishart.LocalParticleMoments
import InverseWishart.LaguerreHardEdge
import Batteries.Tactic.OpenPrivate
import OV.InverseLaguerreConsistency
import ISDE.Finite.NativeInverseLaguerreBoundary

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal Topology

/-! Matching normalized finite inverse-Laguerre rows and bounded moments of
local tests in the scale-two inverse-Wishart convention. -/

namespace ISDE

open InverseWishart InverseWishart.Draft

private theorem rawWeightAtTwo (ν : ℝ) {N : ℕ} (x : Fin N → ℝ)
    (hx : ∀ i, 0 < x i) :
    OV.Ensembles.ilRawWeight 2 ν x =
      vandermonde x ^ 2 * ∏ i, inverseLaguerreWeight ν N (x i) := by
  rw [OV.Ensembles.ilRawWeight, ite_eq_left hx]
  simp_rw [inverseLaguerreWeight, OV.Ensembles.ilExponent_two]
  unfold OV.Ensembles.vandermondePower vandermonde
  simp_rw [Real.rpow_two, sq_abs]
  rw [Finset.prod_pow]
  exact mul_comm _ _

private theorem inverseLaguerreWeightAtTwo (ν : ℝ) {N : ℕ} (x : OV.Tuple N)
    (hx : ∀ i, 0 < x.x i) :
    OV.Ensembles.ilWeight 2 ν x =
      vandermonde x.x ^ 2 * ∏ i, inverseLaguerreWeight ν N (x.x i) :=
  (OV.Ensembles.ilRawWeight_tuple 2 ν x).symm.trans (rawWeightAtTwo ν x.x hx)

private theorem inverseLaguerreRow_measure_eq (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) ⟨ν, hν⟩ N :
      Measure (OV.Tuple N)).map OV.Tuple.x = inverseLaguerreEigenvalueLaw ν N := by
  classical
  let positive : Set (Fin N → ℝ) := {x | ∀ i, 0 < x i}
  let density (x : Fin N → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (vandermonde x ^ 2 * ∏ i, inverseLaguerreWeight ν N (x i))
  let raw := OV.Ensembles.ilUnnormalized 2 ν N
  let rawTarget := (volume.restrict (positiveChamber N)).withDensity density
  have hp : MeasurableSet positive := by
    simp only [positive, ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
  have hw : (fun x => ENNReal.ofReal (OV.Ensembles.ilRawWeight 2 ν x)) =
      positive.indicator density := by
    funext x
    by_cases hx : x ∈ positive
    · rw [indicator_of_mem hx, rawWeightAtTwo ν x hx]
    · have hn : ¬ ∀ i, 0 < x i := hx
      rw [indicator_of_notMem hx, OV.Ensembles.ilRawWeight, ite_eq_right hn, ENNReal.ofReal_zero]
  have hChamber : positive ∩ {x | Antitone x} = positiveChamber N := by
    ext x
    exact and_comm
  have hRaw : raw.map OV.Tuple.x = rawTarget := by
    change (OV.Ensembles.ilUnnormalized 2 ν N).map OV.Tuple.x = rawTarget
    rw [OV.Ensembles.ilUnnormalized_map_x, hw, withDensity_indicator hp,
      Measure.restrict_restrict hp, hChamber]
  have hm : raw univ = rawTarget univ := by
    rw [← hRaw, Measure.map_apply OV.Tuple.measurable_x MeasurableSet.univ, preimage_univ]
  change ((raw univ)⁻¹ • raw).map OV.Tuple.x = InverseWishart.normalize rawTarget
  rw [Measure.map_smul _ OV.Tuple.measurable_x.aemeasurable, hRaw, hm, InverseWishart.normalize]

/-- The receiving project's actual native finite row has the companion's normalized density. -/
theorem nativeInverseLaguerrePositiveRow_map_val_eq (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    (ISDE.nativeInverseLaguerrePositiveRow ⟨ν, hν⟩ N).toMeasure.map Subtype.val =
      inverseLaguerreEigenvalueLaw ν N := by
  rw [ISDE.nativeInverseLaguerrePositiveRow_map_val]
  exact inverseLaguerreRow_measure_eq ν hν N


/-- The native finite row divided by its rank has exactly the companion's
normalized finite inverse-Laguerre eigenvalue law in the hard-edge scale. -/
theorem nativeInverseLaguerrePositiveRow_map_scaled_eq (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    (nativeInverseLaguerrePositiveRow ⟨ν, hν⟩ N).toMeasure.map (fun (x : WFin N) i => x.val i / (N : ℝ)) =
      scaledFiniteEigenvalueLaw ν N := by
  let scale (x : Fin N → ℝ) (i : Fin N) := x i / (N : ℝ)
  have hscale : Measurable scale :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).div_const _
  change (nativeInverseLaguerrePositiveRow ⟨ν, hν⟩ N).toMeasure.map (scale ∘ Subtype.val) = _
  rw [← Measure.map_map hscale measurable_subtype_coe, nativeInverseLaguerrePositiveRow_map_val_eq]
  rfl

theorem isProbabilityMeasure_scaledFiniteEigenvalueLaw (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    IsProbabilityMeasure (scaledFiniteEigenvalueLaw ν N) := by
  rw [← nativeInverseLaguerrePositiveRow_map_scaled_eq ν hν N]
  have hmap : Measurable (fun (x : WFin N) (i : Fin N) => x.val i / (N : ℝ)) :=
    measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp measurable_subtype_coe).div_const _
  exact (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance

section LocalMoments

-- Reuse the finite functions and inequalities from the pinned companion proof.
open private integral_localFactorial_le sq_finiteFactorialTest_le_count tupleIndicator
  finiteFactorialTest_tupleIndicator from InverseWishart.LocalParticleMoments

/-- Uniform local square integrals of the scaled finite row tests. The
bound comes directly from the finite correlation identity and compact kernel
bounds on the row laws. -/
theorem eventually_square_integral_bound_scaledFiniteEigenvalueLaw
    (hK : InverseLaguerreKernelLimit) {ν : ℝ} (hν : -1 < ν)
    {r : ℕ} {φ : (Fin r → Positive) → ℝ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop,
      Integrable (fun x : Fin N → ℝ => (finiteFactorialTest φ x)^2)
        (scaledFiniteEigenvalueLaw ν N) ∧
      (∫ x : Fin N → ℝ, (finiteFactorialTest φ x)^2 ∂scaledFiniteEigenvalueLaw ν N) ≤ B := by
  let C : Set Positive := ⋃ i : Fin r, (fun y : Fin r → Positive => y i) '' tsupport φ
  have hC : IsCompact C := isCompact_iUnion fun i => hs.image (continuous_apply i)
  have hφC (y : Fin r → Positive) (hy : φ y ≠ 0) (i : Fin r) : y i ∈ C :=
    mem_iUnion.mpr ⟨i, mem_image_of_mem _ (subset_tsupport _ hy)⟩
  obtain ⟨A, hA⟩ := exists_norm_bound_of_compactSupport hφ hs
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA (fun _ => ⟨1, show (0 : ℝ) < 1 by norm_num⟩))
  obtain ⟨K, hK₀, hKb⟩ := scaledKernel_boundedOnCompact_of_limit hK ν hν (hC.prod hC)
  let D := ((2*r).factorial : ℝ) * K^(2*r) *
      (Measure.pi fun _ : Fin (2*r) => positiveLebesgue).real (Set.univ.pi (fun _ => C))
  let E := ((2*(2*r) : ℕ) : ℝ)^(2*r)
  let Q := (2 : ℝ)^(2*r)
  refine ⟨1 + A^2 * (E + Q * D), by
    have hD : 0 ≤ D := by dsimp [D]; positivity
    dsimp [E, Q]
    positivity, ?_⟩
  filter_upwards [hKb, eventually_gt_atTop (0 : ℕ)] with N hKN hN
  let μ := scaledFiniteEigenvalueLaw ν N
  let F := finiteFactorialTest (N := N) φ
  let G := finiteFactorialTest (N := N) (tupleIndicator (2*r) C)
  let H (x : Fin N → ℝ) := A^2 * (E + Q * G x)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_scaledFiniteEigenvalueLaw ν hν N
  obtain ⟨hI, hD⟩ := integral_localFactorial_le ν hν hN (2*r) hC
    (fun x hx y hy => hKN (x, y) ⟨hx, hy⟩)
  have hG (x) : 0 ≤ G x := by
    change 0 ≤ finiteFactorialTest _ x
    rw [finiteFactorialTest_tupleIndicator]
    positivity
  have hHp (x) : 0 ≤ H x := by
    exact mul_nonneg (sq_nonneg A) (add_nonneg (by dsimp [E]; positivity)
      (mul_nonneg (by dsimp [Q]; positivity) (hG x)))
  have hE : Integrable (fun _ : Fin N → ℝ => E) μ := integrable_const E
  have hQ : Integrable (fun x => Q * G x) μ := hI.const_mul Q
  have hH : Integrable H μ := (hE.add hQ).const_mul (A^2)
  have hb (x) : (F x)^2 ≤ H x :=
    sq_finiteFactorialTest_le_count hA₀ (fun y => by simpa only [Real.norm_eq_abs] using hA y) hφC x
  have hmf : Measurable (fun x => (F x)^2) := (measurable_finiteFactorialTest hφ.measurable).pow_const 2
  have hfI : Integrable (fun x => (F x)^2) μ :=
    hH.mono hmf.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hHp x)]
      exact hb x)
  refine ⟨hfI, ?_⟩
  calc
    _ ≤ ∫ x, H x ∂μ := integral_mono hfI hH hb
    _ = A^2 * (E + Q * ∫ x, G x ∂μ) := by
      simp only [H, integral_const_mul]
      rw [integral_add hE hQ, integral_const_mul, integral_const]
      simp
    _ ≤ A^2 * (E + Q * D) := by gcongr
    _ ≤ _ := by linarith


/-- Each finite-rank statistic has a square-integrable law, independently
of compact-uniform estimates across ranks. -/
theorem integrable_finiteFactorialTest_sq_scaledFiniteEigenvalueLaw {ν : ℝ} (hν : -1 < ν)
    {r : ℕ} {φ : (Fin r → Positive) → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (N : ℕ) : Integrable (fun x : Fin N → ℝ => (finiteFactorialTest φ x)^2)
      (scaledFiniteEigenvalueLaw ν N) := by
  let : IsProbabilityMeasure (scaledFiniteEigenvalueLaw ν N) :=
    isProbabilityMeasure_scaledFiniteEigenvalueLaw ν hν N
  obtain ⟨A, hA⟩ := exists_norm_bound_of_compactSupport hφ hs
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA (fun _ => ⟨1, show (0 : ℝ) < 1 by norm_num⟩))
  let B := (Fintype.card (Fin r ↪ Fin N) : ℝ) * A
  have hNorm (x : Fin N → ℝ) : ‖finiteFactorialTest φ x‖ ≤ B := by
    unfold finiteFactorialTest
    calc
      _ ≤ ∑ _ : Fin r ↪ Fin N, A := norm_sum_le_of_le _ fun e _ => by
        split
        · exact hA _
        · simpa only [norm_zero] using hA₀
      _ = B := by simp [B]
  apply Integrable.of_bound ((measurable_finiteFactorialTest hφ.measurable).pow_const 2).aestronglyMeasurable (B^2)
  exact ae_of_all _ fun x => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hNorm x) _

/-- The compact-test factorial statistics have a uniform second-moment
bound in the nonnegative expectation convention used by the boundary limit. -/
theorem exists_lintegral_square_bound_scaledFiniteEigenvalueLaw
    (hK : InverseLaguerreKernelLimit) {ν : ℝ} (hν : -1 < ν)
    {r : ℕ} {φ : (Fin r → Positive) → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ N : ℕ,
      (∫⁻ x : Fin N → ℝ, (ENNReal.ofReal (finiteFactorialTest φ x)) ^ 2
        ∂scaledFiniteEigenvalueLaw ν N) ≤ B := by
  let A (N : ℕ) := ∫ x : Fin N → ℝ, (finiteFactorialTest φ x)^2 ∂scaledFiniteEigenvalueLaw ν N
  obtain ⟨C, hC, hCbound⟩ := eventually_square_integral_bound_scaledFiniteEigenvalueLaw hK hν hφ hs
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hCbound
  let B := max C (∑ n ∈ Finset.range N₀, |A n|)
  have hB (N : ℕ) : A N ≤ B := by
    by_cases hN : N₀ ≤ N
    · exact ((hN₀ N hN).2 : A N ≤ C).trans (le_max_left ..)
    · have hm : N ∈ Finset.range N₀ := Finset.mem_range.mpr (lt_of_not_ge hN)
      exact (le_abs_self _).trans ((Finset.single_le_sum (fun n _ => abs_nonneg (A n)) hm).trans (le_max_right ..))
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, fun N => ?_⟩
  have hInt := integrable_finiteFactorialTest_sq_scaledFiniteEigenvalueLaw hν hφ hs N
  calc
    _ ≤ ∫⁻ x : Fin N → ℝ, ENNReal.ofReal ((finiteFactorialTest φ x)^2) ∂scaledFiniteEigenvalueLaw ν N := by
      apply lintegral_mono
      intro x
      change (ENNReal.ofReal (finiteFactorialTest φ x)) ^ 2 ≤ ENNReal.ofReal ((finiteFactorialTest φ x)^2)
      by_cases hx : 0 ≤ finiteFactorialTest φ x
      · rw [ENNReal.ofReal_pow hx]
      · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx), zero_pow (by decide : (2:ℕ) ≠ 0)]
        exact bot_le
    _ = ENNReal.ofReal (A N) :=
      (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hB N)


/-- The checked hard-edge limit supplies square integrability bounds for
the native rows evaluated at their scaled coordinates. -/
theorem exists_lintegral_square_bound_nativeInverseLaguerrePositiveRow {ν : ℝ} (hν : -1 < ν)
    {r : ℕ} {φ : (Fin r → Positive) → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ N : ℕ,
      (∫⁻ b : WFin N, (ENNReal.ofReal (finiteFactorialTest φ (fun i => b.val i / (N : ℝ)))) ^ 2
        ∂(nativeInverseLaguerrePositiveRow ⟨ν, hν⟩ N).toMeasure) ≤ B := by
  obtain ⟨B,hB,hSq⟩ := exists_lintegral_square_bound_scaledFiniteEigenvalueLaw
    (inverseLaguerreKernelLimit_of_hardEdge laguerreHardEdgeLimit) hν hφ hs
  refine ⟨B,hB,fun N => ?_⟩
  have hMeas : Measurable (fun x : Fin N → ℝ => (ENNReal.ofReal (finiteFactorialTest φ x)) ^ 2) :=
    (measurable_finiteFactorialTest hφ.measurable).ennreal_ofReal.pow_const 2
  have hScale : Measurable (fun (b : WFin N) (i : Fin N) => b.val i / (N : ℝ)) :=
    (continuous_subtype_val.comp continuous_scaleFiniteRow).measurable
  rw [← lintegral_map hMeas hScale, nativeInverseLaguerrePositiveRow_map_scaled_eq]
  exact hSq N

end LocalMoments

end ISDE
