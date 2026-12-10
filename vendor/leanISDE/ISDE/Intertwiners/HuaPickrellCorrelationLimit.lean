import ISDE.HuaPickrellBesselAnalysis
import ISDE.HuaPickrellFactorialMeasure
import ISDE.Intertwiners.HuaPickrellFiniteCorrelations
import ISDE.Intertwiners.HuaPickrellEquilibriumLimits
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Instances.Matrix

/-! The sign conjugation in the proof of Borodin–Olshanski, Theorem 2.1,
preserves the finite correlation determinants. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ISDE

open OrbitalBeta.Draft

/-- Scaling an eigenvalue by one over the rank contributes one factor of
the rank to the integral kernel with respect to Lebesgue measure. -/
noncomputable def huaPickrellRescaledKernel (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * huaPickrellFiniteKernel s (n + 1) hs
    (((n + 1 : ℕ) : ℝ) * p.1) (((n + 1 : ℕ) : ℝ) * p.2)

/-- The finite kernel after the signed diagonal conjugation used in
Borodin–Olshanski, Theorem 2.1. -/
noncomputable def huaPickrellGaugedKernel (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (Real.sign p.1 * Real.sign p.2)^(n+1) * huaPickrellRescaledKernel s hs n p

/-- The local analytic limit from Borodin–Olshanski, Theorem 2.1 and
Qiu, equation (58), for real parameters. -/
def HuaPickrellKernelLimit (s : ℝ) (hs : (-1 / 2 : ℝ) < s) : Prop :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ huaPickrellPointSpace →
    TendstoUniformlyOn (huaPickrellGaugedKernel s hs)
      (fun p => huaPickrellBesselKernel s p.1 p.2) atTop (K ×ˢ K)

noncomputable def huaPickrellRescaledCorrelation {k : ℕ}
    (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (n : ℕ) (y : Fin k → ℝ) : ℝ :=
  (Matrix.of fun i j => huaPickrellRescaledKernel s hs n (y i, y j)).det

theorem continuous_huaPickrellRescaledKernel (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (n : ℕ) :
    Continuous (huaPickrellRescaledKernel s hs n) := by
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let d : ℝ × ℝ → ℝ × ℝ := fun p => (N * p.1, N * p.2)
  let f : ℝ × ℝ → ℝ := fun p => huaPickrellFiniteKernel s (n+1) hs p.1 p.2
  have hscale : Continuous d :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have hK : Continuous f := continuous_huaPickrellFiniteKernel s (n+1) hs
  have hc : Continuous (f ∘ d) := hK.comp hscale
  change Continuous ((fun _ : ℝ × ℝ => N) * (f ∘ d))
  exact continuous_const.mul hc

theorem huaPickrellRescaledCorrelation_eq {k : ℕ} (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (n : ℕ) (y : Fin k → ℝ) :
    huaPickrellRescaledCorrelation s hs n y =
      (((n + 1 : ℕ) : ℝ)^k) * huaPickrellFiniteCorrelationDensity s (n + 1) hs
        (fun j => ((n + 1 : ℕ) : ℝ) * y j) := by
  rw [huaPickrellRescaledCorrelation, huaPickrellFiniteCorrelationDensity]
  change (((n + 1 : ℕ) : ℝ) • Matrix.of (fun i j =>
    huaPickrellFiniteKernel s (n + 1) hs (((n + 1 : ℕ) : ℝ) * y i)
      (((n + 1 : ℕ) : ℝ) * y j))).det = _
  rw [Matrix.det_smul, Fintype.card_fin]

private theorem huaPickrellSign_sq {z : ℝ} (hz : z ≠ 0) : Real.sign z ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero z hz with h | h <;> norm_num [h]

/-- The finite sign conjugation preserves all correlation determinants. -/
theorem det_huaPickrellGaugedKernel {k : ℕ} (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (n : ℕ) {y : Fin k → ℝ} (hy : ∀ i, y i ≠ 0) :
    (Matrix.of fun i j => huaPickrellGaugedKernel s hs n (y i, y j)).det =
      huaPickrellRescaledCorrelation s hs n y := by
  let A : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j => huaPickrellRescaledKernel s hs n (y i, y j)
  let v (i : Fin k) := Real.sign (y i) ^ (n+1)
  have hv (i : Fin k) : v i * v i = 1 := by
    rw [← pow_two]
    change (Real.sign (y i)^(n+1))^2 = 1
    rw [← pow_mul, mul_comm (n+1), pow_mul, huaPickrellSign_sq (hy i), one_pow]
  have hA : (Matrix.of fun i j => huaPickrellGaugedKernel s hs n (y i, y j)) =
      Matrix.diagonal v * A * Matrix.diagonal v := by
    ext i j
    simp only [huaPickrellGaugedKernel, Matrix.of_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, A, v, mul_pow]
    ring
  rw [hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  change (∏ i, v i) * A.det * (∏ i, v i) = A.det
  have hp : (∏ i, v i) * (∏ i, v i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp only [hv, Finset.prod_const_one]
  rw [mul_right_comm, hp, one_mul]

/-- Pointwise convergence of every fixed factorial correlation at
punctured arguments. -/
theorem tendsto_huaPickrellRescaledCorrelation {s : ℝ} {hs : (-1 / 2 : ℝ) < s}
    (hK : HuaPickrellKernelLimit s hs) {k : ℕ} {y : Fin k → ℝ} (hy : ∀ i, y i ≠ 0) :
    Tendsto (fun n => huaPickrellRescaledCorrelation s hs n y) atTop
      (𝓝 (huaPickrellCorrelation s y)) := by
  let K : Set ℝ := range y
  have hKc : IsCompact K := (finite_range y).isCompact
  have hKs : K ⊆ huaPickrellPointSpace := by rintro z ⟨j, rfl⟩; exact hy j
  have hM : Tendsto (fun n => Matrix.of fun i j => huaPickrellGaugedKernel s hs n (y i, y j))
      atTop (𝓝 (Matrix.of fun i j => huaPickrellBesselKernel s (y i) (y j))) := by
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (hK K hKc hKs).tendsto_at ⟨mem_range_self _, mem_range_self _⟩
  exact (continuous_id.matrix_det.tendsto _ |>.comp hM).congr
    (fun n => det_huaPickrellGaugedKernel s hs n hy)

theorem huaPickrellCorrelation_nonneg_of_kernelLimit {s : ℝ} {hs : (-1 / 2 : ℝ) < s}
    (hK : HuaPickrellKernelLimit s hs) {k : ℕ} {y : Fin k → ℝ} (hy : ∀ i, y i ≠ 0) :
    0 ≤ huaPickrellCorrelation s y := by
  apply ge_of_tendsto' (tendsto_huaPickrellRescaledCorrelation hK hy)
  intro n
  rw [huaPickrellRescaledCorrelation_eq]
  exact mul_nonneg (by positivity) (huaPickrellFiniteCorrelationDensity_nonneg s (n+1) hs _)

private theorem abs_huaPickrellGaugedKernel_eq (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (n : ℕ) {p : ℝ × ℝ} (hp : p.1 ≠ 0) (hq : p.2 ≠ 0) :
    |huaPickrellGaugedKernel s hs n p| = |huaPickrellRescaledKernel s hs n p| := by
  have hsign {z : ℝ} (hz : z ≠ 0) : |Real.sign z| = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero z hz with h | h <;> simp [h]
  simp [huaPickrellGaugedKernel, abs_mul, abs_pow, hsign hp, hsign hq]

/-- Locally uniform convergence bounds all the finite kernels on each
compact subset of the punctured square. -/
theorem exists_bound_huaPickrellRescaledKernel {s : ℝ} {hs : (-1 / 2 : ℝ) < s}
    (hlim : HuaPickrellKernelLimit s hs) {K : Set ℝ} (hK : IsCompact K)
    (hpunct : K ⊆ huaPickrellPointSpace) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n p, p ∈ K ×ˢ K → |huaPickrellRescaledKernel s hs n p| ≤ M := by
  have hC : ContinuousOn (fun p : ℝ × ℝ => |huaPickrellBesselKernel s p.1 p.2|) (K ×ˢ K) := by
    apply ContinuousOn.abs
    exact (continuousOn_huaPickrellBesselKernel s).mono fun _ hp =>
      ⟨hpunct hp.1, hpunct hp.2⟩
  obtain ⟨L, hL⟩ := (hK.prod hK).bddAbove_image hC
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
    (hlim K hK hpunct)) 1 zero_lt_one)
  have hearly (n : ℕ) : ∃ H : ℝ, 0 ≤ H ∧ ∀ p ∈ K ×ˢ K,
      |huaPickrellRescaledKernel s hs n p| ≤ H := by
    obtain ⟨H, hH⟩ := (hK.prod hK).bddAbove_image
      (continuous_huaPickrellRescaledKernel s hs n).abs.continuousOn
    exact ⟨max H 0, le_max_right _ _, fun p hp =>
      (hH (mem_image_of_mem _ hp)).trans (le_max_left _ _)⟩
  choose H hH hHbound using hearly
  refine ⟨max (L+1) 0 + ∑ n ∈ Finset.range m, H n,
    add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun n _ => hH n), ?_⟩
  intro n p hp
  by_cases hn : n < m
  · calc
      _ ≤ H n := hHbound n p hp
      _ ≤ ∑ j ∈ Finset.range m, H j := Finset.single_le_sum (fun j _ => hH j) (Finset.mem_range.mpr hn)
      _ ≤ _ := le_add_of_nonneg_left (le_max_right _ _)
  · have hdist := hm n (Nat.le_of_not_gt hn) p hp
    have habs : |huaPickrellGaugedKernel s hs n p - huaPickrellBesselKernel s p.1 p.2| < 1 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hdist
    have hbound := hL (mem_image_of_mem _ hp)
    calc
      _ = |huaPickrellGaugedKernel s hs n p| :=
        (abs_huaPickrellGaugedKernel_eq s hs n (hpunct hp.1) (hpunct hp.2)).symm
      _ ≤ |huaPickrellBesselKernel s p.1 p.2| +
          |huaPickrellGaugedKernel s hs n p - huaPickrellBesselKernel s p.1 p.2| := by
        nth_rw 1 [show huaPickrellGaugedKernel s hs n p = huaPickrellBesselKernel s p.1 p.2 +
          (huaPickrellGaugedKernel s hs n p - huaPickrellBesselKernel s p.1 p.2) by ring]
        exact abs_add_le _ _
      _ ≤ L + 1 := add_le_add hbound habs.le
      _ ≤ _ := (le_max_left _ _).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hH j))

private theorem abs_det_le_factorial_mul_pow {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {M : ℝ} (hA : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ (k.factorial : ℝ) * M ^ k := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin k), |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin k), M^k := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _ : Fin k, M :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hA (σ i) i)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

theorem continuous_huaPickrellRescaledCorrelation {k : ℕ} (s : ℝ)
    (hs : (-1 / 2 : ℝ) < s) (n : ℕ) :
    Continuous (huaPickrellRescaledCorrelation (k := k) s hs n) :=
  (continuous_matrix fun i j => (continuous_huaPickrellRescaledKernel s hs n).comp
    ((continuous_apply i).prodMk (continuous_apply j))).matrix_det

/-- All finite correlation tests, in the paper's rank normalization. -/
def HuaPickrellFiniteFactorialTests (s : ℝ) (hs : (-1 / 2 : ℝ) < s) : Prop :=
  ∀ (n k : ℕ) (f : (Fin k → ℝ) → ℝ≥0∞), Measurable f →
    (∫⁻ b, huaPickrellFactorialStatistic f (embedOrbitalRow n b)
      ∂(huaPickrellSignedRow (s : ℂ) (by simpa only [Complex.ofReal_re] using hs) n :
        Measure (Row (n + 1)))) =
      ∫⁻ y, f y * ENNReal.ofReal (huaPickrellRescaledCorrelation s hs n y)
        ∂volume.restrict {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}

/-- The arbitrary finite factorial tests transport to the normalized ranks
using the Lebesgue Jacobian, including for tests on both signed halves. -/
theorem huaPickrellFiniteFactorialTests (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    HuaPickrellFiniteFactorialTests s hs := by
  intro n k f hf
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  let P : Set (Fin k → ℝ) := {y | ∀ j, y j ∈ huaPickrellPointSpace}
  have hP : MeasurableSet P := measurableSet_huaPickrellBox measurableSet_huaPickrellPointSpace
  let d : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := N • LinearMap.id
  have hd : Measurable d := d.continuous_on_pi.measurable
  have hdet : LinearMap.det d = N^k := by
    simp [d, Module.finrank_fintype_fun_eq_card]
  have hmap : (volume : Measure (Fin k → ℝ)).map d = ENNReal.ofReal (N^k)⁻¹ • volume := by
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hdet]; positivity), hdet,
      abs_of_nonneg (by positivity)]
  let Q : ℝ≥0∞ := ENNReal.ofReal (N^k)
  have hQ : Q ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hN _)).ne'
  have hQ' : Q ≠ ∞ := ENNReal.ofReal_ne_top
  let F : (Fin k → ℝ) → ℝ≥0∞ := fun y =>
    P.indicator f (fun i => y i / N)
  have hF : Measurable F := (hf.indicator hP).comp
    (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).div_const _)
  let ρ := huaPickrellFiniteCorrelationDensity (k := k) s (n+1) hs
  let J : (Fin k → ℝ) → ℝ≥0∞ := fun y => F y * ENNReal.ofReal (ρ y)
  have hJ : Measurable J := hF.mul
    (continuous_huaPickrellFiniteCorrelationDensity s (n+1) hs k).measurable.ennreal_ofReal
  have hEq (y : Fin k → ℝ) : (fun i => (d y) i / N) = y := by
    funext i
    change N * y i / N = y i
    rw [mul_comm, mul_div_cancel_right₀ _ hN.ne']
  have hjac : (∫⁻ y, J y ∂(volume : Measure (Fin k → ℝ))) =
      Q * ∫⁻ y, J (d y) ∂(volume : Measure (Fin k → ℝ)) := by
    rw [← lintegral_map hJ hd, hmap, lintegral_smul_measure]
    change _ = Q * (ENNReal.ofReal (N^k)⁻¹ * ∫⁻ y, J y)
    rw [
      ENNReal.ofReal_inv_of_pos (pow_pos hN _), ← mul_assoc, ENNReal.mul_inv_cancel hQ hQ', one_mul]
  simp_rw [huaPickrellFactorialStatistic_embedOrbitalRow]
  change (∫⁻ b : Row (n+1), ∑ e : Fin k ↪ Fin (n+1), F (fun i => b.val (e i))
      ∂huaPickrellSignedRowMeasure (s : ℂ) (n+1) (by simpa only [Complex.ofReal_re] using hs)) =
    ∫⁻ y, f y * ENNReal.ofReal (huaPickrellRescaledCorrelation s hs n y) ∂volume.restrict P
  rw [lintegral_huaPickrellSignedRow_factorial_tuple s (n+1) hs k F hF]
  change (∫⁻ y, J y) = _
  have hJd : Measurable (fun y => J (d y)) := hJ.comp hd
  rw [hjac, ← lintegral_const_mul _ hJd, ← lintegral_indicator hP]
  apply lintegral_congr
  intro y
  change Q * (P.indicator f (fun i => (d y) i / N) * ENNReal.ofReal (ρ (d y))) = _
  rw [hEq]
  by_cases hy : y ∈ P
  · rw [indicator_of_mem hy, indicator_of_mem hy, huaPickrellRescaledCorrelation_eq,
      ENNReal.ofReal_mul (pow_nonneg hN.le _)]
    change Q * (f y * ENNReal.ofReal (ρ (d y))) =
      f y * (Q * ENNReal.ofReal (ρ (d y)))
    ac_rfl
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul, mul_zero]

private theorem volume_huaPickrellBox_ne_top {k : ℕ} {K : Set ℝ} (hK : IsCompact K) :
    volume {y : Fin k → ℝ | ∀ j, y j ∈ K} ≠ ∞ := by
  apply IsCompact.measure_ne_top
  rw [show {y : Fin k → ℝ | ∀ j, y j ∈ K} = Set.univ.pi (fun _ : Fin k => K) by ext y; simp]
  exact isCompact_univ_pi (fun _ : Fin k => hK)

private theorem box_expectation_le
    {s : ℝ} {hs : (-1 / 2 : ℝ) < s} (hFinite : HuaPickrellFiniteFactorialTests s hs)
    {K : Set ℝ} (hK : IsCompact K) {M : ℝ}
    (hBound : ∀ n p, p ∈ K ×ˢ K → |huaPickrellRescaledKernel s hs n p| ≤ M)
    (k n : ℕ) :
    (∫⁻ b, huaPickrellFactorialStatistic (k := k) (huaPickrellBoxTest K) (embedOrbitalRow n b)
      ∂(huaPickrellSignedRow (s : ℂ) (by simpa only [Complex.ofReal_re] using hs) n :
        Measure (Row (n + 1)))) ≤
      ENNReal.ofReal ((k.factorial : ℝ) * M^k) * volume {y : Fin k → ℝ | ∀ j, y j ∈ K} := by
  rw [hFinite n k _ (measurable_huaPickrellBoxTest hK.measurableSet)]
  let A : Set (Fin k → ℝ) := {y | ∀ j, y j ∈ K}
  have hA : MeasurableSet A := measurableSet_huaPickrellBox hK.measurableSet
  let v := volume.restrict {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}
  let R := ENNReal.ofReal ((k.factorial : ℝ) * M^k)
  change (∫⁻ y, A.indicator (fun _ => 1) y *
    ENNReal.ofReal (huaPickrellRescaledCorrelation s hs n y) ∂v) ≤ R * volume A
  calc
    _ ≤ ∫⁻ y, A.indicator (fun _ => R) y ∂v := by
      apply lintegral_mono
      intro y
      change A.indicator (fun _ => 1) y * ENNReal.ofReal
        (huaPickrellRescaledCorrelation s hs n y) ≤ A.indicator (fun _ => R) y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy, indicator_of_mem hy, one_mul]
        apply ENNReal.ofReal_mono
        apply (le_abs_self _).trans
        exact abs_det_le_factorial_mul_pow _ (fun i j => hBound n (y i, y j) ⟨hy i, hy j⟩)
      · simp only [indicator_of_notMem hy, zero_mul, le_refl]
    _ = R * v A := lintegral_indicator_const hA R
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- The finite corner laws identify every local continuous factorial test
in the boundary law, assuming the finite correlation formula and local
uniform kernel asymptotics. -/
theorem huaPickrellBoundaryEquilibrium_factorial_of_kernelLimit
    {s : ℝ} {hs : (-1 / 2 : ℝ) < s}
    (hFinite : HuaPickrellFiniteFactorialTests s hs) (hLimit : HuaPickrellKernelLimit s hs)
    {k : ℕ} {K : Set ℝ} (hK : IsCompact K) (hpunct : K ⊆ huaPickrellPointSpace)
    (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Continuous f) {C : ℝ≥0∞} (hC₀ : C ≠ ∞)
    (hC : ∀ y, f y ≤ C) (hsupport : ∀ y, (∃ j, y j ∉ K) → f y = 0) :
    (∫⁻ ω, huaPickrellFactorialStatistic f ω ∂(huaPickrellBoundaryEquilibrium (s : ℂ)
        (by simpa only [Complex.ofReal_re] using hs) : Measure Omega)) =
      ∫⁻ y, f y * ENNReal.ofReal (huaPickrellCorrelation s y)
        ∂volume.restrict {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace} := by
  obtain ⟨M, _, hBound⟩ := exists_bound_huaPickrellRescaledKernel hLimit hK hpunct
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > 0, ∀ x ∈ K, ε ≤ |x| := by
    by_cases hne : K.Nonempty
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne continuous_abs.continuousOn
      exact ⟨|x|, abs_pos.mpr (hpunct hx), fun y hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩
  have hzero : ∃ ε > 0, ∀ y, (∃ j, |y j| < ε) → f y = 0 :=
    ⟨ε, hε, fun y ⟨j, hj⟩ => hsupport y ⟨j, fun h => hj.not_ge (hεK _ h)⟩⟩
  let d := 2*k
  let A : Set (Fin d → ℝ) := {y | ∀ j, y j ∈ K}
  let D := ENNReal.ofReal ((d.factorial : ℝ) * M^d) * volume A
  have hD : D ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_huaPickrellBox_ne_top hK)
  let R : ℝ≥0∞ := ((2*d : ℕ) : ℝ≥0∞)^d
  let B := C^2 * (R + (2 : ℝ≥0∞)^d * D)
  have hB : B ≠ ∞ := by
    dsimp only [B, R]
    finiteness
  have hRow (n : ℕ) : (∫⁻ b, (huaPickrellFactorialStatistic f (embedOrbitalRow n b))^2
      ∂(huaPickrellSignedRow (s : ℂ) (by simpa only [Complex.ofReal_re] using hs) n :
        Measure (Row (n + 1)))) ≤ B := by
    let μ := (huaPickrellSignedRow (s : ℂ) (by simpa only [Complex.ofReal_re] using hs) n :
      Measure (Row (n + 1)))
    let g := fun b => huaPickrellFactorialStatistic (k := d) (huaPickrellBoxTest K) (embedOrbitalRow n b)
    have hg : Measurable g :=
      (measurable_huaPickrellFactorialStatistic (measurable_huaPickrellBoxTest hK.measurableSet)).comp
        (continuous_embedOrbitalRow n).measurable
    calc
      _ ≤ ∫⁻ b, C^2 * (R + (2 : ℝ≥0∞)^d * g b) ∂μ :=
        lintegral_mono fun b => huaPickrellFactorialStatistic_sq_le_box hpunct f hC hsupport n b
      _ = C^2 * (R + (2 : ℝ≥0∞)^d * ∫⁻ b, g b ∂μ) := by
        have hmeas : Measurable (fun b => R + (2 : ℝ≥0∞)^d * g b) :=
          measurable_const.add (measurable_const.mul hg)
        rw [lintegral_const_mul _ hmeas,
          lintegral_add_left (f := fun _ : Row (n+1) => R) measurable_const (fun b => (2 : ℝ≥0∞)^d * g b),
          lintegral_const_mul _ hg, lintegral_const]
        simp only [measure_univ, mul_one]
      _ ≤ B := by unfold B; gcongr; exact box_expectation_le hFinite hK hBound d n
  have hleft := tendsto_huaPickrellBoundaryEquilibrium_factorial (s : ℂ)
    (by simpa only [Complex.ofReal_re] using hs) f hf hzero hB hRow
  simp_rw [hFinite _ _ f hf.measurable] at hleft
  let v := volume.restrict {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}
  let A' : Set (Fin k → ℝ) := {y | ∀ j, y j ∈ K}
  let U := C * ENNReal.ofReal ((k.factorial : ℝ) * M^k)
  have hA' : MeasurableSet A' := measurableSet_huaPickrellBox hK.measurableSet
  have hright : Tendsto (fun n => ∫⁻ y, f y * ENNReal.ofReal
      (huaPickrellRescaledCorrelation s hs n y) ∂v) atTop
      (𝓝 (∫⁻ y, f y * ENNReal.ofReal (huaPickrellCorrelation s y) ∂v)) := by
    refine tendsto_lintegral_of_dominated_convergence (A'.indicator fun _ => U)
      (fun n => hf.measurable.mul (continuous_huaPickrellRescaledCorrelation s hs n).measurable.ennreal_ofReal)
      (fun n => ae_of_all _ fun y => ?_) ?_ ?_
    · change f y * ENNReal.ofReal (huaPickrellRescaledCorrelation s hs n y) ≤
        A'.indicator (fun _ => U) y
      by_cases hy : y ∈ A'
      · rw [indicator_of_mem hy]
        apply mul_le_mul' (hC y)
        apply ENNReal.ofReal_mono
        exact (le_abs_self _).trans (abs_det_le_factorial_mul_pow _
          (fun i j => hBound n (y i, y j) ⟨hy i, hy j⟩))
      · rw [hsupport y (not_forall.mp (show ¬ ∀ j, y j ∈ K from hy)), zero_mul]
        exact bot_le
    · rw [lintegral_indicator_const hA']
      apply ENNReal.mul_ne_top
      · exact ENNReal.mul_ne_top hC₀ ENNReal.ofReal_ne_top
      · exact ne_top_of_le_ne_top (volume_huaPickrellBox_ne_top hK) (Measure.restrict_le_self _)
    · filter_upwards [ae_restrict_mem (measurableSet_huaPickrellBox measurableSet_huaPickrellPointSpace :
          MeasurableSet {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace})] with y hy
      have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_huaPickrellRescaledCorrelation hLimit (y := y) hy)
      exact ENNReal.Tendsto.const_mul ht (Or.inr ((hC y).trans_lt hC₀.lt_top).ne)
  exact tendsto_nhds_unique hleft hright

/-- The determinant formula on the actual boundary law is reduced to the
pointwise analytic ingredients of the signed compact kernel limit. -/
theorem huaPickrellBoundaryEquilibrium_isDeterminantal_of_kernelLimit
    {s : ℝ} {hs : (-1 / 2 : ℝ) < s} (hLimit : HuaPickrellKernelLimit s hs) :
    IsHuaPickrellDeterminantal s (huaPickrellBoundaryEquilibrium (s : ℂ)
      (by simpa only [Complex.ofReal_re] using hs) : Measure Omega) := by
  apply isHuaPickrellDeterminantal_of_localContinuousTests
  · intro k K hK hpunct f hf C hC₀ hC hsupport
    exact huaPickrellBoundaryEquilibrium_factorial_of_kernelLimit
      (huaPickrellFiniteFactorialTests s hs) hLimit hK hpunct f hf hC₀ hC hsupport
  · intro k
    filter_upwards [ae_restrict_mem (measurableSet_huaPickrellBox measurableSet_huaPickrellPointSpace :
        MeasurableSet {y : Fin (k+1) → ℝ | ∀ j, y j ∈ huaPickrellPointSpace})] with y hy
    exact huaPickrellCorrelation_nonneg_of_kernelLimit hLimit hy

end ISDE
