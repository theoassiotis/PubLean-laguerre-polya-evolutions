module

public import LaguerreEvolution.Internal.OneSidedCubeBarrier
public import LaguerreEvolution.Internal.CompactVectorBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Literal smooth scalar tests for endpoint-cluster occupation estimates.
The exponential test is bounded on the nonnegative half-line, which is the
range of a cluster sum in the Jacobi cube. No stochastic equation is assumed. -/

@[expose] public section

open Set Filter
open scoped NNReal Topology

namespace LaguerreGeneral.Internal

/-- A globally smooth test with small values on nonnegative cluster sums. -/
noncomputable def endpointOccupationPsi (ε s : ℝ) : ℝ :=
  ε * (1 - Real.exp (-s / ε))

lemma endpointOccupationPsi_contDiff (ε : ℝ) :
    ContDiff ℝ 2 (endpointOccupationPsi ε) := by
  unfold endpointOccupationPsi
  fun_prop

lemma endpointOccupationPsi_hasDerivAt (ε : ℝ) (hε : ε ≠ 0) (s : ℝ) :
    HasDerivAt (endpointOccupationPsi ε) (Real.exp (-s / ε)) s := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x / ε))
      (Real.exp (-s / ε) * (-1 / ε)) s := by
    simpa only [Pi.neg_apply, id_eq] using ((hasDerivAt_id s).neg.div_const ε).exp
  convert (he.const_sub 1).const_mul ε using 1
  · rfl
  · field_simp [hε]


lemma endpointOccupationPsi_deriv (ε : ℝ) (hε : ε ≠ 0) (s : ℝ) :
    deriv (endpointOccupationPsi ε) s = Real.exp (-s / ε) :=
  (endpointOccupationPsi_hasDerivAt ε hε s).deriv

lemma endpointOccupationPsi_deriv_hasDerivAt (ε : ℝ) (hε : ε ≠ 0) (s : ℝ) :
    HasDerivAt (deriv (endpointOccupationPsi ε))
      (-(1 / ε) * Real.exp (-s / ε)) s := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x / ε))
      (Real.exp (-s / ε) * (-1 / ε)) s := by
    simpa only [Pi.neg_apply, id_eq] using ((hasDerivAt_id s).neg.div_const ε).exp
  have hh : deriv (endpointOccupationPsi ε) = fun x => Real.exp (-x / ε) := by
    funext x
    exact endpointOccupationPsi_deriv ε hε x
  rw [hh]
  convert he using 1
  ring

lemma endpointOccupationPsi_iteratedDeriv_two (ε : ℝ) (hε : ε ≠ 0) (s : ℝ) :
    iteratedDeriv 2 (endpointOccupationPsi ε) s =
      -(1 / ε) * Real.exp (-s / ε) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (endpointOccupationPsi_deriv_hasDerivAt ε hε s).deriv

lemma endpointOccupationPsi_bounds (ε : ℝ) (hε : 0 < ε) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ endpointOccupationPsi ε s ∧ endpointOccupationPsi ε s ≤ ε := by
  have he0 := (Real.exp_pos (-s / ε)).le
  have he1 : Real.exp (-s / ε) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hε.le)
  unfold endpointOccupationPsi
  constructor
  · exact mul_nonneg hε.le (sub_nonneg.mpr he1)
  · nlinarith only [mul_nonneg hε.le he0]

lemma endpointOccupationPsi_deriv_bounds (ε : ℝ) (hε : 0 < ε) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ deriv (endpointOccupationPsi ε) s ∧ deriv (endpointOccupationPsi ε) s ≤ 1 := by
  rw [endpointOccupationPsi_deriv ε hε.ne']
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hε.le)⟩

lemma endpointOccupationPsi_at_zero (ε : ℝ) : endpointOccupationPsi ε 0 = 0 := by
  simp [endpointOccupationPsi]

lemma endpointOccupationPsi_deriv_at_zero (ε : ℝ) (hε : ε ≠ 0) :
    deriv (endpointOccupationPsi ε) 0 = 1 := by
  simp [endpointOccupationPsi_deriv ε hε]

lemma endpointOccupationPsi_curvature_bound (ε : ℝ) (hε : 0 < ε)
    (s : ℝ) (hs : 0 ≤ s) :
    |s * iteratedDeriv 2 (endpointOccupationPsi ε) s| ≤ 1 := by
  rw [endpointOccupationPsi_iteratedDeriv_two ε hε.ne']
  have hn : s * (-(1 / ε) * Real.exp (-s / ε)) ≤ 0 := by
    exact mul_nonpos_of_nonneg_of_nonpos hs
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le)
  rw [abs_of_nonpos hn]
  have hb := Real.mul_exp_neg_le_exp_neg_one (s / ε)
  have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hi : -(s * (-(1 / ε) * Real.exp (-s / ε))) =
      (s / ε) * Real.exp (-(s / ε)) := by
    simp only [neg_div]
    ring
  rw [hi]
  exact hb.trans he

/-- The derivatives tend to the indicator of the zero cluster as ε decreases to zero. -/
lemma endpointOccupationPsi_deriv_tendsto (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun ε : ℝ => deriv (endpointOccupationPsi ε) s)
      (𝓝[>] 0) (𝓝 (if s = 0 then (1 : ℝ) else 0)) := by
  have heq : (fun ε : ℝ => deriv (endpointOccupationPsi ε) s) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => Real.exp (-s / ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact endpointOccupationPsi_deriv ε (ne_of_gt hε) s
  apply Tendsto.congr' heq.symm
  by_cases h0 : s = 0
  · simp only [h0, neg_zero, zero_div, Real.exp_zero, ite_true]
    exact tendsto_const_nhds
  · rw [ite_eq_right_iff.mpr (fun h => (h0 h).elim)]
    have hp : 0 < s := lt_of_le_of_ne hs (Ne.symm h0)
    have ht : Tendsto (fun ε : ℝ => s / ε) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hp
    simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht

lemma endpointOccupationPsi_curvature_tendsto (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun ε : ℝ => s * iteratedDeriv 2 (endpointOccupationPsi ε) s)
      (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun ε : ℝ => s * iteratedDeriv 2 (endpointOccupationPsi ε) s) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => -((s / ε) * Real.exp (-(s / ε)))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [endpointOccupationPsi_iteratedDeriv_two ε (ne_of_gt hε)]
    simp only [neg_div]
    ring
  apply Tendsto.congr' heq.symm
  by_cases h0 : s = 0
  · simp only [h0, zero_div, zero_mul, neg_zero]
    exact tendsto_const_nhds
  · have hp : 0 < s := lt_of_le_of_ne hs (Ne.symm h0)
    have ht : Tendsto (fun ε : ℝ => s / ε) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hp
    simpa only [Function.comp_def, pow_one, neg_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).neg

/-- The cluster-localizing factor, equal to one on s ≤ δ/4 and zero on s ≥ δ/2. -/
noncomputable def endpointOccupationChi (δ s : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 * s / δ - 1)

/-- The next-coordinate factor, zero below δ and one above 2δ. -/
noncomputable def endpointOccupationPhi (δ x : ℝ) : ℝ :=
  Real.smoothTransition (x / δ - 1)

lemma endpointOccupationChi_contDiff (δ : ℝ) :
    ContDiff ℝ 2 (endpointOccupationChi δ) := by
  unfold endpointOccupationChi
  fun_prop

lemma endpointOccupationPhi_contDiff (δ : ℝ) :
    ContDiff ℝ 2 (endpointOccupationPhi δ) := by
  unfold endpointOccupationPhi
  fun_prop

lemma endpointOccupationChi_bounds (δ s : ℝ) :
    0 ≤ endpointOccupationChi δ s ∧ endpointOccupationChi δ s ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (4 * s / δ - 1)
  have h1 := Real.smoothTransition.le_one (4 * s / δ - 1)
  dsimp only [endpointOccupationChi]
  constructor <;> linarith

lemma endpointOccupationPhi_bounds (δ x : ℝ) :
    0 ≤ endpointOccupationPhi δ x ∧ endpointOccupationPhi δ x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma endpointOccupationChi_one (δ : ℝ) (hδ : 0 < δ) (s : ℝ) (hs : s ≤ δ / 4) :
    endpointOccupationChi δ s = 1 := by
  have hh : 4 * s / δ - 1 ≤ 0 := by
    have := (div_le_iff₀ hδ).mpr (show 4 * s ≤ 1 * δ by linarith)
    linarith
  simp only [endpointOccupationChi, Real.smoothTransition.zero_of_nonpos hh, sub_zero]

lemma endpointOccupationChi_zero (δ : ℝ) (hδ : 0 < δ) (s : ℝ) (hs : δ / 2 ≤ s) :
    endpointOccupationChi δ s = 0 := by
  have hh : 1 ≤ 4 * s / δ - 1 := by
    have := (le_div_iff₀ hδ).mpr (show 2 * δ ≤ 4 * s by linarith)
    linarith
  simp only [endpointOccupationChi, Real.smoothTransition.one_of_one_le hh, sub_self]

lemma endpointOccupationPhi_zero (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : x ≤ δ) :
    endpointOccupationPhi δ x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have := (div_le_iff₀ hδ).mpr (show x ≤ 1 * δ by linarith)
  linarith

lemma endpointOccupationPhi_one (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : 2 * δ ≤ x) :
    endpointOccupationPhi δ x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have := (le_div_iff₀ hδ).mpr hx
  linarith

lemma endpointOccupationCutoff_region (δ : ℝ) (hδ : 0 < δ) (s x : ℝ)
    (h : endpointOccupationChi δ s * endpointOccupationPhi δ x ≠ 0) :
    s < δ / 2 ∧ δ < x := by
  constructor
  · by_contra! hn
    exact h (by rw [endpointOccupationChi_zero δ hδ s hn, zero_mul])
  · by_contra! hn
    exact h (by rw [endpointOccupationPhi_zero δ hδ x hn, mul_zero])

lemma endpointOccupationChi_flat_outside (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (hs : s ∉ Icc (δ / 4) (δ / 2)) :
    deriv (endpointOccupationChi δ) s = 0 ∧
      iteratedDeriv 2 (endpointOccupationChi δ) s = 0 := by
  have he : ∃ c : ℝ, endpointOccupationChi δ =ᶠ[𝓝 s] (fun _ => c) := by
    by_cases hl : s < δ / 4
    · refine ⟨1, ?_⟩
      filter_upwards [isOpen_Iio.mem_nhds hl] with y hy
      exact endpointOccupationChi_one δ hδ y hy.le
    · have hr : δ / 2 < s := by
        by_contra! hh
        exact hs ⟨le_of_not_gt hl, hh⟩
      refine ⟨0, ?_⟩
      filter_upwards [isOpen_Ioi.mem_nhds hr] with y hy
      exact endpointOccupationChi_zero δ hδ y hy.le
  obtain ⟨c, hc⟩ := he
  constructor
  · simpa only [deriv_const] using hc.deriv_eq
  · simpa only [iteratedDeriv_const, show (2 : ℕ) ≠ 0 from by decide, ite_false] using
      hc.iteratedDeriv_eq 2

lemma endpointOccupationPhi_flat_outside (δ : ℝ) (hδ : 0 < δ) (x : ℝ)
    (hx : x ∉ Icc δ (2 * δ)) :
    deriv (endpointOccupationPhi δ) x = 0 ∧
      iteratedDeriv 2 (endpointOccupationPhi δ) x = 0 := by
  have he : ∃ c : ℝ, endpointOccupationPhi δ =ᶠ[𝓝 x] (fun _ => c) := by
    by_cases hl : x < δ
    · refine ⟨0, ?_⟩
      filter_upwards [isOpen_Iio.mem_nhds hl] with y hy
      exact endpointOccupationPhi_zero δ hδ y hy.le
    · have hr : 2 * δ < x := by
        by_contra! hh
        exact hx ⟨le_of_not_gt hl, hh⟩
      refine ⟨1, ?_⟩
      filter_upwards [isOpen_Ioi.mem_nhds hr] with y hy
      exact endpointOccupationPhi_one δ hδ y hy.le
  obtain ⟨c, hc⟩ := he
  constructor
  · simpa only [deriv_const] using hc.deriv_eq
  · simpa only [iteratedDeriv_const, show (2 : ℕ) ≠ 0 from by decide, ite_false] using
      hc.iteratedDeriv_eq 2

lemma endpointOccupationChi_deriv_compactSupport (δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (deriv (endpointOccupationChi δ)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc (δ / 4) (δ / 2)))
  intro x hx
  by_contra hn
  exact hx (endpointOccupationChi_flat_outside δ hδ x hn).1

lemma endpointOccupationPhi_deriv_compactSupport (δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (deriv (endpointOccupationPhi δ)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc δ (2 * δ)))
  intro x hx
  by_contra hn
  exact hx (endpointOccupationPhi_flat_outside δ hδ x hn).1

lemma endpointOccupationChi_derivative_bounds (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ C₂ : ℝ≥0, (∀ x, ‖deriv (endpointOccupationChi δ) x‖ ≤ (C₁ : ℝ)) ∧
      ∀ x, ‖iteratedDeriv 2 (endpointOccupationChi δ) x‖ ≤ (C₂ : ℝ) := by
  have hc := endpointOccupationChi_contDiff δ
  have hd : Continuous (deriv (endpointOccupationChi δ)) := by
    simpa only [iteratedDeriv_one] using hc.continuous_iteratedDeriv 1 (by norm_num)
  obtain ⟨C₁, hC₁⟩ := continuous_compactSupport_real_bound _ hd
    (endpointOccupationChi_deriv_compactSupport δ hδ)
  have hs : HasCompactSupport (iteratedDeriv 2 (endpointOccupationChi δ)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (endpointOccupationChi_deriv_compactSupport δ hδ).deriv
  obtain ⟨C₂, hC₂⟩ := continuous_compactSupport_real_bound _
    (hc.continuous_iteratedDeriv' 2) hs
  exact ⟨C₁, C₂, hC₁, hC₂⟩

lemma endpointOccupationPhi_derivative_bounds (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ C₂ : ℝ≥0, (∀ x, ‖deriv (endpointOccupationPhi δ) x‖ ≤ (C₁ : ℝ)) ∧
      ∀ x, ‖iteratedDeriv 2 (endpointOccupationPhi δ) x‖ ≤ (C₂ : ℝ) := by
  have hc := endpointOccupationPhi_contDiff δ
  have hd : Continuous (deriv (endpointOccupationPhi δ)) := by
    simpa only [iteratedDeriv_one] using hc.continuous_iteratedDeriv 1 (by norm_num)
  obtain ⟨C₁, hC₁⟩ := continuous_compactSupport_real_bound _ hd
    (endpointOccupationPhi_deriv_compactSupport δ hδ)
  have hs : HasCompactSupport (iteratedDeriv 2 (endpointOccupationPhi δ)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (endpointOccupationPhi_deriv_compactSupport δ hδ).deriv
  obtain ⟨C₂, hC₂⟩ := continuous_compactSupport_real_bound _
    (hc.continuous_iteratedDeriv' 2) hs
  exact ⟨C₁, C₂, hC₁, hC₂⟩

/-- Sum of the first r coordinates. -/
def endpointClusterSum {n : ℕ} (r : ℕ) (z : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), z i

lemma endpointClusterSum_contDiff (n r : ℕ) :
    ContDiff ℝ 2 (@endpointClusterSum n r) := by
  exact ContDiff.sum (fun i _ => contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

lemma endpointClusterSum_nonneg {n : ℕ} (r : ℕ) (z : Fin n → ℝ)
    (hz : ∀ i, 0 ≤ z i) : 0 ≤ endpointClusterSum r z := by
  exact Finset.sum_nonneg (fun i _ => hz i)

/-- Actual globally C² vector test; the next-particle factor is omitted for r=n. -/
noncomputable def endpointOccupationTest {n : ℕ} (r : ℕ) (ε δ : ℝ)
    (z : Fin n → ℝ) : ℝ :=
  endpointOccupationPsi ε (endpointClusterSum r z) *
    endpointOccupationChi δ (endpointClusterSum r z) *
    (if hr : r < n then endpointOccupationPhi δ (z ⟨r, hr⟩) else 1)

lemma endpointOccupationTest_contDiff (n r : ℕ) (ε δ : ℝ) :
    ContDiff ℝ 2 (@endpointOccupationTest n r ε δ) := by
  unfold endpointOccupationTest
  apply ContDiff.mul
  · exact ((endpointOccupationPsi_contDiff ε).comp (endpointClusterSum_contDiff n r)).mul
      ((endpointOccupationChi_contDiff δ).comp (endpointClusterSum_contDiff n r))
  · by_cases hr : r < n
    · simp only [dite_eq_left hr]
      exact (endpointOccupationPhi_contDiff δ).comp
        (contDiff_apply ℝ (fun _ : Fin n => ℝ) ⟨r, hr⟩)
    · simp only [dite_eq_right hr]
      exact contDiff_const

lemma endpointOccupationTest_bounds {n : ℕ} (r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ) (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ endpointOccupationTest r ε δ z ∧ endpointOccupationTest r ε δ z ≤ ε := by
  obtain ⟨hψ0, hψε⟩ := endpointOccupationPsi_bounds ε hε _ (endpointClusterSum_nonneg r z hz)
  obtain ⟨hχ0, hχ1⟩ := endpointOccupationChi_bounds δ (endpointClusterSum r z)
  have hφ : 0 ≤ (if hr : r < n then endpointOccupationPhi δ (z ⟨r, hr⟩) else 1) ∧
      (if hr : r < n then endpointOccupationPhi δ (z ⟨r, hr⟩) else 1) ≤ 1 := by
    split_ifs with hr
    · exact endpointOccupationPhi_bounds δ _
    · norm_num
  unfold endpointOccupationTest
  constructor
  · exact mul_nonneg (mul_nonneg hψ0 hχ0) hφ.1
  · calc
      _ ≤ endpointOccupationPsi ε (endpointClusterSum r z) *
          endpointOccupationChi δ (endpointClusterSum r z) :=
        mul_le_of_le_one_right (mul_nonneg hψ0 hχ0) hφ.2
      _ ≤ endpointOccupationPsi ε (endpointClusterSum r z) :=
        mul_le_of_le_one_right hψ0 hχ1
      _ ≤ ε := hψε

lemma endpointOccupationTest_region {n : ℕ} (r : ℕ) (ε δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (h : endpointOccupationTest r ε δ z ≠ 0) :
    endpointClusterSum r z < δ / 2 ∧
      ∀ hr : r < n, δ < z ⟨r, hr⟩ := by
  constructor
  · by_contra! hn
    apply h
    simp only [endpointOccupationTest, endpointOccupationChi_zero δ hδ _ hn, mul_zero, zero_mul]
  · intro hr
    by_contra! hn
    apply h
    simp only [endpointOccupationTest, dite_eq_left hr, endpointOccupationPhi_zero δ hδ _ hn,
      mul_zero]

lemma endpointOccupationTest_cube_derivative_bounds (n r : ℕ) (ε δ : ℝ) :
    ∃ C₁ C₂ : ℝ≥0,
      (∀ z ∈ Icc (0 : Fin n → ℝ) 1, ∀ i,
        ‖vectorPartial (endpointOccupationTest r ε δ) i z‖ ≤ (C₁ : ℝ)) ∧
      (∀ z ∈ Icc (0 : Fin n → ℝ) 1, ∀ i j,
        ‖vectorSecondPartial (endpointOccupationTest r ε δ) i j z‖ ≤ (C₂ : ℝ)) :=
  compact_vector_derivative_bounds _ (endpointOccupationTest_contDiff n r ε δ) _ isCompact_Icc

/-- Both jets are zero at the closed upper plateau, including its endpoint. -/
lemma endpointOccupationChi_flat_upper (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (hs : δ / 2 ≤ s) :
    deriv (endpointOccupationChi δ) s = 0 ∧
      iteratedDeriv 2 (endpointOccupationChi δ) s = 0 := by
  have hc := endpointOccupationChi_contDiff δ
  have hmem : s ∈ closure (Ioi (δ / 2)) := by simpa only [closure_Ioi, mem_Ici] using hs
  have h1 : EqOn (deriv (endpointOccupationChi δ)) (fun _ => 0) (Ioi (δ / 2)) := by
    intro y hy
    exact (endpointOccupationChi_flat_outside δ hδ y (fun h => (not_le.mpr hy) h.2)).1
  have h2 : EqOn (iteratedDeriv 2 (endpointOccupationChi δ)) (fun _ => 0)
      (Ioi (δ / 2)) := by
    intro y hy
    exact (endpointOccupationChi_flat_outside δ hδ y (fun h => (not_le.mpr hy) h.2)).2
  have hd : Continuous (deriv (endpointOccupationChi δ)) := by
    simpa only [iteratedDeriv_one] using hc.continuous_iteratedDeriv 1 (by norm_num)
  exact ⟨h1.closure hd continuous_const hmem,
    h2.closure (hc.continuous_iteratedDeriv' 2) continuous_const hmem⟩

/-- Both jets are zero at the closed lower plateau, including its endpoint. -/
lemma endpointOccupationPhi_flat_lower (δ : ℝ) (hδ : 0 < δ) (x : ℝ)
    (hx : x ≤ δ) :
    deriv (endpointOccupationPhi δ) x = 0 ∧
      iteratedDeriv 2 (endpointOccupationPhi δ) x = 0 := by
  have hc := endpointOccupationPhi_contDiff δ
  have hmem : x ∈ closure (Iio δ) := by simpa only [closure_Iio, mem_Iic] using hx
  have h1 : EqOn (deriv (endpointOccupationPhi δ)) (fun _ => 0) (Iio δ) := by
    intro y hy
    exact (endpointOccupationPhi_flat_outside δ hδ y (fun h => (not_le.mpr hy) h.1)).1
  have h2 : EqOn (iteratedDeriv 2 (endpointOccupationPhi δ)) (fun _ => 0) (Iio δ) := by
    intro y hy
    exact (endpointOccupationPhi_flat_outside δ hδ y (fun h => (not_le.mpr hy) h.1)).2
  have hd : Continuous (deriv (endpointOccupationPhi δ)) := by
    simpa only [iteratedDeriv_one] using hc.continuous_iteratedDeriv 1 (by norm_num)
  exact ⟨h1.closure hd continuous_const hmem,
    h2.closure (hc.continuous_iteratedDeriv' 2) continuous_const hmem⟩

end LaguerreGeneral.Internal
