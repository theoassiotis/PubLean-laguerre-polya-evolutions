module

public import LaguerrePolyaEvolutions.CompensatedIncrements

/-! A bound needed to control Taylor remainders for a stopped martingale.
It uses orthogonality of discrete martingale differences on an arbitrary grid;
no Brownian representation is used. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

theorem integral_mul_eq_zero_of_condExp {Ω : Type} {m m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {f g : Ω → ℝ} (hm : m ≤ m₀)
    (hf : StronglyMeasurable[m] f) (hfg : Integrable (f * g) P) (hg : Integrable g P)
    (hzero : condExp m P g =ᵐ[P] 0) : (∫ ω, f ω * g ω ∂P) = 0 := by
  change (∫ ω, (f * g) ω ∂P) = _
  rw [← integral_condExp hm]
  have he := condExp_mul_of_stronglyMeasurable_left hf hfg hg
  have hz : condExp m P (f * g) =ᵐ[P] 0 := by
    filter_upwards [he, hzero] with ω hω h'
    simp only [Pi.mul_apply, Pi.zero_apply] at hω h' ⊢
    rw [hω, h', mul_zero]
  simp only [integral_congr_ae hz, Pi.zero_apply, integral_zero]

/-- Orthogonal finite sums, written with the integrability hypotheses needed for
the martingale-increment applications. -/
theorem integral_finset_sum_sq_of_pairwise_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ)
    (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω => f i ω * f j ω) P)
    (horthogonal : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∫ ω, f i ω * f j ω ∂P) = 0) :
    (∫ ω, (∑ i ∈ s, f i ω) ^ 2 ∂P) = ∑ i ∈ s, ∫ ω, f i ω ^ 2 ∂P := by
  classical
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (hint i hi))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (hint i hi)]
  exact Finset.sum_eq_single_of_mem i hi fun j hj hne => horthogonal i hi j hj hne.symm

/-- The squared sum of squared increments stays integrable uniformly over all finite
partitions of a bounded martingale. The displayed constant is independent of the grid size. -/
theorem integral_squaredMesh_sq_le_of_bounded_martingale
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M : Process Ω ℝ} (hM : Martingale M F P)
    (τ : ℕ → Time) (hτ : Monotone τ) (N : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hMbd : ∀ j, ∀ᵐ ω ∂P, |M (τ j) ω| ≤ C) :
    (∫ ω, (∑ j ∈ Finset.range N, (M (τ (j + 1)) ω - M (τ j) ω) ^ 2) ^ 2 ∂P) ≤
      16 * C ^ 4 := by
  let X (j : ℕ) := M (τ j)
  let D (j : ℕ) := X (j + 1) - X j
  let W (j : ℕ) := X j * D j
  have hXm (j : ℕ) : StronglyMeasurable[F (τ j)] (X j) := hM.stronglyAdapted (τ j)
  have hXma (j : ℕ) : Measurable (X j) := (hXm j).measurable.mono (F.le _) le_rfl
  have hDm (j : ℕ) : Measurable (D j) := (hXma _).sub (hXma _)
  have hWm (j : ℕ) : Measurable (W j) := (hXma _).mul (hDm _)
  have hDb (j : ℕ) : ∀ᵐ ω ∂P, |D j ω| ≤ C + C := by
    filter_upwards [hMbd j, hMbd (j + 1)] with ω h₀ h₁
    exact (abs_sub _ _).trans (add_le_add h₁ h₀)
  have hWb (j : ℕ) : ∀ᵐ ω ∂P, |W j ω| ≤ C * (C + C) := by
    filter_upwards [hMbd j, hDb j] with ω h₀ h₁
    exact (abs_mul _ _).trans_le (mul_le_mul h₀ h₁ (abs_nonneg _) hC)
  have hWint (j : ℕ) : Integrable (W j) P :=
    Integrable.of_bound (hWm j).aestronglyMeasurable _ (hWb j)
  have hWW (i j : ℕ) : Integrable (fun ω => W i ω * W j ω) P := by
    apply Integrable.of_bound ((hWm i).mul (hWm j)).aestronglyMeasurable ((C * (C + C)) ^ 2)
    filter_upwards [hWb i, hWb j] with ω hi hj
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, pow_two]
    exact mul_le_mul hi hj (abs_nonneg _) (mul_nonneg hC (add_nonneg hC hC))
  have hDzero (j : ℕ) : condExp (F (τ j)) P (D j) =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hM.integrable (τ (j + 1))) (hM.integrable (τ j)) (F (τ j)),
      hM.condExp_ae_eq (hτ (Nat.le_succ j)), hM.condExp_ae_eq (le_rfl : τ j ≤ τ j)] with ω h₁ h₂ h₃
    simp only [D, Pi.sub_apply, Pi.zero_apply] at h₁ ⊢
    rw [h₁, h₂, h₃, sub_self]
  have hWzero (j : ℕ) : condExp (F (τ j)) P (W j) =ᵐ[P] 0 := by
    have hp := condExp_mul_of_stronglyMeasurable_left (hXm j) (hWint j)
      ((hM.integrable (τ (j + 1))).sub (hM.integrable (τ j)))
    filter_upwards [hp, hDzero j] with ω h₁ h₂
    simp only [W, Pi.mul_apply, Pi.zero_apply] at h₁ h₂ ⊢
    rw [h₁, h₂, mul_zero]
  have hWmean (j : ℕ) : (∫ ω, W j ω ∂P) = 0 := by
    rw [← integral_condExp (F.le (τ j))]
    simp only [integral_congr_ae (hWzero j), Pi.zero_apply, integral_zero]
  have hcross {i j : ℕ} (hij : i < j) : ∫ ω, W i ω * W j ω ∂P = 0 := by
    have hWa : StronglyMeasurable[F (τ (i + 1))] (W i) :=
      ((hXm i).mono (F.mono (hτ (Nat.le_succ i)))).mul <|
        (hXm (i + 1)).sub ((hXm i).mono (F.mono (hτ (Nat.le_succ i))))
    exact integral_mul_eq_zero_of_condExp (F.le (τ j))
      (hWa.mono (F.mono (hτ hij))) (hWW i j) (hWint j) (hWzero j)
  have hcross' (i j : ℕ) (hne : i ≠ j) : ∫ ω, W i ω * W j ω ∂P = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hcross h
    · simp_rw [mul_comm (W i _)]
      exact hcross h
  have hXsq (j : ℕ) : Integrable (fun ω => X j ω ^ 2) P := by
    apply Integrable.of_bound ((hXma j).pow_const 2).aestronglyMeasurable (C ^ 2)
    filter_upwards [hMbd j] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (X j ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hDsq (j : ℕ) : Integrable (fun ω => D j ω ^ 2) P := by
    apply Integrable.of_bound ((hDm j).pow_const 2).aestronglyMeasurable ((C + C) ^ 2)
    filter_upwards [hDb j] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (D j ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hWsq (j : ℕ) : Integrable (fun ω => W j ω ^ 2) P := by
    simpa only [pow_two] using hWW j j
  have henergy (j : ℕ) : (∫ ω, D j ω ^ 2 ∂P) =
      (∫ ω, X (j + 1) ω ^ 2 ∂P) - ∫ ω, X j ω ^ 2 ∂P := by
    have he (ω : Ω) : D j ω ^ 2 = X (j + 1) ω ^ 2 - X j ω ^ 2 - 2 * W j ω := by
      simp only [D, W, Pi.sub_apply, Pi.mul_apply]
      ring
    simp_rw [he]
    have hi : Integrable (fun ω => X (j + 1) ω ^ 2 - X j ω ^ 2) P :=
      (hXsq (j + 1)).sub (hXsq j)
    rw [integral_sub hi ((hWint j).const_mul 2), integral_sub (hXsq _) (hXsq _),
      integral_const_mul, hWmean, mul_zero, sub_zero]
  let WS (ω : Ω) := ∑ j ∈ Finset.range N, W j ω
  have hWWsum (i : ℕ) : Integrable (fun ω => ∑ j ∈ Finset.range N, W i ω * W j ω) P :=
    integrable_finsetSum _ fun j _ => hWW i j
  have hWsint : Integrable (fun ω => WS ω ^ 2) P := by
    simp_rw [WS, pow_two, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun i _ => hWWsum i
  have hWenergy : (∫ ω, WS ω ^ 2 ∂P) = ∑ j ∈ Finset.range N, ∫ ω, W j ω ^ 2 ∂P := by
    exact integral_finset_sum_sq_of_pairwise_zero _ W (fun i _ j _ => hWW i j)
      (fun i _ j _ => hcross' i j)
  have hWenergyLe : (∫ ω, WS ω ^ 2 ∂P) ≤ C ^ 4 := by
    have hbound (j : ℕ) : (∫ ω, W j ω ^ 2 ∂P) ≤ C ^ 2 * ∫ ω, D j ω ^ 2 ∂P := by
      rw [← integral_const_mul]
      apply integral_mono_ae (hWsq j) ((hDsq j).const_mul _)
      filter_upwards [hMbd j] with ω hω
      simp only [W, Pi.mul_apply, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2) (sq_nonneg _)
    rw [hWenergy]
    refine (Finset.sum_le_sum fun j _ => hbound j).trans ?_
    rw [← Finset.mul_sum]
    simp_rw [henergy]
    rw [Finset.sum_range_sub (fun j => ∫ ω, X j ω ^ 2 ∂P) N]
    have hb : (∫ ω, X N ω ^ 2 ∂P) ≤ C ^ 2 := by
      refine (le_abs_self _).trans ?_
      simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
        (μ := P) (f := fun ω => X N ω ^ 2) (C := C ^ 2)
          ((hMbd N).mono fun ω hw => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (X N ω)]
            exact pow_le_pow_left₀ (abs_nonneg _) hw 2)
    have h₀ : 0 ≤ ∫ ω, X 0 ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    calc
      _ ≤ C ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = C ^ 4 := by ring
  let Q (ω : Ω) := ∑ j ∈ Finset.range N, D j ω ^ 2
  have hQ (ω : Ω) : Q ω = X N ω ^ 2 - X 0 ω ^ 2 - 2 * WS ω := by
    have he (j : ℕ) : D j ω ^ 2 = X (j + 1) ω ^ 2 - X j ω ^ 2 - 2 * W j ω := by
      simp only [D, W, Pi.sub_apply, Pi.mul_apply]
      ring
    simp_rw [Q, he, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => X j ω ^ 2) N]
  have hQint : Integrable (fun ω => Q ω ^ 2) P := by
    have hm : Measurable Q := Finset.measurable_fun_sum _ fun j _ => (hDm j).pow_const 2
    apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable
      (((N : ℝ) * (C + C) ^ 2) ^ 2)
    filter_upwards [ae_all_iff.mpr hDb] with ω hω
    have hn : 0 ≤ Q ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ hn
    calc
      Q ω ≤ ∑ j ∈ Finset.range N, (C + C) ^ 2 := Finset.sum_le_sum fun j _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hω j) 2
      _ = _ := by simp
  have hDom (ω : Ω) (hN : |X N ω| ≤ C) (h₀ : |X 0 ω| ≤ C) :
      Q ω ^ 2 ≤ 8 * C ^ 4 + 8 * WS ω ^ 2 := by
    rw [hQ]
    have hN' : X N ω ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hN 2
    have h₀' : X 0 ω ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₀ 2
    have hA : |X N ω ^ 2 - X 0 ω ^ 2| ≤ 2 * C ^ 2 := by
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      linarith
    have hb : (X N ω ^ 2 - X 0 ω ^ 2) ^ 2 ≤ (2 * C ^ 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hA 2
    nlinarith [sq_nonneg (X N ω ^ 2 - X 0 ω ^ 2 + 2 * WS ω)]
  change (∫ ω, Q ω ^ 2 ∂P) ≤ _
  have hI : Integrable (fun ω => 8 * C ^ 4 + 8 * WS ω ^ 2) P :=
    (integrable_const _).add (hWsint.const_mul 8)
  refine (integral_mono_ae hQint hI ?_).trans ?_
  · filter_upwards [hMbd N, hMbd 0] with ω hN h₀
    exact hDom ω hN h₀
  · rw [integral_add (integrable_const _) (hWsint.const_mul 8), integral_const, probReal_univ,
      one_smul, integral_const_mul]
    linarith

end LaguerrePolyaEvolutions
