module

public import OrbitalBeta.Foundations.InitialSegmentLaw
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! An actual infinite swap-invariant sequence law with common marginals and
pairwise independent coordinates is the iid product law. The proof uses the
pairwise strong law on bounded fresh-coordinate tests, not de Finetti. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations

/-- A bounded prefix observable factors from one fresh bounded test.
Swap invariance fixes the prefix observable; the pairwise strong law makes
its fresh-coordinate empirical average deterministic. -/
theorem integral_mul_fresh_of_swap_invariant
    (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hswap : ∀ i j, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ν = ν)
    (hmarg : ∀ i, Measure.map (fun x : ℕ → ℝ => x i) ν = μ)
    (hpair : Pairwise (fun i j => IndepFun (fun x : ℕ → ℝ => x i) (fun x => x j) ν))
    (r : ℕ) (H : (ℕ → ℝ) → ℝ) (f : ℝ → ℝ)
    (hH : Measurable H) (hf : Measurable f)
    (hH0 : ∀ x, 0 ≤ H x) (hH1 : ∀ x, H x ≤ 1)
    (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1)
    (hfix : ∀ j x, H (x ∘ Equiv.swap r (r+j)) = H x) :
    (∫ x, H x * f (x r) ∂ν) = (∫ x, H x ∂ν) * ∫ y, f y ∂μ := by
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j x => f (x (r+j))
  let A : ℕ → (ℕ → ℝ) → ℝ := fun n x => (∑ j ∈ Finset.range n, X j x)/(n : ℝ)
  have hXm (j : ℕ) : Measurable (X j) := hf.comp (measurable_pi_apply _)
  have hX0 (j : ℕ) (x : ℕ → ℝ) : 0 ≤ X j x := hf0 _
  have hX1 (j : ℕ) (x : ℕ → ℝ) : X j x ≤ 1 := hf1 _
  have hXi : Integrable (X 0) ν :=
    (integrable_const (1 : ℝ)).mono' (hXm 0).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hX0 0 x)] using hX1 0 x)
  have hXp : Pairwise (fun i j => IndepFun (X i) (X j) ν) := by
    intro i j hij
    exact (hpair (by omega : r+i ≠ r+j)).comp hf hf
  have hXd (j : ℕ) : IdentDistrib (X j) (X 0) ν ν := by
    have h : IdentDistrib (fun x : ℕ → ℝ => x (r+j)) (fun x => x (r+0)) ν ν :=
      ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable,
        (hmarg _).trans (hmarg _).symm⟩
    exact h.comp hf
  have hAn0 (n : ℕ) (x : ℕ → ℝ) : 0 ≤ A n x :=
    div_nonneg (Finset.sum_nonneg fun j _ => hX0 j x) (Nat.cast_nonneg _)
  have hAn1 (n : ℕ) (x : ℕ → ℝ) : A n x ≤ 1 := by
    by_cases hn : n = 0
    · subst n; simp [A]
    · apply (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
      calc
        (∑ j ∈ Finset.range n, X j x) ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => hX1 j x
        _ = (n : ℝ) := by simp
  have hAm (n : ℕ) : Measurable (A n) :=
    (Finset.measurable_sum (Finset.range n) fun j _ => hXm j).div_const _
  have hlim := strong_law_ae_real X hXi hXp hXd
  have hmean : (∫ x, X 0 x ∂ν) = ∫ y, f y ∂μ := by
    rw [← hmarg r, integral_map (measurable_pi_apply r).aemeasurable hf.aestronglyMeasurable]
    rfl
  have hconv : Tendsto (fun n => ∫ x, H x * A n x ∂ν) atTop
      (𝓝 (∫ x, H x * (∫ y, f y ∂μ) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n; exact (hH.mul (hAm n)).aestronglyMeasurable
    · exact integrable_const 1
    · intro n
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hH0 x) (hAn0 n x))]
        exact (mul_le_mul (hH1 x) (hAn1 n x) (hAn0 n x) zero_le_one).trans_eq (one_mul _)
    · filter_upwards [hlim] with x hx
      exact tendsto_const_nhds.mul (by simpa only [A, hmean] using hx)
  have heach (j : ℕ) : (∫ x, H x * X j x ∂ν) = ∫ x, H x * f (x r) ∂ν := by
    have hm : Measurable (fun x : ℕ → ℝ => x ∘ Equiv.swap r (r+j)) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    calc
      _ = ∫ x, H (x ∘ Equiv.swap r (r+j)) *
          f ((x ∘ Equiv.swap r (r+j)) r) ∂ν := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by simp only [X, hfix, Function.comp_apply, Equiv.swap_apply_left]
      _ = ∫ x, H x * f (x r) ∂Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap r (r+j)) ν :=
        (integral_map hm.aemeasurable (hH.mul (hf.comp (measurable_pi_apply r))).aestronglyMeasurable).symm
      _ = _ := by rw [hswap]
  have hprodInt (j : ℕ) : Integrable (fun x => H x * X j x) ν :=
    (integrable_const (1 : ℝ)).mono' (hH.mul (hXm j)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hH0 x) (hX0 j x))]
        exact (mul_le_mul (hH1 x) (hX1 j x) (hX0 j x) zero_le_one).trans_eq (one_mul _))
  have hconst : (fun n => ∫ x, H x * A n x ∂ν) =ᶠ[atTop]
      fun _ => ∫ x, H x * f (x r) ∂ν := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp only [A]
    simp_rw [← mul_div_assoc, Finset.mul_sum]
    rw [integral_div, integral_finsetSum _ (fun j _ => hprodInt j)]
    simp_rw [heach]
    simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)]
  have heq := tendsto_nhds_unique hconv (tendsto_const_nhds.congr' hconst.symm)
  rw [integral_mul_const] at heq
  exact heq.symm

/-- Every finite product of bounded nonnegative coordinate tests factors. -/
theorem integral_range_prod_of_swap_invariant_pairwise_independent
    (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hswap : ∀ i j, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ν = ν)
    (hmarg : ∀ i, Measure.map (fun x : ℕ → ℝ => x i) ν = μ)
    (hpair : Pairwise (fun i j => IndepFun (fun x : ℕ → ℝ => x i) (fun x => x j) ν))
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    (hf0 : ∀ i y, 0 ≤ f i y) (hf1 : ∀ i y, f i y ≤ 1) :
    ∀ r, (∫ x, ∏ i ∈ Finset.range r, f i (x i) ∂ν) =
      ∏ i ∈ Finset.range r, ∫ y, f i y ∂μ := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
      simp only [Finset.prod_range_succ]
      rw [integral_mul_fresh_of_swap_invariant ν μ hswap hmarg hpair r
        (fun x => ∏ i ∈ Finset.range r, f i (x i)) (f r)]
      · rw [ih]
      · exact Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
      · exact hf r
      · intro x; exact Finset.prod_nonneg fun i _ => hf0 i (x i)
      · intro x
        exact Finset.prod_le_one₀ (fun i _ => hf0 i (x i)) (fun i _ => hf1 i (x i))
      · exact hf0 r
      · exact hf1 r
      · intro j x
        apply Finset.prod_congr rfl
        intro i hi
        have hir : i ≠ r := Nat.ne_of_lt (Finset.mem_range.mp hi)
        have hirj : i ≠ r+j := Nat.ne_of_lt ((Finset.mem_range.mp hi).trans_le (Nat.le_add_right r j))
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hir hirj]

/-- Finite-vector version of the actual product-test identity. -/
theorem integral_fin_prod_of_swap_invariant_pairwise_independent
    (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hswap : ∀ i j, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ν = ν)
    (hmarg : ∀ i, Measure.map (fun x : ℕ → ℝ => x i) ν = μ)
    (hpair : Pairwise (fun i j => IndepFun (fun x : ℕ → ℝ => x i) (fun x => x j) ν))
    (N : ℕ) (f : Fin N → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    (hf0 : ∀ i y, 0 ≤ f i y) (hf1 : ∀ i y, f i y ≤ 1) :
    (∫ x, ∏ i : Fin N, f i (x i.val) ∂ν) = ∏ i : Fin N, ∫ y, f i y ∂μ := by
  let g : ℕ → ℝ → ℝ := fun i => if hi : i < N then f ⟨i,hi⟩ else fun _ => 1
  have hgm (i : ℕ) : Measurable (g i) := by
    dsimp [g]; split_ifs with hi
    · exact hf ⟨i,hi⟩
    · exact measurable_const
  have hg0 (i : ℕ) (y : ℝ) : 0 ≤ g i y := by
    dsimp [g]; split_ifs with hi
    · exact hf0 ⟨i,hi⟩ y
    · exact zero_le_one
  have hg1 (i : ℕ) (y : ℝ) : g i y ≤ 1 := by
    dsimp [g]; split_ifs with hi
    · exact hf1 ⟨i,hi⟩ y
    · exact le_rfl
  have h := integral_range_prod_of_swap_invariant_pairwise_independent ν μ hswap hmarg hpair
    g hgm hg0 hg1 N
  simp_rw [← Fin.prod_univ_eq_prod_range] at h
  simpa only [g, dite_eq_left (Fin.isLt _)] using h

/-- Every actual finite initial-segment law is the common marginal product. -/
theorem map_initialCoordinates_of_swap_invariant_pairwise_independent
    (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hswap : ∀ i j, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ν = ν)
    (hmarg : ∀ i, Measure.map (fun x : ℕ → ℝ => x i) ν = μ)
    (hpair : Pairwise (fun i j => IndepFun (fun x : ℕ → ℝ => x i) (fun x => x j) ν))
    (n : ℕ) :
    Measure.map (initialCoordinates n) ν = Measure.pi (fun _ : Fin (n+1) => μ) := by
  apply (Measure.pi_eq (fun E hE => ?_)).symm
  have hrect : MeasurableSet (Set.univ.pi E) := MeasurableSet.univ_pi hE
  apply (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top _ _) (ENNReal.prod_ne_top fun i _ => measure_ne_top μ (E i))).mp
  rw [ENNReal.toReal_prod]
  change (Measure.map (initialCoordinates n) ν).real (Set.univ.pi E) = ∏ i, μ.real (E i)
  have hi := integral_fin_prod_of_swap_invariant_pairwise_independent ν μ hswap hmarg hpair
    (n+1) (fun i => (E i).indicator (1 : ℝ → ℝ))
    (fun i => measurable_const.indicator (hE i))
    (fun i y => by by_cases hy : y ∈ E i <;> simp [hy])
    (fun i y => by by_cases hy : y ∈ E i <;> simp [hy])
  have hind (x : Fin (n+1) → ℝ) :
      (Set.univ.pi E).indicator (1 : (Fin (n+1) → ℝ) → ℝ) x =
        ∏ i, (E i).indicator (1 : ℝ → ℝ) (x i) := by
    simpa using Set.indicator_pi_one_apply (M₀ := ℝ) Finset.univ E x
  rw [← integral_indicator_one hrect,
    integral_map (f := (Set.univ.pi E).indicator (1 : (Fin (n+1) → ℝ) → ℝ))
      (measurable_initialCoordinates n).aemeasurable
      (measurable_const.indicator hrect).aestronglyMeasurable]
  simp_rw [hind]
  simpa only [initialCoordinates, integral_indicator_one (hE _)] using hi

/-- An actual INFINITE swap-invariant probability law with common marginals
and pairwise independent coordinate projections is the actual iid law. -/
theorem measure_eq_infinitePi_of_swap_invariant_pairwise_independent
    (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hswap : ∀ i j, Measure.map (fun x : ℕ → ℝ => x ∘ Equiv.swap i j) ν = ν)
    (hmarg : ∀ i, Measure.map (fun x : ℕ → ℝ => x i) ν = μ)
    (hpair : Pairwise (fun i j => IndepFun (fun x : ℕ → ℝ => x i) (fun x => x j) ν)) :
    ν = Measure.infinitePi (fun _ : ℕ => μ) := by
  apply measure_eq_of_initialCoordinates
  intro n
  rw [map_initialCoordinates_of_swap_invariant_pairwise_independent ν μ hswap hmarg hpair n]
  change Measure.pi (fun _ : Fin (n+1) => μ) =
    Measure.map (fun x : ℕ → ℝ => fun i : Fin (n+1) => x i.val)
      (Measure.infinitePi (fun _ : ℕ => μ))
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin (n+1) => i.val)
    Fin.val_injective, Measure.infinitePi_eq_pi]

end OrbitalBeta.Foundations
