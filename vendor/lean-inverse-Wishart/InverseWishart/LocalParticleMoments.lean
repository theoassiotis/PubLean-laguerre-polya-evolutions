module

public import InverseWishart.CorrelationLimit

/-! Uniform local moments for the finite-rank factorial tests in Proposition 4.2. -/

@[expose] public section

open scoped BigOperators Classical Topology
open Equiv Filter Finset MeasureTheory Set

namespace InverseWishart

open Draft

private def labelsIn {N : ℕ} (C : Set Positive) (x : Fin N → ℝ) : Set (Fin N) :=
  {i | ∃ h : 0 < x i, (⟨x i, h⟩ : Positive) ∈ C}

private noncomputable def localCount {N : ℕ} (C : Set Positive) (x : Fin N → ℝ) : ℕ :=
  Fintype.card (labelsIn C x)

private noncomputable def tupleIndicator (r : ℕ) (C : Set Positive) (y : Fin r → Positive) : ℝ :=
  if ∀ i, y i ∈ C then 1 else 0

private theorem measurable_tupleIndicator (r : ℕ) {C : Set Positive} (hC : MeasurableSet C) :
    Measurable (tupleIndicator r C) := by
  unfold tupleIndicator
  apply Measurable.ite _ measurable_const measurable_const
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) hC)

private theorem norm_tupleIndicator_le_one (r : ℕ) (C : Set Positive) (y : Fin r → Positive) :
    ‖tupleIndicator r C y‖ ≤ 1 := by
  unfold tupleIndicator
  split <;> simp

private def localEmbeddingEquiv {N r : ℕ} (T : Set (Fin N)) :
    {e : Fin r ↪ Fin N // ∀ j, e j ∈ T} ≃ (Fin r ↪ T) where
  toFun e := ⟨fun j => ⟨e.val j, e.property j⟩, fun _ _ h => e.val.injective (congrArg Subtype.val h)⟩
  invFun e := ⟨⟨fun j => (e j).val, fun _ _ h => e.injective (Subtype.ext h)⟩,
    fun j => (e j).property⟩
  left_inv e := by apply Subtype.ext; exact Function.Embedding.ext fun _ => rfl
  right_inv e := Function.Embedding.ext fun _ => rfl

private theorem finiteFactorialTest_tupleIndicator {N : ℕ} (r : ℕ) (C : Set Positive) (x : Fin N → ℝ) :
    finiteFactorialTest (tupleIndicator r C) x = ((localCount C x).descFactorial r : ℝ) := by
  let T := labelsIn C x
  let s := Finset.univ.filter (fun e : Fin r ↪ Fin N => ∀ j, e j ∈ T)
  have he : finiteFactorialTest (tupleIndicator r C) x =
      ∑ e : Fin r ↪ Fin N, (if ∀ j, e j ∈ T then 1 else 0) := by
    unfold finiteFactorialTest
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : ∀ j, 0 < x (e j)
    · rw [dite_eq_left h, tupleIndicator]
      have hEq : (∀ j, (⟨x (e j), h j⟩ : Positive) ∈ C) ↔ ∀ j, e j ∈ T :=
        ⟨fun h' j => ⟨h j, h' j⟩, fun h' j => (h' j).choose_spec⟩
      by_cases hh : ∀ j, e j ∈ T
      · rw [ite_eq_left (hEq.mpr hh), ite_eq_left hh]
      · rw [ite_eq_right (fun hh' => hh (hEq.mp hh')), ite_eq_right hh]
    · rw [dite_eq_right h, ite_eq_right (fun h' => h fun j => (h' j).choose)]
  rw [he, ← Finset.sum_filter]
  have hc : s.card = Fintype.card {e : Fin r ↪ Fin N // ∀ j, e j ∈ T} := by
    rw [Fintype.card_subtype]
  have h := Fintype.card_congr (localEmbeddingEquiv (r := r) T)
  rw [Fintype.card_embedding_eq, Fintype.card_fin] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  change (s.card : ℝ) = ((Fintype.card T).descFactorial r : ℝ)
  exact congrArg (fun n : ℕ => (n : ℝ)) (hc.trans h)

private theorem descFactorial_le_power (n k : ℕ) :
    n.descFactorial k ≤ n^k := Nat.descFactorial_le_pow n k

private theorem power_le_const_add_descFactorial (n k : ℕ) :
    n^k ≤ (2*k)^k + 2^k * n.descFactorial k := by
  by_cases h : n < 2*k
  · exact (Nat.pow_le_pow_left h.le k).trans (Nat.le_add_right ..)
  · have hs : ∀ i ∈ range k, n ≤ 2 * (n - i) := by
      intro i hi
      have hil := mem_range.mp hi
      omega
    have hexpr : ∀ k, (∏ i ∈ range k, (n - i)) = n.descFactorial k := by
      intro l
      induction l with
      | zero => simp
      | succ l ih => rw [prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]
    have hpow : n^k = ∏ _ ∈ range k, n := by simp
    have he : ∏ i ∈ range k, (2 * (n - i)) = 2^k * n.descFactorial k := by
      simp only [Finset.prod_mul_distrib, prod_const, card_range, hexpr]
    exact (hpow.trans_le ((Finset.prod_le_prod hs).trans_eq he)).trans (Nat.le_add_left ..)

private theorem abs_finiteFactorialTest_le_count {N r : ℕ}
    {φ : (Fin r → Positive) → ℝ} {C : Set Positive} {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ y, |φ y| ≤ A)
    (hC : ∀ y, φ y ≠ 0 → ∀ j, y j ∈ C) (x : Fin N → ℝ) :
    |finiteFactorialTest φ x| ≤ A * ((localCount C x : ℝ)^r) := by
  have he : |finiteFactorialTest φ x| ≤ A * finiteFactorialTest (tupleIndicator r C) x := by
    unfold finiteFactorialTest
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro e _
    by_cases hp : ∀ j, 0 < x (e j)
    · rw [dite_eq_left hp, dite_eq_left hp]
      let y (j : Fin r) : Positive := ⟨x (e j), hp j⟩
      change |φ y| ≤ A * tupleIndicator r C y
      by_cases hz : φ y = 0
      · rw [hz, abs_zero]
        unfold tupleIndicator
        split <;> positivity
      · rw [tupleIndicator, ite_eq_left (hC y hz), mul_one]
        exact hA y
    · rw [dite_eq_right hp, dite_eq_right hp, abs_zero, mul_zero]
  rw [finiteFactorialTest_tupleIndicator] at he
  have h : ((localCount C x).descFactorial r : ℝ) ≤ (localCount C x : ℝ)^r := by
    exact_mod_cast descFactorial_le_power (localCount C x) r
  exact he.trans (mul_le_mul_of_nonneg_left h hA₀)

private theorem sq_finiteFactorialTest_le_count {N r : ℕ}
    {φ : (Fin r → Positive) → ℝ} {C : Set Positive} {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ y, |φ y| ≤ A)
    (hC : ∀ y, φ y ≠ 0 → ∀ j, y j ∈ C) (x : Fin N → ℝ) :
    (finiteFactorialTest φ x)^2 ≤
      A^2 * (((2*(2*r) : ℕ) : ℝ)^(2*r) + (2 : ℝ)^(2*r) *
        finiteFactorialTest (tupleIndicator (2*r) C) x) := by
  have h := abs_finiteFactorialTest_le_count hA₀ hA hC x
  rw [← sq_abs (finiteFactorialTest φ x)]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  rw [mul_pow, ← pow_mul, mul_comm r 2, finiteFactorialTest_tupleIndicator]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
  exact_mod_cast power_le_const_add_descFactorial (localCount C x) (2*r)

private theorem integral_localFactorial_le (ν : ℝ) (hν : -1 < ν) {N : ℕ} (hN : 0 < N)
    (r : ℕ) {C : Set Positive} (hC : IsCompact C) {B : ℝ}
    (hK : ∀ x ∈ C, ∀ y ∈ C, |scaledInverseLaguerreKernel ν N x y| ≤ B) :
    Integrable (finiteFactorialTest (tupleIndicator r C)) (scaledFiniteEigenvalueLaw ν N) ∧
    (∫ x, finiteFactorialTest (tupleIndicator r C) x ∂scaledFiniteEigenvalueLaw ν N) ≤
      (r.factorial : ℝ) * B^r *
        (Measure.pi fun _ : Fin r => positiveLebesgue).real (Set.univ.pi (fun _ => C)) := by
  obtain ⟨hI, hJ, hE⟩ := finiteInverseLaguerreCorrelation_bounded ν hν hN (tupleIndicator r C)
    (measurable_tupleIndicator r hC.isClosed.measurableSet) (norm_tupleIndicator_le_one r C)
  refine ⟨hI, ?_⟩
  rw [hE]
  let S := Set.univ.pi (fun _ : Fin r => C)
  let μ := Measure.pi fun _ : Fin r => positiveLebesgue
  have hS : IsCompact S := isCompact_univ_pi fun _ => hC
  have hbound := positiveProductMeasure_compact_lt_top hS
  let D := (r.factorial : ℝ) * B^r
  have hi : IntegrableOn (fun _ : Fin r → Positive => D) S μ := integrableOn_const hbound.ne
  calc
    _ ≤ ∫ x, S.indicator (fun _ => D) x ∂μ := by
      apply integral_mono hJ (hi.integrable_indicator hS.isClosed.measurableSet)
      intro x
      by_cases hx : x ∈ S
      · have hp : ∀ i, x i ∈ C := mem_univ_pi.mp hx
        rw [correlationTest, tupleIndicator, ite_eq_left hp, one_mul, indicator_of_mem hx]
        change kernelDet (scaledInverseLaguerreKernel ν N) x ≤ _
        exact (le_abs_self _).trans (abs_kernelDet_le _ _ (fun i j => hK _ (hp i) _ (hp j)))
      · have hn : ¬∀ i, x i ∈ C := fun h => hx (mem_univ_pi.mpr h)
        rw [correlationTest, tupleIndicator, ite_eq_right hn, zero_mul, indicator_of_notMem hx]
    _ = _ := by
      rw [integral_indicator hS.isClosed.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]

/-- The local (L^2) bound needed to pass from recovered pointwise tests to
their factorial expectations. -/
theorem eventual_square_integral_bound_of_kernelLimit (hW : FiniteWeylFormula)
    (hK : InverseLaguerreKernelLimit) {ν : ℝ} (hν : -1 < ν)
    {M : ProbabilityMeasure InfiniteHermitian} (hM : IsInverseWishart ν M)
    {r : ℕ} {φ : (Fin r → Positive) → ℝ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop,
      Integrable (fun A => (finiteFactorialTest φ (scaledCornerEigenvalues N A))^2)
        (M : Measure InfiniteHermitian) ∧
      (∫ A, (finiteFactorialTest φ (scaledCornerEigenvalues N A))^2
        ∂(M : Measure InfiniteHermitian)) ≤ B := by
  let C : Set Positive := ⋃ i : Fin r, (fun y : Fin r → Positive => y i) '' tsupport φ
  have hC : IsCompact C := isCompact_iUnion fun i => hs.image (continuous_apply i)
  have hφC (y : Fin r → Positive) (hy : φ y ≠ 0) (i : Fin r) : y i ∈ C :=
    mem_iUnion.mpr ⟨i, mem_image_of_mem _ (subset_tsupport _ hy)⟩
  obtain ⟨A, hA⟩ := exists_norm_bound_of_compactSupport hφ hs
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA (fun _ => ⟨1, zero_lt_one⟩))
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
  cases N with
  | zero => omega
  | succ n =>
    have hmap := map_scaledCornerEigenvalues_of_weyl hW hν hM n
    have hm := measurable_scaledCornerEigenvalues hW (n + 1)
    let F := finiteFactorialTest (N := n+1) φ
    let G := finiteFactorialTest (N := n+1) (tupleIndicator (2*r) C)
    let H := fun x => A^2 * (E + Q * G x)
    obtain ⟨hI, hD⟩ := integral_localFactorial_le ν hν hN (2*r) hC
      (fun x hx y hy => hKN (x, y) ⟨hx, hy⟩)
    have hG (x) : 0 ≤ G x := by
      change 0 ≤ finiteFactorialTest _ x
      rw [finiteFactorialTest_tupleIndicator]
      positivity
    have hHp (x) : 0 ≤ H x := by
      exact mul_nonneg (sq_nonneg A) (add_nonneg (by dsimp [E]; positivity)
        (mul_nonneg (by dsimp [Q]; positivity) (hG x)))
    have : IsProbabilityMeasure (scaledFiniteEigenvalueLaw ν (n+1)) := ⟨by
      rw [← hmap, Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hE : Integrable (fun _ : Fin (n+1) → ℝ => E) (scaledFiniteEigenvalueLaw ν (n+1)) :=
      integrable_const E
    have hQ : Integrable (fun x => Q * G x) (scaledFiniteEigenvalueLaw ν (n+1)) := hI.const_mul Q
    have hH : Integrable H (scaledFiniteEigenvalueLaw ν (n+1)) := (hE.add hQ).const_mul (A^2)
    have hb (x) : (F x)^2 ≤ H x :=
      sq_finiteFactorialTest_le_count hA₀ (fun y => by simpa only [Real.norm_eq_abs] using hA y) hφC x
    have hmf : Measurable (fun x => (F x)^2) := (measurable_finiteFactorialTest hφ.measurable).pow_const 2
    have hfI : Integrable (fun x => (F x)^2) (scaledFiniteEigenvalueLaw ν (n+1)) :=
      hH.mono hmf.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hHp x)]
        exact hb x)
    constructor
    · exact ((integrable_map_measure hmf.aestronglyMeasurable hm.aemeasurable).mp (hmap.symm ▸ hfI))
    · rw [← integral_map hm.aemeasurable hmf.aestronglyMeasurable, hmap]
      calc
        _ ≤ ∫ x, H x ∂scaledFiniteEigenvalueLaw ν (n+1) := integral_mono hfI hH hb
        _ = A^2 * (E + Q * ∫ x, G x ∂scaledFiniteEigenvalueLaw ν (n+1)) := by
          change (∫ x, A^2 * (E + Q * G x) ∂scaledFiniteEigenvalueLaw ν (n+1)) = _
          rw [integral_const_mul]
          have heq : (∫ x, E + Q * G x ∂scaledFiniteEigenvalueLaw ν (n+1)) =
              (∫ _ : Fin (n+1) → ℝ, E ∂scaledFiniteEigenvalueLaw ν (n+1)) +
                (∫ x, Q * G x ∂scaledFiniteEigenvalueLaw ν (n+1)) := integral_add hE hQ
          rw [heq, integral_const_mul]
          simp
        _ ≤ A^2 * (E + Q * D) := by gcongr
        _ ≤ _ := by linarith

end InverseWishart
