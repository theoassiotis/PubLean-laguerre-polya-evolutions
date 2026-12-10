import ISDE.Finite.SymmetricMartingaleBoundary
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Compactness.Lindelof

/-! Local jets and variance bounds for the smooth tests used at the
boundary of the finite positive chamber. -/

open Filter Function Finset Set Topology
open scoped ContDiff

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

private theorem fderiv_vectorPartial_apply
    {q : (Fin N → ℝ) → ℝ} (hq : ContDiff ℝ 2 q) (i : Fin N) (z v : Fin N → ℝ) :
    fderiv ℝ (vectorPartial q i) z v = fderiv ℝ (fderiv ℝ q) z v (Pi.single i 1) := by
  have h : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (by norm_num)
  have hd := ((h.differentiable (by norm_num) z).hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single i (1 : ℝ)) z)).fderiv
  change fderiv ℝ (vectorPartial q i) z = _ at hd
  rw [hd]
  simp

/-- At a repeated coordinate the Hadamard term is half the second
directional derivative along the difference of the two basis vectors. -/
theorem symmetricGeneratorExtension_eq_jets (η : ℝ)
    {q : (Fin N → ℝ) → ℝ} (hq : ContDiff ℝ 2 q)
    (hqS : ∀ (σ : Equiv.Perm (Fin N)) z, q (z ∘ σ) = q z) (z : Fin N → ℝ) :
    symmetricGeneratorExtension η q z =
      (∑ i, (((z i)^2/2) * vectorSecondPartial q i i z +
        (-(η/2)*z i+1/2) * vectorPartial q i z)) +
      ∑ i, ∑ j ∈ univ.filter (i < ·), z i * z j *
        (if z i = z j then
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ q) z
            (coordinateDifferenceDirection i j) (coordinateDifferenceDirection i j)
        else (vectorPartial q i z - vectorPartial q j z) / (z i - z j)) := by
  unfold symmetricGeneratorExtension
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  let p := fun z : Fin N → ℝ => vectorPartial q i z - vectorPartial q j z
  change coordinateHadamardQuotient p i j z = _
  have hi (k : Fin N) : ContDiff ℝ 1 (vectorPartial q k) :=
    (hq.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hp : ContDiff ℝ 1 p := (hi i).sub (hi j)
  by_cases hz : z i = z j
  · rw [if_pos hz, coordinateHadamardQuotient_on_diagonal _ i j z hz]
    congr 1
    rw [show fderiv ℝ p z = fderiv ℝ (vectorPartial q i) z -
        fderiv ℝ (vectorPartial q j) z from
      (((hi i).differentiable (by norm_num) z).hasFDerivAt.sub
        ((hi j).differentiable (by norm_num) z).hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.sub_apply, fderiv_vectorPartial_apply hq]
    rw [coordinateDifferenceDirection, map_sub, map_sub]
  · simp only [if_neg hz]
    apply coordinateHadamardQuotient_eq_div _ hp i j (Finset.mem_filter.mp hj).2.ne _ z hz
    intro y hy
    exact sub_eq_zero.mpr (vectorPartial_eq_of_permutation_symmetry q
      (hq.of_le (by norm_num)) hqS i j (Finset.mem_filter.mp hj).2.ne y hy)

private theorem vectorPartial_sum {ι : Type*} [Fintype ι]
    {f : ι → (Fin N → ℝ) → ℝ} {z : Fin N → ℝ} (hf : ∀ k, DifferentiableAt ℝ (f k) z)
    (i : Fin N) : vectorPartial (fun z => ∑ k, f k z) i z = ∑ k, vectorPartial (f k) i z := by
  unfold vectorPartial
  rw [(HasFDerivAt.fun_sum fun k _ => (hf k).hasFDerivAt).fderiv]
  simp only [_root_.sum_apply]

private theorem vectorPartial_weightedSquare
    {w g : (Fin N → ℝ) → ℝ} {z : Fin N → ℝ}
    (hw : DifferentiableAt ℝ w z) (hg : DifferentiableAt ℝ g z) (i : Fin N) :
    z i * vectorPartial (fun z => w z * g z ^ 2) i z =
      (z i * vectorPartial w i z) * g z ^ 2 +
        2 * w z * g z * (z i * vectorPartial g i z) := by
  unfold vectorPartial
  have he := (hw.hasFDerivAt.mul (hg.hasFDerivAt.pow 2)).fderiv
  change fderiv ℝ (fun y => w y * g y ^ 2) z = _ at he
  rw [he]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  norm_num
  ring

private theorem exists_weightedSquare_partial_bound
    {w g : (Fin N → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) (hg : ContDiff ℝ 1 g)
    (hgK : HasCompactSupport g) (hwNonneg : ∀ z : WFin N, 0 ≤ w z.val)
    (hscale : ∀ (z : WFin N) (i : Fin N), |z.val i * vectorPartial w i z.val| ≤ w z.val)
    (i : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : WFin N,
      (z.val i * vectorPartial (fun z => w z * g z ^ 2) i z.val) ^ 2 ≤ C * (w z.val * g z.val ^ 2) := by
  have hK : IsCompact (tsupport g) := hgK
  obtain ⟨B,hB⟩ := hK.bddAbove_image hw.continuous.continuousOn
  obtain ⟨G,hG⟩ := hgK.exists_bound_of_continuous hg.continuous
  have hD₀ : Continuous (fun z : Fin N → ℝ => z i * vectorPartial g i z) :=
    (continuous_apply i).mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  obtain ⟨D,hD⟩ := hK.bddAbove_image hD₀.norm.continuousOn
  let c := max G 0 + 2 * max D 0
  have hc : 0 ≤ c := by positivity
  refine ⟨c ^ 2 * max B 0, by positivity, fun z => ?_⟩
  by_cases hz : z.val ∈ tsupport g
  · have hwB : w z.val ≤ max B 0 := (hB (mem_image_of_mem _ hz)).trans (le_max_left _ _)
    have hgG : |g z.val| ≤ max G 0 := (hG z.val).trans (le_max_left _ _)
    have hdD : |z.val i * vectorPartial g i z.val| ≤ max D 0 :=
      (hD (mem_image_of_mem _ hz)).trans (le_max_left _ _)
    have hwz := hwNonneg z
    have hsum : |z.val i * vectorPartial (fun z => w z * g z ^ 2) i z.val| ≤
        c * w z.val * |g z.val| := by
      rw [vectorPartial_weightedSquare (hw.differentiable (by norm_num) z.val)
        (hg.differentiable (by norm_num) z.val)]
      apply (abs_add_le _ _).trans
      simp only [abs_mul, abs_pow, abs_of_nonneg hwz, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h₁ : (|z.val i| * |vectorPartial w i z.val|) * |g z.val|^2 ≤
          w z.val * (max G 0 * |g z.val|) :=
        mul_le_mul (by simpa only [abs_mul] using hscale z i)
          (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hgG (abs_nonneg _))
          (sq_nonneg _) hwz
      have h₂ : 2 * w z.val * |g z.val| * (|z.val i| * |vectorPartial g i z.val|) ≤
          2 * w z.val * |g z.val| * max D 0 :=
        mul_le_mul_of_nonneg_left (by simpa only [abs_mul] using hdD) (by positivity)
      exact (add_le_add h₁ h₂).trans_eq (by dsimp [c]; ring)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsum 2
    rw [sq_abs, mul_pow, mul_pow, sq_abs] at hsq
    calc
      _ ≤ c^2 * w z.val ^ 2 * g z.val^2 := by simpa only [mul_pow] using hsq
      _ = c^2 * w z.val * (w z.val * g z.val^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwB (sq_nonneg _)) (by positivity)
  · have hg0 := image_eq_zero_of_notMem_tsupport hz
    have hd0 : vectorPartial g i z.val = 0 := by
      simp [vectorPartial, fderiv_of_notMem_tsupport ℝ hz]
    rw [vectorPartial_weightedSquare (hw.differentiable (by norm_num) z.val)
      (hg.differentiable (by norm_num) z.val)]
    simp [hg0, hd0]

private theorem exists_variance_bound_weightedSquare
    {w g : (Fin N → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) (hg : ContDiff ℝ 1 g)
    (hgK : HasCompactSupport g) (hwNonneg : ∀ z : WFin N, 0 ≤ w z.val)
    (hscale : ∀ (z : WFin N) (i : Fin N), |z.val i * vectorPartial w i z.val| ≤ w z.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : WFin N,
      symmetricTestVariance (fun z => w z * g z ^ 2) z.val ≤ C * (w z.val * g z.val ^ 2) := by
  choose C hC hD using fun i => exists_weightedSquare_partial_bound hw hg hgK hwNonneg hscale i
  refine ⟨∑ i, C i, sum_nonneg (fun i _ => hC i), fun z => ?_⟩
  unfold symmetricTestVariance
  rw [sum_mul]
  exact sum_le_sum fun i _ => hD i z

/-- A finite sum of compactly supported weighted squares has local variance
bounded by its value. Each weight is nonnegative on the chamber and its
coordinate logarithmic derivatives are bounded by one. -/
theorem exists_variance_bound_sum_weightedSquares {ι : Type*} [Fintype ι]
    {w g : ι → (Fin N → ℝ) → ℝ}
    (hw : ∀ k, ContDiff ℝ 1 (w k)) (hg : ∀ k, ContDiff ℝ 1 (g k))
    (hgK : ∀ k, HasCompactSupport (g k))
    (hwNonneg : ∀ k (z : WFin N), 0 ≤ w k z.val)
    (hscale : ∀ k (z : WFin N) (i : Fin N), |z.val i * vectorPartial (w k) i z.val| ≤ w k z.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : WFin N,
      symmetricTestVariance (fun z => ∑ k, w k z * g k z ^ 2) z.val ≤
        C * (∑ k, w k z.val * g k z.val ^ 2) := by
  classical
  let f (k : ι) (z : Fin N → ℝ) := w k z * g k z ^ 2
  choose C hC hD using fun k => exists_variance_bound_weightedSquare
    (hw k) (hg k) (hgK k) (hwNonneg k) (hscale k)
  refine ⟨(Fintype.card ι : ℝ) * ∑ k, C k,
    mul_nonneg (by positivity) (sum_nonneg (fun k _ => hC k)), fun z => ?_⟩
  have hf (k : ι) : DifferentiableAt ℝ (f k) z.val :=
    ((hw k).differentiable one_ne_zero _).mul (((hg k).differentiable one_ne_zero _).pow 2)
  have hsum (i : Fin N) : z.val i * vectorPartial (fun z => ∑ k, f k z) i z.val =
      ∑ k, z.val i * vectorPartial (f k) i z.val := by
    rw [vectorPartial_sum hf, mul_sum]
  change symmetricTestVariance (fun z => ∑ k, f k z) z.val ≤ _
  unfold symmetricTestVariance
  simp_rw [hsum]
  calc
    _ ≤ ∑ i : Fin N, (Fintype.card ι : ℝ) * ∑ k, (z.val i * vectorPartial (f k) i z.val)^2 := by
      apply sum_le_sum
      intro i _
      simpa using (sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι))
        (f := fun k => z.val i * vectorPartial (f k) i z.val))
    _ = (Fintype.card ι : ℝ) * ∑ k, symmetricTestVariance (f k) z.val := by
      rw [← mul_sum, Finset.sum_comm]
      rfl
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_sum]
      apply sum_le_sum
      intro k _
      exact (hD k z).trans (mul_le_mul_of_nonneg_right
        (single_le_sum (fun j _ => hC j) (mem_univ k)) (mul_nonneg (hwNonneg k z) (sq_nonneg _)))

end ISDE.Finite
