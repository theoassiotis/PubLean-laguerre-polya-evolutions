module

public import HuaPickrell.AdditivePaths
public import HuaPickrell.VandermondeGenerator
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! Differential identities for the inverse-Vandermonde noncollision barrier. -/

public section

open Filter Set
open scoped BigOperators Topology

namespace HuaPickrell

variable {n : ℕ}

private theorem gap_hasDerivAt_update (x : Fin n → ℝ) (i k j : Fin n) (t : ℝ) :
    HasDerivAt (fun u => Function.update x i u j - Function.update x i u k)
      ((if j = i then 1 else 0) - (if k = i then 1 else 0)) t := by
  classical
  have hd (l : Fin n) : HasDerivAt (fun u => Function.update x i u l)
      (if l = i then 1 else 0) t := by
    by_cases h : l = i
    · subst l
      simpa [Function.update_self] using hasDerivAt_id' t
    · simpa [Function.update_of_ne h, h] using hasDerivAt_const t (x l)
  exact (hd j).sub (hd k)

private theorem logDeriv_vandermonde_update (x : Chamber n) (hx : Strict x) (i : Fin n) :
    logDeriv (fun t => vandermonde (Function.update x.val i t)) (x.val i) =
      ∑ j ∈ Finset.univ.erase i, (1 : ℝ) / (x.val i - x.val j) := by
  classical
  let F (k j : Fin n) (t : ℝ) := Function.update x.val i t j - Function.update x.val i t k
  let H (k : Fin n) (t : ℝ) := ∏ j ∈ Finset.univ.filter (k < ·), F k j t
  have hu : Function.update x.val i (x.val i) = x.val := Function.update_eq_self i x.val
  have hF (k j : Fin n) (hkj : k < j) : F k j (x.val i) ≠ 0 := by
    dsimp only [F]
    rw [hu]
    exact sub_ne_zero.mpr (hx hkj).ne'
  have hH (k : Fin n) : H k (x.val i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => hF k j (Finset.mem_filter.mp hj).2
  have hHd (k : Fin n) : DifferentiableAt ℝ (H k) (x.val i) :=
    (HasDerivAt.fun_finsetProd (u := Finset.univ.filter (k < ·)) (f := F k)
      (fun j _ => gap_hasDerivAt_update x.val i k j (x.val i))).differentiableAt
  have hrow (k : Fin n) :
      logDeriv (H k) (x.val i) = ∑ j ∈ Finset.univ.filter (k < ·),
        ((if j = i then 1 else 0) - (if k = i then 1 else 0)) / (x.val j - x.val k) := by
    dsimp only [H]
    rw [logDeriv_fun_prod (fun j hj => hF k j (Finset.mem_filter.mp hj).2)
      (fun j _ => (gap_hasDerivAt_update x.val i k j (x.val i)).differentiableAt)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [logDeriv_apply, (gap_hasDerivAt_update x.val i k j (x.val i)).deriv]
    dsimp only [F]
    rw [hu]
  change logDeriv (fun t => ∏ k : Fin n, H k t) (x.val i) = _
  rw [logDeriv_fun_prod (fun k _ => hH k) (fun k _ => hHd k)]
  simp_rw [hrow, sub_div, Finset.sum_sub_distrib]
  have hplus (k : Fin n) :
      (∑ j ∈ Finset.univ.filter (k < ·), ((if j = i then 1 else 0) : ℝ) /
        (x.val j - x.val k)) = if k < i then 1 / (x.val i - x.val k) else 0 := by
    simp_rw [ite_div, zero_div]
    rw [Finset.sum_ite_eq']
    simp
  have hminus (k : Fin n) :
      (∑ j ∈ Finset.univ.filter (k < ·), ((if k = i then 1 else 0) : ℝ) /
        (x.val j - x.val k)) =
      if k = i then ∑ j ∈ Finset.univ.filter (i < ·), 1 / (x.val j - x.val i) else 0 := by
    by_cases h : k = i
    · subst k
      simp
    · simp [h]
  simp_rw [hplus, hminus]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ← Finset.sum_filter,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [show ∀ j : Fin n, -(1 / (x.val j - x.val i)) = 1 / (x.val i - x.val j) by
    intro j
    rw [← neg_sub (x.val j) (x.val i), div_neg]]
  have hsets : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    exact (lt_asymm (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hj').2)
  have he : (Finset.univ.filter (· < i)) ∪ (Finset.univ.filter (i < ·)) = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    exact ⟨fun h => h.elim ne_of_lt (fun h => ne_of_gt h), lt_or_gt_of_ne⟩
  rw [← Finset.sum_union hsets, he]

/-- The coordinate derivative of the Vandermonde is its value times the reciprocal drift
divided by two. -/
theorem deriv_vandermonde_update (x : Chamber n) (hx : Strict x) (i : Fin n) :
    deriv (fun t => vandermonde (Function.update x.val i t)) (x.val i) =
      (reciprocalDrift i x.val / 2) * vandermonde x.val := by
  have h := logDeriv_vandermonde_update x hx i
  rw [logDeriv_apply, Function.update_eq_self, div_eq_iff (vandermonde_pos_of_strictMono hx).ne'] at h
  rw [h, reciprocalDrift, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem contDiff_vandermonde_update (x : Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ 2 (fun t => vandermonde (Function.update x i t)) := by
  classical
  have hu (j : Fin n) : ContDiff ℝ 2 (fun t : ℝ => Function.update x i t j) := by
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      exact contDiff_id
    · simp only [Function.update_of_ne h]
      exact contDiff_const
  unfold vandermonde
  exact contDiff_prod fun k _ => contDiff_prod fun j _ => (hu j).sub (hu k)

private theorem deriv_deriv_inverse {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x : ℝ}
    (hx : f x ≠ 0) :
    deriv (deriv (fun t => (f t)⁻¹)) x =
      2 * (deriv f x) ^ 2 / (f x) ^ 3 - deriv (deriv f) x / (f x) ^ 2 := by
  have hdiff := hf.differentiable (by norm_num)
  have he : deriv (fun t => (f t)⁻¹) =ᶠ[𝓝 x] fun t => -deriv f t / (f t) ^ 2 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hx] with t ht
    exact deriv_fun_inv'' (hdiff t) ht
  rw [he.deriv_eq]
  have hd := (hdiff x).hasDerivAt
  have hd' := (hf.differentiable_deriv_two x).hasDerivAt
  have h := (hd'.neg.div (hd.pow 2) (pow_ne_zero _ hx)).deriv
  change deriv (fun t => -deriv f t / (f t) ^ 2) x = _ at h
  rw [h]
  simp only [Pi.pow_apply, Pi.neg_apply, Nat.reduceSub, pow_one]
  field_simp [hx]
  ring

/-- The singular contributions to the additive generator of the inverse Vandermonde
cancel. The only remaining term involves the bounded pair quotient of the regular drift. -/
theorem additiveGenerator_inverse_vandermonde (s : ℂ) (x : Chamber n) (hx : Strict x) :
    (∑ i, (deriv (deriv (fun t => (vandermonde (Function.update x.val i t))⁻¹)) (x.val i) +
      additiveParticleDrift s i x * deriv
        (fun t => (vandermonde (Function.update x.val i t))⁻¹) (x.val i))) =
    -(vandermonde x.val)⁻¹ / 2 * ∑ i, lampertiRemainder s n i x.val * reciprocalDrift i x.val := by
  classical
  let V := vandermonde x.val
  have hV : V ≠ 0 := (vandermonde_pos_of_strictMono hx).ne'
  let f (i : Fin n) (t : ℝ) := vandermonde (Function.update x.val i t)
  have h0 (i : Fin n) : f i (x.val i) = V := by
    simp only [f, Function.update_eq_self, V]
  have hcont (i : Fin n) : ContDiff ℝ 2 (f i) := contDiff_vandermonde_update x.val i
  have hD (i : Fin n) : deriv (f i) (x.val i) = (reciprocalDrift i x.val / 2) * V :=
    deriv_vandermonde_update x hx i
  have hterm (i : Fin n) :
      deriv (deriv (fun t => (f i t)⁻¹)) (x.val i) +
        additiveParticleDrift s i x * deriv (fun t => (f i t)⁻¹) (x.val i) =
      -deriv (deriv (f i)) (x.val i) / V ^ 2 -
        V⁻¹ / 2 * (lampertiRemainder s n i x.val * reciprocalDrift i x.val) := by
    have hne : f i (x.val i) ≠ 0 := (h0 i) ▸ hV
    rw [deriv_deriv_inverse (hcont i) hne,
      deriv_fun_inv'' ((hcont i).differentiable (by norm_num) _) hne, h0 i, hD i, additiveParticleDrift]
    field_simp [hV]
    ring
  change (∑ i, (deriv (deriv (fun t => (f i t)⁻¹)) (x.val i) +
    additiveParticleDrift s i x * deriv (fun t => (f i t)⁻¹) (x.val i))) = _
  simp_rw [hterm]
  have hsum : (∑ i, deriv (deriv (f i)) (x.val i)) = 0 := laplacian_vandermonde x.val
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_neg_distrib, hsum,
    neg_zero, zero_div, ← Finset.mul_sum]
  ring

/-- The inverse Vandermonde satisfies a uniform linear generator bound on the strict chamber. -/
theorem additiveGenerator_inverse_vandermonde_bound (s : ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Chamber n, Strict x →
      |∑ i, (deriv (deriv (fun t => (vandermonde (Function.update x.val i t))⁻¹)) (x.val i) +
        additiveParticleDrift s i x * deriv (fun t => (vandermonde (Function.update x.val i t))⁻¹)
          (x.val i))| ≤ C * (vandermonde x.val)⁻¹ := by
  obtain ⟨C, hC, hBound⟩ := exists_lampertiRemainder_reciprocal_bound s n
  refine ⟨C / 2, by positivity, fun x hx => ?_⟩
  have hV := (vandermonde_pos_of_strictMono hx).le
  rw [additiveGenerator_inverse_vandermonde s x hx, abs_mul, abs_div, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr hV), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ (vandermonde x.val)⁻¹ / 2 * C :=
      mul_le_mul_of_nonneg_left (hBound x.val) (by positivity)
    _ = _ := by ring

private theorem deriv_deriv_log {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x : ℝ}
    (hx : f x ≠ 0) :
    deriv (deriv (fun t => Real.log (f t))) x =
      deriv (deriv f) x / (f x) - (deriv f x / f x) ^ 2 := by
  have hd := hf.differentiable (by norm_num)
  have he : deriv (fun t => Real.log (f t)) =ᶠ[𝓝 x] fun t => deriv f t / f t := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hx] with t ht
    exact ((hd t).hasDerivAt.log ht).deriv
  rw [he.deriv_eq]
  have h := ((hf.differentiable_deriv_two x).hasDerivAt.div (hd x).hasDerivAt hx).deriv
  change deriv (fun t => deriv f t / f t) x = _ at h
  rw [h]
  field_simp [hx]

/-- Log Vandermonde has a uniform lower drift bound in the open chamber.
The reciprocal contribution is a sum of squares, and pair symmetry controls the remainder. -/
theorem additiveGenerator_log_vandermonde_lower (s : ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Chamber n, Strict x →
      -C ≤ ∑ i, (deriv (deriv (fun t => Real.log
          (vandermonde (Function.update x.val i t)))) (x.val i) +
        additiveParticleDrift s i x * deriv
          (fun t => Real.log (vandermonde (Function.update x.val i t))) (x.val i)) := by
  obtain ⟨C, hC, hB⟩ := exists_lampertiRemainder_reciprocal_bound s n
  refine ⟨C / 2, by positivity, fun x hx => ?_⟩
  let V := vandermonde x.val
  have hV : V ≠ 0 := (vandermonde_pos_of_strictMono hx).ne'
  let f (i : Fin n) (t : ℝ) := vandermonde (Function.update x.val i t)
  have h0 (i : Fin n) : f i (x.val i) = V := by simp only [f, Function.update_eq_self, V]
  have hcont (i : Fin n) : ContDiff ℝ 2 (f i) := contDiff_vandermonde_update x.val i
  have hD (i : Fin n) : deriv (f i) (x.val i) = (reciprocalDrift i x.val / 2) * V :=
    deriv_vandermonde_update x hx i
  have hterm (i : Fin n) :
      deriv (deriv (fun t => Real.log (f i t))) (x.val i) +
        additiveParticleDrift s i x * deriv (fun t => Real.log (f i t)) (x.val i) =
      deriv (deriv (f i)) (x.val i) / V + (reciprocalDrift i x.val / 2) ^ 2 +
        (lampertiRemainder s n i x.val * reciprocalDrift i x.val) / 2 := by
    have hne : f i (x.val i) ≠ 0 := (h0 i) ▸ hV
    have hlog := (((hcont i).differentiable (by norm_num) (x.val i)).hasDerivAt.log hne).deriv
    rw [deriv_deriv_log (hcont i) hne, hlog, h0 i, hD i, additiveParticleDrift]
    field_simp [hV]
    ring
  change -(C / 2) ≤ ∑ i, (deriv (deriv (fun t => Real.log (f i t))) (x.val i) +
    additiveParticleDrift s i x * deriv (fun t => Real.log (f i t)) (x.val i))
  simp_rw [hterm]
  have hsum : (∑ i, deriv (deriv (f i)) (x.val i)) = 0 := laplacian_vandermonde x.val
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, hsum, zero_div, zero_add,
    ← Finset.sum_div]
  have hnon : 0 ≤ ∑ i, (reciprocalDrift i x.val / 2) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb := (abs_le.mp (hB x.val)).1
  linarith only [hnon, hb]

/-- The radial Itô drift has linear growth in the squared radius on the open chamber. -/
theorem additive_radialDrift_le (s : ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Chamber n, Strict x →
      2 * (n : ℝ) + 2 * (∑ i, x.val i * additiveParticleDrift s i x) ≤
        C * (1 + ∑ i, x.val i ^ 2) := by
  classical
  choose M hM using exists_bound_lampertiRemainder s n
  let C : ℝ := 2 * (n : ℝ) ^ 2 + 2 * ∑ i, |M i|
  have hMsum : 0 ≤ ∑ i, |M i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, by positivity, fun x hx => ?_⟩
  let S := ∑ i, x.val i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB (i : Fin n) : x.val i * lampertiRemainder s n i x.val ≤ |M i| * (1 + S) := by
    have hxi : x.val i ^ 2 ≤ S :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x.val j)) (Finset.mem_univ i)
    have hi : |x.val i| ≤ 1 + S := by
      nlinarith only [hxi, sq_nonneg (|x.val i| - 1 / 2), sq_abs (x.val i)]
    calc
      _ ≤ |x.val i * lampertiRemainder s n i x.val| := le_abs_self _
      _ = |lampertiRemainder s n i x.val| * |x.val i| := by rw [abs_mul, mul_comm]
      _ ≤ |M i| * (1 + S) := mul_le_mul ((hM i x.val).trans (le_abs_self _)) hi
        (abs_nonneg _) (abs_nonneg _)
  have hBS : (∑ i, x.val i * lampertiRemainder s n i x.val) ≤ (∑ i, |M i|) * (1 + S) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hB i
  simp_rw [additiveParticleDrift, mul_add, Finset.sum_add_distrib]
  rw [sum_mul_reciprocalDrift x hx]
  change _ ≤ C * 1 + C * S
  unfold C
  have hpos : 0 ≤ (n : ℝ) ^ 2 * S := mul_nonneg (sq_nonneg _) hS
  nlinarith only [hBS, hpos]

end HuaPickrell
