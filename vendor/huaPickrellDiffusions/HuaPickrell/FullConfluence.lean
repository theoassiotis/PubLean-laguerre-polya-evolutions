module

public import HuaPickrell.FiniteFeller
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! Higher divided differences and the full-collision determinant limit. -/

@[expose] public section

open Filter Set Polynomial
open scoped BigOperators Topology

namespace HuaPickrell
namespace FullConfluence

set_option backward.isDefEq.respectTransparency false

/-- Repeated Rolle's theorem, with the witness kept in the span of the ordered zeros. -/
theorem exists_iteratedDeriv_eq_zero_of_ordered_zeros (m : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (m : ℕ) f) (x : Fin (m + 1) → ℝ) (hx : StrictMono x)
    (hzero : ∀ i, f (x i) = 0) :
    ∃ c ∈ Icc (x 0) (x (Fin.last m)), iteratedDeriv m f c = 0 := by
  induction m generalizing f with
  | zero => exact ⟨x 0, ⟨le_rfl, le_rfl⟩, hzero 0⟩
  | succ m ih =>
    have hrolle (i : Fin (m + 1)) :
        ∃ c ∈ Ioo (x i.castSucc) (x i.succ), deriv f c = 0 :=
      exists_deriv_eq_zero (hx i.castSucc_lt_succ) hf.continuous.continuousOn
        ((hzero i.castSucc).trans (hzero i.succ).symm)
    choose y hy hyzero using hrolle
    have hymono : StrictMono y := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact (hy i.castSucc).2.trans (hy i.succ).1
    have hfd : ContDiff ℝ (m : ℕ) (deriv f) := by
      apply hf.deriv'
    obtain ⟨c, hc, hz⟩ := ih (deriv f) hfd y hymono hyzero
    refine ⟨c, ⟨?_, ?_⟩, ?_⟩
    · exact (hy 0).1.le.trans hc.1
    · exact hc.2.trans (hy (Fin.last m)).2.le
    · simpa only [iteratedDeriv_succ'] using hz

theorem iteratedDeriv_polynomial (m : ℕ) (P : ℝ[X]) :
    iteratedDeriv m (fun u => P.eval u) = fun u => ((Polynomial.derivative^[m]) P).eval u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun u => Polynomial.deriv _

theorem iterate_derivative_eq_top_coefficient {m : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ m) :
    (Polynomial.derivative^[m]) P = Polynomial.C ((m.factorial : ℝ) * P.coeff m) := by
  ext k
  rw [Polynomial.coeff_iterate_derivative]
  by_cases hk : k = 0
  · subst k
    simp [Nat.descFactorial_self]
  · have hmk : P.natDegree < k + m := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hmk]
    simp [hk]

theorem contDiff_polynomial (m : ℕ) (P : ℝ[X]) :
    ContDiff ℝ (m : ℕ) (fun u => P.eval u) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using hP.add hQ
  | monomial k a =>
    simpa using (contDiff_const.mul (contDiff_id.pow k) :
      ContDiff ℝ (m : ℕ) (fun u : ℝ => a * u ^ k))

/-- The highest interpolation coefficient is a derivative at a point in the node span. -/
theorem exists_iteratedDeriv_eq_factorial_coefficient (m : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (m : ℕ) f) (x : Fin (m + 1) → ℝ) (hx : StrictMono x)
    (P : ℝ[X]) (hP : P.natDegree ≤ m) (hinterpolate : ∀ i, P.eval (x i) = f (x i)) :
    ∃ c ∈ Icc (x 0) (x (Fin.last m)),
      iteratedDeriv m f c = (m.factorial : ℝ) * P.coeff m := by
  have hPc := contDiff_polynomial m P
  obtain ⟨c, hc, he⟩ := exists_iteratedDeriv_eq_zero_of_ordered_zeros m
    (fun u => f u - P.eval u) (hf.sub hPc) x hx (fun i => by rw [hinterpolate i]; ring)
  refine ⟨c, hc, ?_⟩
  change iteratedDeriv m (f - fun u => P.eval u) c = 0 at he
  rw [iteratedDeriv_sub hf.contDiffAt hPc.contDiffAt, iteratedDeriv_polynomial,
    iterate_derivative_eq_top_coefficient P hP] at he
  simpa only [Polynomial.eval_C] using sub_eq_zero.mp he

noncomputable def newtonPolynomial {n : ℕ} (x : Fin n → ℝ) (k : Fin n) : ℝ[X] :=
  ∏ l ∈ Finset.univ.filter (· < k), (Polynomial.X - Polynomial.C (x l))

theorem eval_newtonPolynomial {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (u : ℝ) :
    (newtonPolynomial x k).eval u = newtonBasis x k u := by
  simp [newtonPolynomial, newtonBasis, Polynomial.eval_prod]

theorem newtonPolynomial_monic {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    (newtonPolynomial x k).Monic :=
  Polynomial.monic_prod_X_sub_C _ _

theorem natDegree_newtonPolynomial {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    (newtonPolynomial x k).natDegree = k.val := by
  rw [newtonPolynomial, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  change (Finset.univ.filter (· < k)).card = k.val
  rw [show Finset.univ.filter (· < k) = Finset.Iio k by ext; simp, Fin.card_Iio]

noncomputable def newtonPrefixPolynomial {n : ℕ} (x : Fin n → ℝ)
    (b : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  ∑ k ∈ Finset.univ.filter (· ≤ i), Polynomial.C (b k) * newtonPolynomial x k

theorem natDegree_newtonPrefixPolynomial {n : ℕ} (x : Fin n → ℝ)
    (b : Fin n → ℝ) (i : Fin n) : (newtonPrefixPolynomial x b i).natDegree ≤ i.val := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((natDegree_newtonPolynomial x k).le.trans (Finset.mem_filter.mp hk).2)

theorem coeff_newtonPrefixPolynomial {n : ℕ} (x : Fin n → ℝ)
    (b : Fin n → ℝ) (i : Fin n) : (newtonPrefixPolynomial x b i).coeff i.val = b i := by
  classical
  unfold newtonPrefixPolynomial
  rw [Polynomial.finsetSum_coeff]
  have hterm (k : Fin n) (hk : k ∈ Finset.univ.filter (· ≤ i)) :
      (Polynomial.C (b k) * newtonPolynomial x k).coeff i.val = if k = i then b i else 0 := by
    rw [Polynomial.coeff_C_mul]
    by_cases hki : k = i
    · subst k
      rw [← natDegree_newtonPolynomial x i, Polynomial.coeff_natDegree,
        (newtonPolynomial_monic x i).leadingCoeff]
      simp
    · have hlt : k.val < i.val := lt_of_le_of_ne (Finset.mem_filter.mp hk).2
        (fun he => hki (Fin.ext he))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_newtonPolynomial]; exact hlt)]
      simp [hki]
  rw [Finset.sum_congr rfl hterm]
  simp

theorem eval_newtonPrefixPolynomial_of_interpolation {n : ℕ}
    (x : Fin n → ℝ) (b : Fin n → ℝ) (f : ℝ → ℝ)
    (hinterpolate : ∀ r, (∑ k, newtonBasis x k (x r) * b k) = f (x r))
    (i j : Fin n) (hji : j ≤ i) :
    (newtonPrefixPolynomial x b i).eval (x j) = f (x j) := by
  classical
  rw [← hinterpolate j]
  simp only [newtonPrefixPolynomial, Polynomial.eval_finsetSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hki : k ≤ i
  · simp only [hki, ite_true]
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_newtonPolynomial]
    ring
  · have hjk : j < k := lt_of_le_of_lt hji (lt_of_not_ge hki)
    have hz := newtonEvaluation_isLowerTriangular x hjk
    change newtonBasis x k (x j) = 0 at hz
    simp [hki, hz]

/-- A canonical Newton coefficient equals the normalized derivative at an intermediate point. -/
theorem newtonCoefficients_meanValue {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (hx : StrictMono x) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, ContDiff ℝ (n - 1 : ℕ) (f j)) (i j : Fin n) :
    ∃ c ∈ Icc (x 0) (x i),
      newtonCoefficients x (fun r k => f k (x r)) i j =
        (i.val.factorial : ℝ)⁻¹ * iteratedDeriv i.val (f j) c := by
  let C := newtonCoefficients x (fun r k => f k (x r))
  have hΔ : vandermonde x ≠ 0 := (vandermonde_pos_of_strict ⟨x, hx.monotone⟩ hx).ne'
  have hint (r : Fin n) : (∑ k, newtonBasis x k (x r) * C k j) = f j (x r) :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M r j)
      (newtonCoefficients_interpolate x (fun r k => f k (x r)) hΔ)
  let e : Fin (i.val + 1) → Fin n := Fin.castLE (Nat.succ_le_of_lt i.isLt)
  have hemono : StrictMono e := fun _ _ h => h
  let P := newtonPrefixPolynomial x (fun k => C k j) i
  have hfi : ContDiff ℝ (i.val : ℕ) (f j) :=
    (hf j).of_le (by exact_mod_cast (show i.val ≤ n - 1 by omega))
  obtain ⟨c, hc, hderiv⟩ := exists_iteratedDeriv_eq_factorial_coefficient i.val (f j) hfi
    (fun r => x (e r)) (hx.comp hemono) P (natDegree_newtonPrefixPolynomial x _ i)
    (fun r => eval_newtonPrefixPolynomial_of_interpolation x _ (f j) hint i (e r)
      (show e r ≤ i from by change r.val ≤ i.val; omega))
  have he0 : e 0 = 0 := Fin.ext rfl
  have helast : e (Fin.last i.val) = i := Fin.ext rfl
  rw [he0, helast] at hc
  rw [coeff_newtonPrefixPolynomial] at hderiv
  refine ⟨c, hc, ?_⟩
  change C i j = _
  rw [hderiv]
  field_simp

/-- Arbitrarily unequal shrinking gaps cause no loss in the higher divided-difference limit. -/
theorem tendsto_newtonCoefficients_full_collision {n : ℕ} [NeZero n] {A : Type*}
    (L : Filter A) (x : A → Fin n → ℝ) (z : ℝ)
    (hx : ∀ i, Tendsto (fun a => x a i) L (𝓝 z))
    (hstrict : ∀ᶠ a in L, StrictMono (x a)) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, ContDiff ℝ (n - 1 : ℕ) (f j)) (i j : Fin n) :
    Tendsto (fun a => newtonCoefficients (x a) (fun r k => f k (x a r)) i j) L
      (𝓝 ((i.val.factorial : ℝ)⁻¹ * iteratedDeriv i.val (f j) z)) := by
  classical
  have hm (a : A) : ∃ c : ℝ, StrictMono (x a) →
      c ∈ Icc (x a 0) (x a i) ∧
      newtonCoefficients (x a) (fun r k => f k (x a r)) i j =
        (i.val.factorial : ℝ)⁻¹ * iteratedDeriv i.val (f j) c := by
    by_cases ha : StrictMono (x a)
    · obtain ⟨c, hc, he⟩ := newtonCoefficients_meanValue (x a) ha f hf i j
      exact ⟨c, fun _ => ⟨hc, he⟩⟩
    · exact ⟨z, fun h => False.elim (ha h)⟩
  choose c hc using hm
  have hlower : ∀ᶠ a in L, x a 0 ≤ c a := hstrict.mono fun a ha => (hc a ha).1.1
  have hupper : ∀ᶠ a in L, c a ≤ x a i := hstrict.mono fun a ha => (hc a ha).1.2
  have hct : Tendsto c L (𝓝 z) := (hx 0).squeeze' (hx i) hlower hupper
  have hfi : ContDiff ℝ (i.val : ℕ) (f j) :=
    (hf j).of_le (by exact_mod_cast (show i.val ≤ n - 1 by omega))
  have ht := (hfi.continuous_iteratedDeriv' i.val).tendsto z |>.comp hct
  apply (ht.const_mul ((i.val.factorial : ℝ)⁻¹)).congr'
  filter_upwards [hstrict] with a ha
  exact (hc a ha).2.symm

/-- The genuine full-collision Vandermonde quotient limit for smooth scalar rows.
The coordinates may approach at unrelated rates; all derivative factorials are retained. -/
theorem tendsto_normalized_det_full_collision {n : ℕ} [NeZero n] {A : Type*}
    (L : Filter A) (x : A → Fin n → ℝ) (z : ℝ)
    (hx : ∀ i, Tendsto (fun a => x a i) L (𝓝 z))
    (hstrict : ∀ᶠ a in L, StrictMono (x a)) (f : Fin n → ℝ → ℝ)
    (hf : ∀ j, ContDiff ℝ (n - 1 : ℕ) (f j)) :
    Tendsto (fun a => (Matrix.of (fun i j => f j (x a i))).det / vandermonde (x a)) L
      (𝓝 ((∏ i : Fin n, (i.val.factorial : ℝ)⁻¹) * (confluentDerivativeMatrix f z).det)) := by
  apply tendsto_normalized_det_of_newtonCoefficients_limits L x
    (fun a i j => f j (x a i)) (confluentDerivativeMatrix f z)
  · filter_upwards [hstrict] with a ha
    exact (vandermonde_pos_of_strict ⟨x a, ha.monotone⟩ ha).ne'
  · intro i j
    exact tendsto_newtonCoefficients_full_collision L x z hx hstrict f hf i j

/-- Full confluence as a limit within the strict ascending chamber. -/
theorem tendsto_normalized_det_full_collision_nhds {n : ℕ} [NeZero n]
    (z : ℝ) (f : Fin n → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ (n - 1 : ℕ) (f j)) :
    Tendsto (fun x : Fin n → ℝ => (Matrix.of (fun i j => f j (x i))).det / vandermonde x)
      (𝓝[{x : Fin n → ℝ | StrictMono x}] (fun _ => z))
      (𝓝 ((∏ i : Fin n, (i.val.factorial : ℝ)⁻¹) * (confluentDerivativeMatrix f z).det)) := by
  apply tendsto_normalized_det_full_collision _ id z
  · intro i
    exact (continuous_apply i).tendsto (fun _ => z) |>.mono_left nhdsWithin_le_nhds
  · exact self_mem_nhdsWithin
  · exact hf

end FullConfluence
end HuaPickrell
