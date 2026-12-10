module

public import OV.CanonicalProduct

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

/-- The first two derivatives and value at zero. -/
structure Jet (f : ℂ → ℂ) (v d q : ℂ) : Prop where
  value : f 0 = v
  first : HasDerivAt f d 0
  second : HasDerivAt (deriv f) q 0

namespace Jet

/-- Product rule for two-jets of entire functions. -/
theorem mul {f g : ℂ → ℂ} {v d q w e r : ℂ}
    (hf : Jet f v d q) (hg : Jet g w e r)
    (hfe : Differentiable ℂ f) (hge : Differentiable ℂ g) :
    Jet (fun z => f z * g z) (v * w) (d * w + v * e)
      (q * w + 2 * d * e + v * r) := by
  refine ⟨by simp [hf.value, hg.value], ?_, ?_⟩
  · simpa only [hf.value, hg.value] using hf.first.fun_mul hg.first
  · have heq : deriv (fun z => f z * g z) =
        fun z => deriv f z * g z + f z * deriv g z := by
      ext z
      exact deriv_fun_mul (hfe z) (hge z)
    rw [heq]
    convert (hf.second.fun_mul hg.first).fun_add (hf.first.fun_mul hg.second) using 1
    simp only [hf.value, hg.value, hf.first.deriv, hg.first.deriv]
    ring

/-- The exponential of a quadratic, including the prefactor in equation (1). -/
theorem exp_quadratic (b c : ℂ) :
    Jet (fun z : ℂ => Complex.exp (b * z + c * z ^ 2)) 1 b (b ^ 2 + 2 * c) := by
  have hd (z : ℂ) : HasDerivAt (fun z : ℂ => b * z + c * z ^ 2)
      (b + c * (2 * z)) z := by
    convert ((hasDerivAt_id z).const_mul b).fun_add (((hasDerivAt_id z).pow 2).const_mul c) using 1 <;>
      simp
  have heq : deriv (fun z : ℂ => Complex.exp (b * z + c * z ^ 2)) =
      fun z => Complex.exp (b * z + c * z ^ 2) * (b + c * (2 * z)) := by
    ext z
    exact (hd z).cexp.deriv
  refine ⟨by simp, ?_, ?_⟩
  · simpa using (hd 0).cexp
  · rw [heq]
    convert ((hd 0).cexp).fun_mul ((hasDerivAt_const 0 b).add
      (((hasDerivAt_id (0 : ℂ)).const_mul 2).const_mul c)) using 1
    all_goals simp
    ring

theorem linear (a : ℂ) : Jet (fun z : ℂ => 1 - z * a) 1 (-a) 0 := by
  have hd (z : ℂ) : HasDerivAt (fun z : ℂ => 1 - z * a) (-a) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).mul_const a)
  refine ⟨by simp, hd 0, ?_⟩
  have heq : deriv (fun z : ℂ => 1 - z * a) = fun _ => -a := funext fun z => (hd z).deriv
  rw [heq]
  exact hasDerivAt_const _ _

theorem factor_mul (a : ℂ) : Jet (fun z : ℂ => factor (z * a)) 1 0 (-a ^ 2) := by
  have h := (linear a).mul (exp_quadratic a 0) (by fun_prop) (by fun_prop)
  have heq : (fun z : ℂ => factor (z * a)) =
      (fun z : ℂ => (1 - z * a) * Complex.exp (a * z + 0 * z ^ 2)) := by
    ext z
    simp only [factor, zero_mul, add_zero]
    rw [mul_comm a z]
  rw [heq]
  convert h using 1 <;> ring

/-- Two-jet of a finite product of linear factors, with multiplicities retained. -/
theorem polynomial {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    Jet (fun z : ℂ => ∏ i ∈ s, (1 - z * a i)) 1
      (-(∑ i ∈ s, a i)) ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, (a i) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_self]
    exact ⟨rfl, hasDerivAt_const _ _, by simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ)⟩
  | @insert i s hi ih =>
    have h := (linear (a i)).mul ih (by fun_prop) (by fun_prop)
    simp only [prod_insert hi, sum_insert hi]
    convert h using 1 <;> ring

/-- The two-jet of a finite canonical product. -/
theorem canonical {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    Jet (fun z : ℂ => ∏ i ∈ s, factor (z * a i)) 1 0 (-(∑ i ∈ s, (a i) ^ 2)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty, neg_zero]
    exact ⟨rfl, hasDerivAt_const _ _, by simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ)⟩
  | @insert i s hi ih =>
    have h := (factor_mul (a i)).mul ih
      (factor_entire.comp (differentiable_id.mul_const _)) (by unfold factor; fun_prop)
    simp only [prod_insert hi, sum_insert hi]
    convert h using 1 <;> ring

/-- Locally uniform convergence of entire functions carries their two-jets to the limit. -/
theorem of_locallyUniform {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    {v d q : ℕ → ℂ} {v' d' q' : ℂ}
    (hf : ∀ n, Differentiable ℂ (f n)) (hj : ∀ n, Jet (f n) (v n) (d n) (q n))
    (h : TendstoLocallyUniformlyOn f g atTop Set.univ)
    (hv : Tendsto v atTop (𝓝 v')) (hd : Tendsto d atTop (𝓝 d'))
    (hq : Tendsto q atTop (𝓝 q')) : Jet g v' d' q' := by
  have hg : Differentiable ℂ g := by
    rw [← differentiableOn_univ]
    exact h.differentiableOn (.of_forall fun n => (hf n).differentiableOn) isOpen_univ
  have h₁ := h.deriv (.of_forall fun n => (hf n).differentiableOn) isOpen_univ
  have h₂ := h₁.deriv (.of_forall fun n => (hf n).deriv.differentiableOn) isOpen_univ
  have e₀ : g 0 = v' := tendsto_nhds_unique
    ((h.tendsto_at (Set.mem_univ 0)).congr (fun n => (hj n).value)) hv
  have e₁ : deriv g 0 = d' := tendsto_nhds_unique
    ((h₁.tendsto_at (Set.mem_univ 0)).congr (fun n => (hj n).first.deriv)) hd
  have e₂ : deriv (deriv g) 0 = q' := tendsto_nhds_unique
    ((h₂.tendsto_at (Set.mem_univ 0)).congr (fun n => (hj n).second.deriv)) hq
  exact ⟨e₀, e₁ ▸ (hg 0).hasDerivAt, e₂ ▸ (hg.deriv 0).hasDerivAt⟩

end Jet

/-- The first canonical derivative vanishes; the second is minus the square sum. -/
theorem canonicalProduct_jet {a : ℕ → ℝ} (ha : Summable (fun i => (a i) ^ 2)) :
    Jet (canonicalProduct a) 1 0 (-(↑(∑' i, (a i) ^ 2) : ℂ)) := by
  have hq : Tendsto (fun n => -(∑ i ∈ range n, (a i : ℂ) ^ 2)) atTop
      (𝓝 (-(↑(∑' i, (a i) ^ 2) : ℂ))) := by
    simpa only [Function.comp_def, Complex.ofReal_sum, Complex.ofReal_pow] using
      ((Complex.continuous_ofReal.tendsto _).comp ha.hasSum.tendsto_sum_nat).neg
  apply Jet.of_locallyUniform (v := fun _ => 1) (d := fun _ => 0)
      (q := fun n => -(∑ i ∈ range n, (a i : ℂ) ^ 2))
      (fun n => by unfold factor; fun_prop)
      (fun n => Jet.canonical (range n) (fun i => (a i : ℂ)))
      (canonicalProduct_tendstoLocallyUniformlyOn ha) tendsto_const_nhds tendsto_const_nhds hq

/-- The two moments encoded in the entire function (1). -/
theorem E_jet (ω : Parameters) :
    Jet (E ω) 1 (-(ω.gamma1 : ℂ)) ((ω.gamma1 : ℂ) ^ 2 - (ω.delta : ℂ)) := by
  have hn : Summable (fun i => (-ω.neg i) ^ 2) := by
    simpa only [neg_sq] using ω.neg_sq_summable
  have h := ((Jet.exp_quadratic (-(ω.gamma1 : ℂ)) (-(ω.gamma2 : ℂ) / 2)).mul
    (canonicalProduct_jet ω.pos_sq_summable) (by fun_prop)
      (canonicalProduct_entire ω.pos_sq_summable)).mul (canonicalProduct_jet hn)
      (by exact ((by fun_prop : Differentiable ℂ (fun z : ℂ =>
        Complex.exp (-(ω.gamma1 : ℂ) * z + -(ω.gamma2 : ℂ) / 2 * z ^ 2))).mul
          (canonicalProduct_entire ω.pos_sq_summable)))
      (canonicalProduct_entire hn)
  have hdelta : (ω.delta : ℂ) = (ω.gamma2 : ℂ) +
      (↑(∑' i, (ω.pos i) ^ 2) : ℂ) + (↑(∑' i, (ω.neg i) ^ 2) : ℂ) := by
    exact_mod_cast ω.delta_eq
  simp only [neg_sq] at h
  convert h using 1
  · ext z
    simp only [E, sub_eq_add_neg, neg_div, neg_mul]
  · ring
  · ring
  · rw [hdelta]
    ring

namespace Tuple

theorem polynomial_jet {N : ℕ} (x : Tuple N) :
    Jet x.polynomial 1 (-(x.sum : ℂ)) ((x.sum : ℂ) ^ 2 - (x.sumSq : ℂ)) := by
  unfold Tuple.polynomial Tuple.sum Tuple.sumSq
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow] using
    Jet.polynomial Finset.univ (fun i => (x.x i : ℂ))

end Tuple

/-- Locally uniform convergence in (5) forces convergence of the sum and sum of squares. -/
theorem Converges.moments {size : ℕ → ℕ} {x : (N : ℕ) → Tuple (size N)} {ω : Parameters}
    (h : Converges x ω) :
    Tendsto (fun N => (x N).sum) atTop (𝓝 ω.gamma1) ∧
    Tendsto (fun N => (x N).sumSq) atTop (𝓝 ω.delta) := by
  have h₁ := h.deriv (.of_forall fun N => (x N).polynomial_entire.differentiableOn) isOpen_univ
  have h₂ := h₁.deriv
    (.of_forall fun N => (x N).polynomial_entire.deriv.differentiableOn) isOpen_univ
  have hd : Tendsto (fun N => -((x N).sum : ℂ)) atTop (𝓝 (-(ω.gamma1 : ℂ))) := by
    simpa only [Function.comp_apply, (x _).polynomial_jet.first.deriv, (E_jet ω).first.deriv]
      using h₁.tendsto_at (Set.mem_univ 0)
  have hq : Tendsto (fun N => ((x N).sum : ℂ) ^ 2 - ((x N).sumSq : ℂ)) atTop
      (𝓝 ((ω.gamma1 : ℂ) ^ 2 - (ω.delta : ℂ))) := by
    simpa only [Function.comp_apply, (x _).polynomial_jet.second.deriv, (E_jet ω).second.deriv]
      using h₂.tendsto_at (Set.mem_univ 0)
  have hs : Tendsto (fun N => ((x N).sum : ℂ)) atTop (𝓝 (ω.gamma1 : ℂ)) := by
    simpa only [neg_neg] using hd.neg
  refine ⟨?_, ?_⟩
  · simpa only [Complex.ofReal_re, Function.comp_def] using (Complex.continuous_re.tendsto _).comp hs
  · have ht := (Complex.continuous_re.tendsto _).comp ((hs.pow 2).sub hq)
    simpa only [Function.comp_def, sub_sub_cancel, Complex.ofReal_re] using ht

end OV
