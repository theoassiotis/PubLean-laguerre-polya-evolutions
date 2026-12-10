module

public import OrbitalBeta.Foundations.CompactMomentUniqueness
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Uniqueness of bounded real laws from their generalized Stieltjes transforms. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace OrbitalBeta.Foundations

private def stieltjesMoment (μ : Measure ℝ) (p : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x, x ^ n * (1 - t*x) ^ (-(p + n)) ∂μ

private theorem kernel_base_bound {C T t x : ℝ} (hC : 0 ≤ C) (_hT : 0 < T)
    (hTC : T*C ≤ 1/2) (ht : |t| < T) (hx : |x| ≤ C) :
    (1/2 : ℝ) ≤ 1-t*x := by
  have h := mul_le_mul_of_nonneg_right ht.le hC
  have h' := mul_le_mul_of_nonneg_left hx (abs_nonneg t)
  have hab : |t*x| ≤ 1/2 := by rw [abs_mul]; exact h'.trans (h.trans hTC)
  linarith [le_abs_self (t*x)]

private theorem integrable_stieltjesMoment {μ : Measure ℝ} [IsFiniteMeasure μ]
    {C T p t : ℝ} (hC : 0 ≤ C) (hT : 0 < T) (hTC : T*C ≤ 1/2)
    (hμ : ∀ᵐ x ∂μ, |x| ≤ C) (hp : 0 < p) (ht : |t| < T) (n : ℕ) :
    Integrable (fun x : ℝ => x^n * (1-t*x)^(-(p+n))) μ := by
  apply (integrable_const (C^n * (1/2 : ℝ)^(-(p+n)))).mono' (by fun_prop)
  filter_upwards [hμ] with x hx
  have hb := kernel_base_bound hC hT hTC ht hx
  rw [norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx n)
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hb (by have := Nat.cast_nonneg (α := ℝ) n; linarith))
    (Real.rpow_nonneg (by linarith) _) (pow_nonneg hC n)

private theorem hasDerivAt_stieltjesMoment {μ : Measure ℝ} [IsFiniteMeasure μ]
    {C T p t : ℝ} (hC : 0 ≤ C) (hT : 0 < T) (hTC : T*C ≤ 1/2)
    (hμ : ∀ᵐ x ∂μ, |x| ≤ C) (hp : 0 < p) (ht : |t| < T) (n : ℕ) :
    HasDerivAt (stieltjesMoment μ p n)
      ((p+n) * stieltjesMoment μ p (n+1) t) t := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : ∀ᵐ x ∂μ, ∀ u ∈ Set.Ioo (-T) T,
      HasDerivAt (fun u : ℝ => x^n * (1-u*x)^(-(p+n)))
        ((p+n)*x^(n+1)*(1-u*x)^(-(p+(n+1)))) u := by
    filter_upwards [hμ] with x hx u hu
    have hb := kernel_base_bound hC hT hTC (abs_lt.mpr hu) hx
    have hd := (((hasDerivAt_id u).mul_const x).const_sub 1).rpow_const
      (p := -(p+n)) (Or.inl (by change 1-u*x ≠ 0; linarith))
    have hd' := hd.const_mul (x^n)
    dsimp only [id] at hd'
    convert hd' using 1
    rw [show -(p+((n : ℝ)+1)) = -(p+n)-1 by ring, pow_succ]
    ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x : ℝ => x^n*(1-u*x)^(-(p+n)))
    (F' := fun u x : ℝ => (p+n)*x^(n+1)*(1-u*x)^(-(p+(n+1))))
    (bound := fun _ : ℝ => (p+n)*C^(n+1)*(1/2 : ℝ)^(-(p+(n+1))))
    (s := Set.Ioo (-T) T) (isOpen_Ioo.mem_nhds (abs_lt.mp ht))
    (Filter.Eventually.of_forall (fun u => by fun_prop))
    (integrable_stieltjesMoment hC hT hTC hμ hp ht n)
    (by fun_prop) ?_ (integrable_const _) hd
  · convert! h.2 using 1
    simp [stieltjesMoment, integral_const_mul, mul_assoc, Nat.cast_add, Nat.cast_one]
  · filter_upwards [hμ] with x hx u hu
    have hb := kernel_base_bound hC hT hTC (abs_lt.mpr hu) hx
    simp only [norm_mul, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (show 0 ≤ p+n by positivity),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1-u*x) _)]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity)
    · exact Real.rpow_le_rpow_of_nonpos (by norm_num) hb (by linarith)
    · exact Real.rpow_nonneg (by linarith) _
    · positivity

/-- The normalized generalized Stieltjes transform determines a bounded law.
Only a one-sided interval of transform parameters near zero is required. -/
theorem probabilityMeasure_eq_of_normalized_stieltjes {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C T p : ℝ}
    (hC : 0 ≤ C) (hT : 0 < T) (hTC : T*C ≤ 1/2)
    (hμ : ∀ᵐ x ∂μ, |x| ≤ C) (hν : ∀ᵐ x ∂ν, |x| ≤ C) (hp : 0 < p)
    (heq : ∀ t ∈ Set.Ioo 0 T,
      (∫ x, (1-t*x)^(-p) ∂μ) = ∫ x, (1-t*x)^(-p) ∂ν) : μ = ν := by
  have hm : ∀ n t, t ∈ Set.Ioo 0 T → stieltjesMoment μ p n t = stieltjesMoment ν p n t := by
    intro n
    induction n with
    | zero => simpa [stieltjesMoment] using heq
    | succ n ih =>
      intro t ht
      have hat : |t| < T := by rw [abs_of_pos ht.1]; exact ht.2
      have hderμ := hasDerivAt_stieltjesMoment hC hT hTC hμ hp hat n
      have hderν := hasDerivAt_stieltjesMoment hC hT hTC hν hp hat n
      have he : stieltjesMoment ν p n =ᶠ[𝓝 t] stieltjesMoment μ p n := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
        exact (ih u hu).symm
      exact mul_left_cancel₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith : p+n ≠ 0)
        ((hderμ.congr_of_eventuallyEq he).unique hderν)
  apply probabilityMeasure_eq_of_bounded_moments hμ hν
  intro n
  have hzero : |(0 : ℝ)| < T := by simpa using hT
  have hlimμ : Tendsto (stieltjesMoment μ p n) (𝓝[Set.Ioi 0] 0)
      (𝓝 (stieltjesMoment μ p n 0)) := by
    convert! (hasDerivAt_stieltjesMoment hC hT hTC hμ hp hzero n).continuousAt.continuousWithinAt
  have hlimν : Tendsto (stieltjesMoment ν p n) (𝓝[Set.Ioi 0] 0)
      (𝓝 (stieltjesMoment ν p n 0)) := by
    convert! (hasDerivAt_stieltjesMoment hC hT hTC hν hp hzero n).continuousAt.continuousWithinAt
  have he : stieltjesMoment μ p n =ᶠ[𝓝[Set.Ioi 0] 0] stieltjesMoment ν p n := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hT).filter_mono nhdsWithin_le_nhds] with t ht htT
    exact hm n t ⟨ht, htT⟩
  simpa [stieltjesMoment] using tendsto_nhds_unique_of_eventuallyEq hlimμ hlimν he

/-- Every positive exponent determines a probability measure of bounded real support.
The upper half-line of real transform arguments suffices. -/
theorem probabilityMeasure_eq_of_generalizedStieltjes {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C p : ℝ}
    (hC : 0 ≤ C) (hμ : ∀ᵐ x ∂μ, |x| ≤ C) (hν : ∀ᵐ x ∂ν, |x| ≤ C)
    (hp : 0 < p)
    (heq : ∀ z : ℝ, C < z →
      (∫ x, (z-x)^(-p) ∂μ) = ∫ x, (z-x)^(-p) ∂ν) : μ = ν := by
  let T : ℝ := 1 / (2*(C+1))
  have hT : 0 < T := by dsimp [T]; positivity
  have hTC : T*C ≤ 1/2 := by
    dsimp [T]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  apply probabilityMeasure_eq_of_normalized_stieltjes hC hT hTC hμ hν hp
  intro t ht
  have htC : t*C ≤ 1/2 := (mul_le_mul_of_nonneg_right ht.2.le hC).trans hTC
  have hz : C < t⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ ht.1]; nlinarith
  have hid (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, |x| ≤ C) :
      (∫ x, (1-t*x)^(-p) ∂ρ) = t^(-p) * ∫ x, (t⁻¹-x)^(-p) ∂ρ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hρ] with x hx
    have hbase : 0 ≤ t⁻¹-x := by linarith [le_abs_self x]
    rw [← Real.mul_rpow ht.1.le hbase]
    congr 1
    rw [mul_sub, mul_inv_cancel₀ (ne_of_gt ht.1)]
  rw [hid μ hμ, hid ν hν, heq _ hz]

/-- Equality on any real upper tail already determines the bounded law. -/
theorem probabilityMeasure_eq_of_generalizedStieltjes_eventually {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C p : ℝ}
    (hC : 0 ≤ C) (hμ : ∀ᵐ x ∂μ, |x| ≤ C) (hν : ∀ᵐ x ∂ν, |x| ≤ C)
    (hp : 0 < p)
    (heq : ∀ᶠ z : ℝ in atTop,
      (∫ x, (z-x)^(-p) ∂μ) = ∫ x, (z-x)^(-p) ∂ν) : μ = ν := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp heq
  have hCB : 0 ≤ max C B := hC.trans (le_max_left _ _)
  apply probabilityMeasure_eq_of_generalizedStieltjes hCB
    (hμ.mono fun x hx => hx.trans (le_max_left _ _))
    (hν.mono fun x hx => hx.trans (le_max_left _ _)) hp
  intro z hz
  exact hB z ((le_max_right C B).trans hz.le)

/-- An interval-supported formulation, allowing arbitrary real interval endpoints. -/
theorem probabilityMeasure_eq_of_Icc_generalizedStieltjes {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {l u p : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc l u) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc l u)
    (hp : 0 < p)
    (heq : ∀ᶠ z : ℝ in atTop,
      (∫ x, (z-x)^(-p) ∂μ) = ∫ x, (z-x)^(-p) ∂ν) : μ = ν := by
  have hb : ∀ x ∈ Set.Icc l u, |x| ≤ max |l| |u| := by
    intro x hx
    apply abs_le.mpr
    constructor
    · have := neg_abs_le l
      have := le_max_left |l| |u|
      linarith [hx.1]
    · exact hx.2.trans ((le_abs_self u).trans (le_max_right _ _))
  exact probabilityMeasure_eq_of_generalizedStieltjes_eventually
    ((abs_nonneg l).trans (le_max_left _ _))
    (hμ.mono fun x hx => hb x hx) (hν.mono fun x hx => hb x hx) hp heq

end OrbitalBeta.Foundations
