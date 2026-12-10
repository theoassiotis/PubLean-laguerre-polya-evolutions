import ISDE.Finite.ScalarGeneratorIntertwining
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Differentiation in the starting point for the affine scalar flow.
The estimates include the weights in (77), needed to differentiate the
backward equation against smooth tests. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace ISDE.Finite

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The actual expectation of a test of the random affine state `A * x + D`. -/
noncomputable def scalarAffineExpectation (P : Measure Ω) (A D : Ω → ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ w, f (A w * x + D w) ∂P

private noncomputable def derivativeIntegrand (A D : Ω → ℝ) (f : ℝ → ℝ)
    (n : ℕ) (x : ℝ) (w : Ω) : ℝ :=
  A w ^ n * iteratedDeriv n f (A w * x + D w)

private theorem continuous_derivativeIntegrand {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : ℝ) : Continuous (fun p : ℝ × ℝ => p.1 ^ n * iteratedDeriv n f (p.1*x+p.2)) :=
  (continuous_fst.pow n).mul ((ContDiff.continuous_iteratedDeriv n hf (by simp)).comp
    ((continuous_fst.mul continuous_const).add continuous_snd))

private theorem integrable_derivativeIntegrand {A D : Ω → ℝ} (hA : AEMeasurable A P)
    (hD : AEMeasurable D P) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x C : ℝ)
    (hC : ∀ y, ‖iteratedDeriv n f y‖ ≤ C) (hI : Integrable (fun w => ‖A w‖ ^ n) P) :
    Integrable (derivativeIntegrand A D f n x) P := by
  apply (hI.mul_const C).mono'
    ((continuous_derivativeIntegrand hf n x).measurable.comp_aemeasurable (hA.prodMk hD)).aestronglyMeasurable
  filter_upwards with w
  change ‖A w ^ n * iteratedDeriv n f (A w*x+D w)‖ ≤ ‖A w‖ ^ n * C
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (norm_nonneg _) _)

set_option maxHeartbeats 800000 in
private theorem hasDerivAt_integral_derivativeIntegrand {A D : Ω → ℝ} (hA : AEMeasurable A P)
    (hD : AEMeasurable D P) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ n, ∃ C, ∀ y, ‖iteratedDeriv n f y‖ ≤ C)
    (hmoment : ∀ n : ℕ, Integrable (fun w => ‖A w‖ ^ n) P) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∫ w, derivativeIntegrand A D f n y w ∂P)
      (∫ w, derivativeIntegrand A D f (n+1) x w ∂P) x := by
  obtain ⟨B,hB⟩ := hbound n
  obtain ⟨C,hC⟩ := hbound (n+1)
  have hm (m : ℕ) (y : ℝ) : AEStronglyMeasurable (derivativeIntegrand A D f m y) P :=
    ((continuous_derivativeIntegrand hf m y).measurable.comp_aemeasurable (hA.prodMk hD)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (bound := fun w => ‖A w‖^(n+1)*C) (F' := fun y => derivativeIntegrand A D f (n+1) y)
    univ_mem
    (Eventually.of_forall (hm n)) (integrable_derivativeIntegrand hA hD hf n x B hB (hmoment n))
    (hm (n+1) x) (Eventually.of_forall fun w y _ => ?_) ((hmoment (n+1)).mul_const C)
    (Eventually.of_forall fun w y _ => ?_)).2
  · rw [derivativeIntegrand, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (norm_nonneg _) _)
  · have h := ((ContDiff.differentiable_iteratedDeriv n hf
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))) (A w*y+D w)).hasDerivAt
    have ha : HasDerivAt (fun z : ℝ => A w*z+D w) (A w) y := by
      simpa using (((hasDerivAt_id y).const_mul (A w)).add_const (D w))
    change HasDerivAt (fun z => A w ^ n * iteratedDeriv n f (A w*z+D w)) _ y
    refine ((h.comp y ha).const_mul (A w^n)).congr_deriv ?_
    simp only [derivativeIntegrand, iteratedDeriv_succ, pow_succ]
    ring

/-- Exact derivative formulas for the scalar transition expectations used in
(103), assuming integrability of the explicit affine factor's powers. -/
theorem iteratedDeriv_scalarAffineExpectation {A D : Ω → ℝ}
    (hA : AEMeasurable A P) (hD : AEMeasurable D P) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ n, ∃ C, ∀ y, ‖iteratedDeriv n f y‖ ≤ C)
    (hmoment : ∀ n : ℕ, Integrable (fun w => ‖A w‖ ^ n) P) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (scalarAffineExpectation P A D f) x =
      ∫ w, A w ^ n * iteratedDeriv n f (A w*x+D w) ∂P := by
  induction n generalizing x with
  | zero => simp [scalarAffineExpectation]
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (hasDerivAt_integral_derivativeIntegrand hA hD hf hbound hmoment n x).deriv

/-- The affine scalar expectations of tests with bounded smooth derivatives
have all spatial derivatives. Compact support of the test itself is unnecessary. -/
theorem contDiff_scalarAffineExpectation {A D : Ω → ℝ}
    (hA : AEMeasurable A P) (hD : AEMeasurable D P) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ n, ∃ C, ∀ y, ‖iteratedDeriv n f y‖ ≤ C)
    (hmoment : ∀ n : ℕ, Integrable (fun w => ‖A w‖ ^ n) P) :
    ContDiff ℝ ∞ (scalarAffineExpectation P A D f) := by
  have hd (n : ℕ) (x : ℝ) := hasDerivAt_integral_derivativeIntegrand hA hD hf hbound hmoment n x
  have H (m n : ℕ) : ContDiff ℝ m (fun x => ∫ w, derivativeIntegrand A D f n x w ∂P) := by
    induction m generalizing n with
    | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hd n x).continuousAt)
    | succ m ih =>
      simp only [Nat.cast_succ]
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨fun x => (hd n x).differentiableAt, by simp, ?_⟩
      rw [show deriv (fun x => ∫ w, derivativeIntegrand A D f n x w ∂P) =
        (fun x => ∫ w, derivativeIntegrand A D f (n+1) x w ∂P) from funext fun x => (hd n x).deriv]
      exact ih _
  apply contDiff_infty.mpr
  intro n
  unfold scalarAffineExpectation
  simpa [derivativeIntegrand, scalarAffineExpectation] using H n 0

private theorem hasCompactSupport_iteratedDeriv_of_compact_deriv {f : ℝ → ℝ}
    (hf : HasCompactSupport (deriv f)) (n : ℕ) :
    HasCompactSupport (iteratedDeriv (n+1) f) := by
  induction n with
  | zero => simpa only [Nat.zero_add, iteratedDeriv_one] using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Compactly supported first derivative is enough to supply all the bounded
spatial derivative hypotheses for a smooth bounded primitive. -/
theorem bounded_iteratedDeriv_of_compact_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∃ C, ∀ x, ‖f x‖ ≤ C) (h1 : HasCompactSupport (deriv f)) :
    ∀ n, ∃ C, ∀ x, ‖iteratedDeriv n f x‖ ≤ C := by
  intro n
  cases n with
  | zero => simpa using h0
  | succ n =>
    exact (ContDiff.continuous_iteratedDeriv (n+1) hf (by simp)).bounded_above_of_compact_support
      (hasCompactSupport_iteratedDeriv_of_compact_deriv h1 n)

/-- The unweighted bound for the `n`th derivative of a transition expectation. -/
theorem norm_iteratedDeriv_scalarAffineExpectation_le {A D : Ω → ℝ}
    (hA : AEMeasurable A P) (hD : AEMeasurable D P) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ n, ∃ C, ∀ y, ‖iteratedDeriv n f y‖ ≤ C)
    (hmoment : ∀ n : ℕ, Integrable (fun w => ‖A w‖ ^ n) P)
    (n : ℕ) (x C : ℝ) (hC : ∀ y, ‖iteratedDeriv n f y‖ ≤ C) :
    ‖iteratedDeriv n (scalarAffineExpectation P A D f) x‖ ≤
      C * ∫ w, ‖A w‖^n ∂P := by
  rw [iteratedDeriv_scalarAffineExpectation hA hD hf hbound hmoment, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_derivativeIntegrand hA hD hf n x C hC (hmoment n)).norm
      ((hmoment n).const_mul C) ?_)
  intro w
  change ‖A w^n * iteratedDeriv n f (A w*x+D w)‖ ≤ C * ‖A w‖^n
  rw [norm_mul, norm_pow, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (norm_nonneg _) _)

set_option maxHeartbeats 800000 in
/-- The translations of the affine law control the polynomial weights
in its first and second spatial derivatives. This is the generator
bound needed to apply Dynkin's formula to an orbit of the test. -/
theorem weighted_iteratedDeriv_scalarAffineExpectation_bounded {A D : Ω → ℝ} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hD : MemLp D 2 P) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∃ C, ∀ x, ‖f x‖ ≤ C) (hc : HasCompactSupport (deriv f))
    (hmoment : ∀ n : ℕ, Integrable (fun w => ‖A w‖ ^ n) P) {n : ℕ}
    (hn : 0 < n) (hn2 : n ≤ 2) :
    ∃ C, ∀ x, ‖x^n * iteratedDeriv n (scalarAffineExpectation P A D f) x‖ ≤ C := by
  have hs : HasCompactSupport (iteratedDeriv n f) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hasCompactSupport_iteratedDeriv_of_compact_deriv hc m
  have hbound := bounded_iteratedDeriv_of_compact_deriv hf h0 hc
  obtain ⟨C,hC⟩ := hbound n
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨r,hr⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R := max r 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hcR (z : ℝ) (hz : ‖z‖ > R) : iteratedDeriv n f z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hh
    have hz' := hr hh
    rw [Metric.mem_closedBall, dist_zero_right] at hz'
    exact (not_lt_of_ge (hz'.trans (le_max_left r 0))) hz
  let F (w : Ω) := C * (R + ‖D w‖)^n
  have hF : Integrable F P := by
    have h : MemLp (fun w => R + ‖D w‖) 2 P := (memLp_const R).add hD.norm
    have hpn : (n : ℝ≥0∞) ≤ 2 := by exact_mod_cast hn2
    have hi := (h.mono_exponent hpn).integrable_norm_pow hn.ne'
    refine (hi.const_mul C).congr (Eventually.of_forall fun w => ?_)
    change C * ‖R + ‖D w‖‖^n = C * (R + ‖D w‖)^n
    rw [Real.norm_of_nonneg (add_nonneg hR0 (norm_nonneg (D w)))]
  refine ⟨∫ w, F w ∂P, fun x => ?_⟩
  rw [iteratedDeriv_scalarAffineExpectation hA hD.aemeasurable hf hbound hmoment,
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono
      ((integrable_derivativeIntegrand hA hD.aemeasurable hf n x C hC (hmoment n)).const_mul _).norm
      hF ?_)
  intro w
  let y := A w*x+D w
  change ‖x^n * (A w^n * iteratedDeriv n f y)‖ ≤ C * (R + ‖D w‖)^n
  by_cases hy : ‖y‖ ≤ R
  · have hxy : ‖x * A w‖ ≤ R + ‖D w‖ := by
      rw [show x*A w = y-D w by dsimp [y]; ring]
      exact (norm_sub_le _ _).trans (by gcongr)
    rw [← mul_assoc, ← mul_pow, norm_mul, norm_pow]
    calc
      _ ≤ (R+‖D w‖)^n * C :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxy _) (hC y)
          (norm_nonneg _) (pow_nonneg (add_nonneg hR0 (norm_nonneg _)) _)
      _ = _ := mul_comm _ _
  · rw [hcR y (lt_of_not_ge hy), mul_zero, mul_zero, norm_zero]
    exact mul_nonneg hC0 (pow_nonneg (add_nonneg hR0 (norm_nonneg _)) _)

end ISDE.Finite
