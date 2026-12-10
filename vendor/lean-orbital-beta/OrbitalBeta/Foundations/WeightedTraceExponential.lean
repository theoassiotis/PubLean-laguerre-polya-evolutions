module

public import OrbitalBeta.Foundations.DirichletDuality
public import OrbitalBeta.Foundations.OVStatistics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Order.Filter.IsBounded

/-! Exponential moment bounds for actual finite Dirichlet traces in the O-V strip. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology BigOperators ENNReal
namespace OrbitalBeta.Foundations
open Draft

theorem integrable_exp_abs_weightedTrace {N : ℕ} (hN : 0 < N) (t : PositiveTheta)
    (b : Fin N → ℝ) (r : ℝ) :
    Integrable (fun w => exp (r * |weightedTrace b w|)) (dirichletWeights N t) := by
  have hmem : ∀ᵐ w ∂dirichletWeights N t, w ∈ Icc (0 : Fin N → ℝ) 1 := by
    filter_upwards [weightLaw_ae_bounds hN (.finite t)] with w hw
    exact ⟨fun i => (hw i).1.le, fun i => (hw i).2⟩
  have hcont : Continuous (fun w => exp (r * |weightedTrace b w|)) := by
    unfold weightedTrace
    fun_prop
  have h := hcont.continuousOn.integrableOn_compact (isCompact_Icc (a := (0 : Fin N → ℝ)) (b := 1)) (μ := dirichletWeights N t)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at h

theorem integrable_exp_weightedTrace {N : ℕ} (hN : 0 < N) (t : PositiveTheta)
    (b : Fin N → ℝ) (s : ℝ) :
    Integrable (fun w => exp (s * weightedTrace b w)) (dirichletWeights N t) := by
  apply (integrable_exp_abs_weightedTrace hN t b |s|).mono' (show AEStronglyMeasurable _ _ from (show Measurable (fun w => exp (s*weightedTrace b w)) by unfold weightedTrace; fun_prop).aestronglyMeasurable)
  filter_upwards [] with w
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul _ _))

theorem exp_le_rpow_neg_of_lt {A x : ℝ} (hA : 0 < A) (hx : x < A) :
    exp x ≤ (1-x/A)^(-A) := by
  have hp : 0 < 1-x/A := sub_pos.mpr ((div_lt_one hA).mpr hx)
  rw [Real.rpow_def_of_pos hp]
  apply exp_le_exp.mpr
  have hl : log (1-x/A) ≤ -x/A := by
    have h := log_le_sub_one_of_pos hp
    simpa only [sub_sub_cancel_left, neg_div] using h
  calc
    x = (-x/A)*(-A) := by field_simp
    _ ≤ log (1-x/A)*(-A) := mul_le_mul_of_nonpos_right hl (neg_nonpos.mpr hA.le)

/-- A total-shape Stieltjes transform bounds each real exponential moment. -/
theorem integral_exp_weightedTrace_le_prod {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (b : Fin N → ℝ) (s : ℝ)
    (hs : ∀ i, s*b i < (N : ℝ)*t.val) :
    (∫ w, exp (s*weightedTrace b w) ∂dirichletWeights N t) ≤
      ∏ i, (1-s*b i/((N : ℝ)*t.val))^(-t.val) := by
  let A : ℝ := (N : ℝ)*t.val
  let c := fun i => 1-s*b i/A
  have hA : 0 < A := mul_pos (by exact_mod_cast hN) t.property
  have hc : ∀ i, 0 < c i := fun i => sub_pos.mpr ((div_lt_one hA).mpr (hs i))
  rw [← integral_dirichletWeights_rpow_weighted_sum_total hN t c hc]
  apply integral_mono_ae (integrable_exp_weightedTrace hN t b s)
    (integrable_rpow_weighted_sum_dirichletWeights hN t c hc (-A))
  filter_upwards [dirichletWeights_ae_pos hN t, dirichletWeights_ae_sum hN t] with w hw hsum
  have hcalc : (∑ i, w i*c i) = 1-s*weightedTrace b w/A := by
    dsimp [c, weightedTrace]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
    rw [Finset.mul_sum, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hp := sum_mul_pos_of_simplex (fun i => (hw i).le) hsum hc
  rw [hcalc] at hp ⊢
  exact exp_le_rpow_neg_of_lt hA ((div_lt_one hA).mp (by linarith))

theorem neg_log_one_sub_le_of_abs_le {x q : ℝ} (hq : q < 1) (hx : |x| ≤ q) :
    -log (1-x) ≤ x + x^2/(1-q) := by
  have hx1 : |x| < 1 := hx.trans_lt hq
  have h := Real.abs_log_sub_add_sum_range_le hx1 1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.zero_add, pow_one,
    Nat.reduceAdd, sq_abs] at h
  have hd : 1-q ≤ 1-|x| := by linarith
  have hb : x^2/(1-|x|) ≤ x^2/(1-q) :=
    div_le_div_of_nonneg_left (sq_nonneg x) (by linarith) hd
  have hn := (abs_le.mp (h.trans hb)).1
  linarith

theorem prod_one_sub_rpow_neg_le_exp {N : ℕ} (t : PositiveTheta)
    (u : Fin N → ℝ) {q : ℝ} (hq : q < 1) (hu : ∀ i, |u i| ≤ q) :
    (∏ i, (1-u i)^(-t.val)) ≤
      exp (t.val*(∑ i, u i) + (t.val/(1-q))*(∑ i, (u i)^2)) := by
  have hp (i : Fin N) : 0 < 1-u i := by have h := (le_abs_self (u i)).trans (hu i); linarith
  simp_rw [Real.rpow_def_of_pos (hp _)]
  rw [← Real.exp_sum]
  apply exp_le_exp.mpr
  calc
    (∑ i, log (1-u i)*(-t.val)) ≤
        ∑ i, (t.val*u i + (t.val/(1-q))*(u i)^2) := by
      apply Finset.sum_le_sum
      intro i _
      convert mul_le_mul_of_nonneg_left (neg_log_one_sub_le_of_abs_le hq (hu i)) t.property.le using 1 <;> ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- A bound depending only on the normalized first and second row statistics. -/
theorem integral_exp_weightedTrace_le_exp_statistics {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (b : Fin N → ℝ) (s : ℝ) {q : ℝ} (hq : q < 1)
    (hs : ∀ i, |s*b i/((N : ℝ)*t.val)| ≤ q) :
    (∫ w, exp (s*weightedTrace b w) ∂dirichletWeights N t) ≤
      exp (s*((∑ i, b i)/(N : ℝ)) +
        (s^2/(t.val*(1-q)))*(∑ i, (b i/(N : ℝ))^2)) := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hA : 0 < (N : ℝ)*t.val := mul_pos hNreal t.property
  calc
    _ ≤ ∏ i, (1-s*b i/((N : ℝ)*t.val))^(-t.val) :=
      integral_exp_weightedTrace_le_prod hN t b s fun i =>
        (div_lt_one hA).mp (((le_abs_self _).trans (hs i)).trans_lt hq)
    _ ≤ exp (t.val*(∑ i, s*b i/((N : ℝ)*t.val)) +
        (t.val/(1-q))*(∑ i, (s*b i/((N : ℝ)*t.val))^2)) :=
      prod_one_sub_rpow_neg_le_exp t _ hq hs
    _ = _ := by
      congr 1
      simp only [div_eq_mul_inv, mul_pow, mul_inv_rev,
        ← Finset.sum_mul, ← Finset.mul_sum]
      field_simp [t.property.ne', hNreal.ne', (sub_pos.mpr hq).ne']

theorem abs_normalized_rowEntry_le_endpoints (a : Draft.Array) (n : ℕ) (j : Fin (n+1)) :
    |(a n).val j/(n+1 : ℕ)| ≤ max (alphaPlusAt a n 0) (alphaMinusAt a n 0) := by
  have hNR : 0 ≤ ((n+1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hplus : (a n).val j/(n+1 : ℕ) ≤ alphaPlusAt a n 0 := by
    simp only [alphaPlusAt, Nat.zero_lt_succ, dite_true]
    exact div_le_div_of_nonneg_right
      (((a n).property (show (⟨0,by omega⟩ : Fin (n+1)) ≤ j from Fin.zero_le j)).trans
        (le_max_left _ _)) hNR
  have hminus : -((a n).val j/(n+1 : ℕ)) ≤ alphaMinusAt a n 0 := by
    simp only [alphaMinusAt, Nat.zero_lt_succ, dite_true, Nat.sub_zero]
    rw [← neg_div]
    exact div_le_div_of_nonneg_right
      ((neg_le_neg ((a n).property (show j ≤ (⟨n,by omega⟩ : Fin (n+1)) from
        Nat.le_of_lt_succ j.isLt))).trans (le_max_left _ _)) hNR
  apply abs_le.mpr
  constructor
  · have h := hminus.trans (le_max_right (alphaPlusAt a n 0) (alphaMinusAt a n 0))
    linarith
  · exact hplus.trans (le_max_left _ _)

theorem integral_exp_abs_weightedTrace_le_exp_statistics {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (b : Fin N → ℝ) {r q G D : ℝ} (hr : 0 ≤ r) (hq : q < 1)
    (hcoords : ∀ i, |r*b i/((N : ℝ)*t.val)| ≤ q)
    (hmean : |(∑ i, b i)/(N : ℝ)| ≤ G) (hdelta : (∑ i, (b i/(N : ℝ))^2) ≤ D) :
    (∫ w, exp (r*|weightedTrace b w|) ∂dirichletWeights N t) ≤
      2*exp (r*G+(r^2/(t.val*(1-q)))*D) := by
  have hcoef : 0 ≤ r^2/(t.val*(1-q)) :=
    div_nonneg (sq_nonneg r) (mul_nonneg t.property.le (sub_pos.mpr hq).le)
  have hpos := integral_exp_weightedTrace_le_exp_statistics hN t b r hq hcoords
  have hneg := integral_exp_weightedTrace_le_exp_statistics hN t b (-r) hq
    (fun i => by simpa only [neg_mul, neg_div, abs_neg] using hcoords i)
  have hpos' : (∫ w, exp (r*weightedTrace b w) ∂dirichletWeights N t) ≤
      exp (r*G+(r^2/(t.val*(1-q)))*D) := by
    apply hpos.trans (exp_le_exp.mpr ?_)
    exact add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hmean) hr)
      (mul_le_mul_of_nonneg_left hdelta hcoef)
  have hneg' : (∫ w, exp (-r*weightedTrace b w) ∂dirichletWeights N t) ≤
      exp (r*G+(r^2/(t.val*(1-q)))*D) := by
    apply hneg.trans (exp_le_exp.mpr ?_)
    rw [neg_sq]
    apply add_le_add _ (mul_le_mul_of_nonneg_left hdelta hcoef)
    simpa only [mul_neg, neg_mul] using
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hmean) hr
  calc
    _ ≤ ∫ w, (exp (r*weightedTrace b w)+exp (-r*weightedTrace b w)) ∂dirichletWeights N t := by
      apply integral_mono_ae (integrable_exp_abs_weightedTrace hN t b r)
        ((integrable_exp_weightedTrace hN t b r).add (integrable_exp_weightedTrace hN t b (-r)))
      filter_upwards [] with w
      by_cases hx : 0 ≤ weightedTrace b w
      · rw [abs_of_nonneg hx]
        exact le_add_of_nonneg_right (exp_pos _).le
      · rw [abs_of_neg (lt_of_not_ge hx)]
        have heq : r * -weightedTrace b w = -r * weightedTrace b w := by ring
        rw [heq]
        exact le_add_of_nonneg_left (exp_pos _).le
    _ = _ := integral_add (integrable_exp_weightedTrace hN t b r)
      (integrable_exp_weightedTrace hN t b (-r))
    _ ≤ _ := by linarith

/-- Every radius strictly inside the symmetric O-V strip has a uniform actual finite-trace
exponential moment bound. Arbitrary finite initial rows are included. -/
theorem uniform_exp_abs_weightedTrace_of_ovLimit {a : Draft.Array} {ω : Omega}
    (t : PositiveTheta) (hω : OVLimit a ω) {r : ℝ} (hr : 0 < r)
    (hstrip : r*max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) :
    ∃ C : ℝ, ∀ n,
      (∫ w, exp (r*|weightedTrace (a n).val w|) ∂dirichletWeights (n+1) t) ≤ C := by
  have hm : Tendsto (fun n => max (alphaPlusAt a n 0) (alphaMinusAt a n 0)) atTop
      (𝓝 (max (ω.alphaPlus 0) (ω.alphaMinus 0))) := (hω.1 0).max (hω.2.1 0)
  have hfrac : r*max (ω.alphaPlus 0) (ω.alphaMinus 0)/t.val < 1 :=
    (div_lt_one t.property).mpr hstrip
  obtain ⟨q,hqlo,hqhi⟩ := exists_between hfrac
  have hevent : ∀ᶠ n in atTop,
      r*max (alphaPlusAt a n 0) (alphaMinusAt a n 0)/t.val ≤ q :=
    ((hm.const_mul r).div_const t.val).eventually (ge_mem_nhds hqlo)
  have hmean : ∀ᶠ n in atTop, |gamma1At a n| ≤ |ω.gamma1|+1 :=
    hω.2.2.1.abs.eventually (ge_mem_nhds (by linarith : |ω.gamma1| < |ω.gamma1|+1))
  have hdelta : ∀ᶠ n in atTop, deltaAt a n ≤ ω.delta+1 :=
    hω.2.2.2.eventually (ge_mem_nhds (by linarith : ω.delta < ω.delta+1))
  have hbound : ∀ᶠ n in atTop,
      (∫ w, exp (r*|weightedTrace (a n).val w|) ∂dirichletWeights (n+1) t) ≤
        2*exp (r*(|ω.gamma1|+1)+(r^2/(t.val*(1-q)))*(ω.delta+1)) := by
    filter_upwards [hevent,hmean,hdelta] with n hn hmn hdn
    apply integral_exp_abs_weightedTrace_le_exp_statistics (Nat.succ_pos n) t (a n).val hr.le hqhi
      _ hmn hdn
    intro i
    have hb := abs_normalized_rowEntry_le_endpoints a n i
    have hscaled := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hr.le) t.property.le
    calc
      |r*(a n).val i/((n+1 : ℕ)*t.val)| = (r*|(a n).val i/(n+1 : ℕ)|)/t.val := by
        rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos (mul_pos (by positivity) t.property),
          abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n+1 : ℕ))]
        field_simp
      _ ≤ _ := hscaled.trans hn
  obtain ⟨C,hC⟩ := (show IsBoundedUnder (· ≤ ·) atTop
    (fun n => ∫ w, exp (r*|weightedTrace (a n).val w|) ∂dirichletWeights (n+1) t) from
      ⟨_,hbound⟩).bddAbove_range
  exact ⟨C,fun n => hC ⟨n,rfl⟩⟩

theorem integrable_exp_abs_map_weightedTrace {N : ℕ} (hN : 0 < N) (t : PositiveTheta)
    (b : Fin N → ℝ) (r : ℝ) :
    Integrable (fun x : ℝ => exp (r*|x|)) ((dirichletWeights N t).map (weightedTrace b)) := by
  rw [integrable_map_measure
    (show Measurable (fun x : ℝ => exp (r*|x|)) by fun_prop).aestronglyMeasurable
    (show Measurable (weightedTrace b) by unfold weightedTrace; fun_prop).aemeasurable]
  exact integrable_exp_abs_weightedTrace hN t b r

/-- The measure-valued form supplies both hypotheses for weak-Laplace convergence. -/
theorem uniform_exp_abs_weightedTraceLaw_of_ovLimit {a : Draft.Array} {ω : Omega}
    (t : PositiveTheta) (hω : OVLimit a ω) {r : ℝ} (hr : 0 < r)
    (hstrip : r*max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n, Integrable (fun x : ℝ => exp (r*|x|))
        ((dirichletWeights (n+1) t).map (weightedTrace (a n).val))) ∧
      ∀ n, (∫ x : ℝ, exp (r*|x|)
        ∂(dirichletWeights (n+1) t).map (weightedTrace (a n).val)) ≤ C := by
  obtain ⟨C,hC⟩ := uniform_exp_abs_weightedTrace_of_ovLimit t hω hr hstrip
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, ?_, ?_⟩
  · exact fun n => integrable_exp_abs_map_weightedTrace (Nat.succ_pos n) t (a n).val r
  · intro n
    rw [integral_map
      (show Measurable (weightedTrace (a n).val) by unfold weightedTrace; fun_prop).aemeasurable
      (show Measurable (fun x : ℝ => exp (r*|x|)) by fun_prop).aestronglyMeasurable]
    exact (hC n).trans (le_max_right _ _)

end OrbitalBeta.Foundations
