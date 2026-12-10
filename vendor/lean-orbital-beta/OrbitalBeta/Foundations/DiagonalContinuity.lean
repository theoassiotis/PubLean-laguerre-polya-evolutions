module

public import OrbitalBeta.Foundations.DiagonalCharacteristic
public import OrbitalBeta.Foundations.OmegaChart
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

namespace OrbitalBeta.Foundations
open Draft

def gammaCompensatedLog (a θ x : ℝ) : ℂ :=
  gammaLog a θ x + (a : ℂ)^2 * (x : ℂ)^2 / (2 * (θ : ℂ))

theorem continuous_gammaLog (θ x : ℝ) : Continuous (fun a : ℝ => gammaLog a θ x) := by
  have hc : Continuous (fun a : ℝ => 1 + -Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ)) := by fun_prop
  have hl := hc.clog (fun a => by
    apply Or.inl
    simp [Complex.div_re, Complex.normSq_ofReal])
  have hz : Continuous (fun a : ℝ => -Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ)) := by fun_prop
  exact continuous_const.mul (hz.sub hl)

theorem continuous_gammaCompensatedLog (θ x : ℝ) :
    Continuous (fun a : ℝ => gammaCompensatedLog a θ x) :=
  (continuous_gammaLog θ x).add (by fun_prop)

theorem gammaCompensatedLog_eq_logTaylor (a θ x : ℝ) (hθ : θ ≠ 0) :
    gammaCompensatedLog a θ x = -(θ : ℂ) *
      (Complex.log (1 + -Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ)) -
        Complex.logTaylor 3 (-Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ))) := by
  have ht : Complex.logTaylor 3 (-Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ)) =
      (-Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ)) -
        (-Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ))^2 / 2 := by
    simp only [Complex.logTaylor, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  rw [ht]
  unfold gammaCompensatedLog gammaLog
  field_simp [show (θ : ℂ) ≠ 0 by exact_mod_cast hθ]
  ring_nf
  simp [Complex.I_sq]

theorem norm_gammaCompensatedLog_le_cubic {a θ x : ℝ} (hθ : 0 < θ)
    (ha : |a| * |x| / θ ≤ 1 / 2) :
    ‖gammaCompensatedLog a θ x‖ ≤ (|x|^3 / θ^2) * |a|^3 := by
  let z : ℂ := -Complex.I * (a : ℂ) * (x : ℂ) / (θ : ℂ)
  have hn : ‖z‖ = |a| * |x| / θ := by
    simp only [z, norm_div, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, one_mul, abs_of_pos hθ]
  have hz : ‖z‖ < 1 := by rw [hn]; linarith
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖z‖) two_pos]
    rw [hn]
    linarith
  rw [gammaCompensatedLog_eq_logTaylor a θ x hθ.ne', norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ]
  have hb := Complex.norm_log_sub_logTaylor_le 2 hz
  change θ * ‖Complex.log (1 + z) - Complex.logTaylor 3 z‖ ≤ _
  have hb' : ‖Complex.log (1 + z) - Complex.logTaylor 3 z‖ ≤ ‖z‖^3 := by
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at hb
    have hp : 0 ≤ ‖z‖^3 := pow_nonneg (norm_nonneg _) _
    nlinarith [mul_le_mul_of_nonneg_left hi hp]
  calc
    θ * ‖Complex.log (1 + z) - Complex.logTaylor 3 z‖ ≤ θ * ‖z‖^3 :=
      mul_le_mul_of_nonneg_left hb' hθ.le
    _ = _ := by rw [hn]; field_simp

theorem summable_gammaCompensatedLog {a : ℕ → ℝ}
    (ha : Summable (fun k => (a k)^2)) (θ x : ℝ) :
    Summable (fun k => gammaCompensatedLog (a k) θ x) := by
  have hsq : Summable (fun k => (a k : ℂ)^2) := by
    have h : Summable (fun k => (((a k)^2 : ℝ) : ℂ)) := Complex.summable_ofReal.mpr ha
    simpa only [Complex.ofReal_pow] using h
  exact (summable_gammaLog ha θ x).add ((hsq.mul_right ((x : ℂ)^2)).div_const (2 * (θ : ℂ)))

theorem norm_tsum_comp_le_cubic_tail {f : ℝ → ℂ} {a : ℕ → ℝ} {C R D : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ y : ℝ, 0 ≤ y → y ≤ R → ‖f y‖ ≤ C * y^3)
    (ha : ∀ k, 0 ≤ a k) (hanti : Antitone a) (hsq : Summable (fun k => (a k)^2))
    (hD : (∑' k, (a k)^2) ≤ D) (r : ℕ) (hr : a r ≤ R) :
    ‖∑' k, f (a (k + r))‖ ≤ C * a r * D := by
  have hshift : Summable (fun k => (a (k + r))^2) := (summable_nat_add_iff r).mpr hsq
  have hsqle : (∑' k, (a (k + r))^2) ≤ ∑' k, (a k)^2 :=
    hshift.tsum_le_tsum (fun k => pow_le_pow_left₀ (ha _) (hanti (Nat.le_add_right k r)) 2) hsq
  have hb := tsum_of_norm_bounded (hshift.mul_left (C * a r)).hasSum (fun k => show
      ‖f (a (k + r))‖ ≤ C * a r * (a (k + r))^2 from
    (hbound _ (ha _) ((hanti (Nat.le_add_left r k)).trans hr)).trans (by
      have hak := hanti (Nat.le_add_left r k)
      have hs : 0 ≤ (a (k + r))^2 := sq_nonneg _
      calc
        C * (a (k + r))^3 = (C * a (k + r)) * (a (k + r))^2 := by ring
        _ ≤ (C * a r) * (a (k + r))^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hak hC) hs))
  rw [tsum_mul_left] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (hsqle.trans hD) (mul_nonneg hC (ha r)))

/-- A cubic remainder is continuous under coordinate convergence of decreasing
nonnegative square-summable sequences with locally bounded square mass. -/
theorem tendsto_tsum_of_cubic_bound {f : ℝ → ℂ} (hf : Continuous f)
    {C R D : ℝ} (hC : 0 < C) (hR : 0 < R) (hD : 0 < D)
    (hcubic : ∀ y : ℝ, 0 ≤ y → y ≤ R → ‖f y‖ ≤ C * y^3)
    {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (ha : ∀ n k, 0 ≤ a n k) (hanti : ∀ n, Antitone (a n))
    (hasq : ∀ n, Summable (fun k => (a n k)^2))
    (hb : ∀ k, 0 ≤ b k) (hbanti : Antitone b) (hbsq : Summable (fun k => (b k)^2))
    (hfa : ∀ n, Summable (fun k => f (a n k))) (hfb : Summable (fun k => f (b k)))
    (hpoint : ∀ k, Tendsto (fun n => a n k) atTop (𝓝 (b k)))
    (hbound : ∀ᶠ n in atTop, (∑' k, (a n k)^2) ≤ D)
    (hbbound : (∑' k, (b k)^2) ≤ D) :
    Tendsto (fun n => ∑' k, f (a n k)) atTop (𝓝 (∑' k, f (b k))) := by
  have hbzero : Tendsto b atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.tendsto 0 |>.comp hbsq.tendsto_atTop_zero
    simpa only [Function.comp_def, Real.sqrt_sq (hb _), Real.sqrt_zero] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := min R (ε / 3 / (C * D))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨r, hbr⟩ := (hbzero.eventually (gt_mem_nhds hη)).exists
  have hsmall : ∀ v : ℝ, v < η → C * v * D < ε / 3 := by
    intro v hv
    have h := (lt_div_iff₀ (mul_pos hC hD)).mp (hv.trans_le (min_le_right _ _))
    nlinarith
  have hbrR : b r ≤ R := (hbr.trans_le (min_le_left _ _)).le
  have hbdist : dist (∑ k ∈ Finset.range r, f (b k)) (∑' k, f (b k)) < ε / 3 := by
    rw [dist_comm, ← hfb.sum_add_tsum_nat_add r, dist_eq_norm, add_sub_cancel_left]
    exact (norm_tsum_comp_le_cubic_tail hC.le hcubic hb hbanti hbsq hbbound r hbrR).trans_lt
      (hsmall _ hbr)
  have hhead : Tendsto (fun n => ∑ k ∈ Finset.range r, f (a n k)) atTop
      (𝓝 (∑ k ∈ Finset.range r, f (b k))) :=
    tendsto_finsetSum _ fun k _ => (hf.tendsto (b k)).comp (hpoint k)
  filter_upwards [hbound, (hpoint r).eventually (gt_mem_nhds hbr),
    (Metric.tendsto_nhds.mp hhead) (ε / 3) (by positivity)] with n hn hnr hnhead
  have hndist : dist (∑' k, f (a n k)) (∑ k ∈ Finset.range r, f (a n k)) < ε / 3 := by
    rw [← (hfa n).sum_add_tsum_nat_add r, dist_eq_norm, add_sub_cancel_left]
    exact (norm_tsum_comp_le_cubic_tail hC.le hcubic (ha n) (hanti n) (hasq n) hn r
      (hnr.trans_le (min_le_left _ _)).le).trans_lt (hsmall _ hnr)
  calc
    dist (∑' k, f (a n k)) (∑' k, f (b k)) ≤
        dist (∑' k, f (a n k)) (∑ k ∈ Finset.range r, f (a n k)) +
        dist (∑ k ∈ Finset.range r, f (a n k)) (∑' k, f (b k)) := dist_triangle _ _ _
    _ ≤ dist (∑' k, f (a n k)) (∑ k ∈ Finset.range r, f (a n k)) +
        (dist (∑ k ∈ Finset.range r, f (a n k)) (∑ k ∈ Finset.range r, f (b k)) +
        dist (∑ k ∈ Finset.range r, f (b k)) (∑' k, f (b k))) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by linarith

theorem continuous_tsum_cubic_on_Omega {f : ℝ → ℂ} (hf : Continuous f)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hcubic : ∀ y : ℝ, 0 ≤ y → y ≤ R → ‖f y‖ ≤ C * y^3)
    {a : Omega → ℕ → ℝ} (hac : ∀ k, Continuous (fun ω => a ω k))
    (ha : ∀ ω k, 0 ≤ a ω k) (hanti : ∀ ω, Antitone (a ω))
    (hasq : ∀ ω, Summable (fun k => (a ω k)^2))
    (hδ : ∀ ω, (∑' k, (a ω k)^2) ≤ ω.delta)
    (hsf : ∀ ω, Summable (fun k => f (a ω k))) :
    Continuous (fun ω => ∑' k, f (a ω k)) := by
  apply SeqContinuous.continuous
  intro u ω hu
  have hD : 0 < ω.delta + 1 := by
    have hn : 0 ≤ ∑' k, (a ω k)^2 := tsum_nonneg (fun k => sq_nonneg (a ω k))
    linarith [hδ ω]
  have hbound : ∀ᶠ n in atTop, (∑' k, (a (u n) k)^2) ≤ ω.delta + 1 := by
    filter_upwards [((continuous_delta.tendsto ω).comp hu).eventually
      (gt_mem_nhds (lt_add_one ω.delta))] with n hn
    exact (hδ (u n)).trans hn.le
  exact tendsto_tsum_of_cubic_bound hf hC hR hD hcubic
    (fun n => ha (u n)) (fun n => hanti (u n)) (fun n => hasq (u n))
    (ha ω) (hanti ω) (hasq ω) (fun n => hsf (u n)) (hsf ω)
    (fun k => ((hac k).tendsto ω).comp hu) hbound ((hδ ω).trans (le_add_of_nonneg_right zero_le_one))

theorem continuous_tsum_gammaCompensatedLog_plus {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    Continuous (fun ω : Omega => ∑' k, gammaCompensatedLog (ω.alphaPlus k) θ x) := by
  apply continuous_tsum_cubic_on_Omega (continuous_gammaCompensatedLog θ x)
    (C := |x|^3 / θ^2 + 1) (R := θ / (2 * (|x| + 1))) (by positivity) (by positivity)
    _ continuous_alphaPlus_eval (fun ω => ω.plus_nonneg) (fun ω => ω.plus_antitone)
    (fun ω => ω.plus_sq_summable) _ (fun ω => summable_gammaCompensatedLog ω.plus_sq_summable θ x)
  · intro a ha har
    have hn : |a| * |x| / θ ≤ 1 / 2 := by
      rw [abs_of_nonneg ha, div_le_iff₀ hθ]
      have h := (le_div_iff₀ (by positivity : 0 < 2 * (|x| + 1))).mp har
      nlinarith [abs_nonneg x]
    exact (norm_gammaCompensatedLog_le_cubic hθ hn).trans (by
      rw [abs_of_nonneg ha]
      nlinarith [pow_nonneg ha 3])
  · intro ω
    unfold Omega.delta
    have hn : 0 ≤ ∑' k, (ω.alphaMinus k)^2 := tsum_nonneg (fun k => sq_nonneg (ω.alphaMinus k))
    linarith [ω.gamma2_nonneg]

theorem continuous_tsum_gammaCompensatedLog_minus {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    Continuous (fun ω : Omega => ∑' k, gammaCompensatedLog (-ω.alphaMinus k) θ x) := by
  apply continuous_tsum_cubic_on_Omega ((continuous_gammaCompensatedLog θ x).comp continuous_neg)
    (C := |x|^3 / θ^2 + 1) (R := θ / (2 * (|x| + 1))) (by positivity) (by positivity)
    _ continuous_alphaMinus_eval (fun ω => ω.minus_nonneg) (fun ω => ω.minus_antitone)
    (fun ω => ω.minus_sq_summable) _ (fun ω => summable_gammaCompensatedLog
      (by simpa only [neg_sq] using ω.minus_sq_summable) θ x)
  · intro a ha har
    have hn : |-a| * |x| / θ ≤ 1 / 2 := by
      rw [abs_neg, abs_of_nonneg ha, div_le_iff₀ hθ]
      have h := (le_div_iff₀ (by positivity : 0 < 2 * (|x| + 1))).mp har
      nlinarith [abs_nonneg x]
    exact (norm_gammaCompensatedLog_le_cubic hθ hn).trans (by
      rw [abs_neg, abs_of_nonneg ha]
      nlinarith [pow_nonneg ha 3])
  · intro ω
    unfold Omega.delta
    have hn : 0 ≤ ∑' k, (ω.alphaPlus k)^2 := tsum_nonneg (fun k => sq_nonneg (ω.alphaPlus k))
    linarith [ω.gamma2_nonneg]

theorem tsum_gammaCompensatedLog_eq {a : ℕ → ℝ}
    (ha : Summable (fun k => (a k)^2)) (θ x : ℝ) :
    (∑' k, gammaCompensatedLog (a k) θ x) = (∑' k, gammaLog (a k) θ x) +
      ((∑' k, (a k)^2 : ℝ) : ℂ) * (x : ℂ)^2 / (2 * (θ : ℂ)) := by
  have hsq : Summable (fun k => (a k : ℂ)^2) := by
    have h : Summable (fun k => (((a k)^2 : ℝ) : ℂ)) := Complex.summable_ofReal.mpr ha
    simpa only [Complex.ofReal_pow] using h
  unfold gammaCompensatedLog
  rw [(summable_gammaLog ha θ x).tsum_add
    ((hsq.mul_right ((x : ℂ)^2)).div_const (2 * (θ : ℂ))),
    tsum_div_const, tsum_mul_right]
  have hc : (∑' k, (a k : ℂ)^2) = ((∑' k, (a k)^2 : ℝ) : ℂ) := by
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_tsum]
  rw [hc]

theorem characteristic_eq_exp_compensated (t : PositiveTheta) (ω : Omega) (x : ℝ) :
    characteristic ω (.finite t) x = Complex.exp
      (Complex.I * (ω.gamma1 : ℂ) * (x : ℂ) - (ω.delta : ℂ) * (x : ℂ)^2 / (2 * (t.val : ℂ)) +
        (∑' k, gammaCompensatedLog (ω.alphaPlus k) t.val x) +
        ∑' k, gammaCompensatedLog (-ω.alphaMinus k) t.val x) := by
  rw [characteristic, tprod_gammaFactor_eq_exp ω.plus_sq_summable t.val x t.property.ne',
    tprod_gammaFactor_eq_exp (by simpa only [neg_sq] using ω.minus_sq_summable) t.val x t.property.ne',
    ← Complex.exp_add, ← Complex.exp_add,
    tsum_gammaCompensatedLog_eq ω.plus_sq_summable,
    tsum_gammaCompensatedLog_eq (by simpa only [neg_sq] using ω.minus_sq_summable)]
  congr 1
  simp only [neg_sq, Omega.delta]
  push_cast
  ring

theorem continuous_characteristic_finite (t : PositiveTheta) (x : ℝ) :
    Continuous (fun ω : Omega => characteristic ω (.finite t) x) := by
  have hp := continuous_tsum_gammaCompensatedLog_plus t.property x
  have hm := continuous_tsum_gammaCompensatedLog_minus t.property x
  have hg : Continuous (fun ω : Omega => Complex.I * (ω.gamma1 : ℂ) * (x : ℂ) -
      (ω.delta : ℂ) * (x : ℂ)^2 / (2 * (t.val : ℂ))) := by
    have h1 := Complex.continuous_ofReal.comp continuous_gamma1
    have hd := Complex.continuous_ofReal.comp continuous_delta
    fun_prop
  simpa only [characteristic_eq_exp_compensated, Pi.add_apply] using ((hg.add hp).add hm).cexp

theorem continuous_finiteDiagonalLaw (t : PositiveTheta) :
    Continuous (fun ω : Omega => (finiteDiagonalLaw t ω).toProbabilityMeasure) := by
  apply SeqContinuous.continuous
  intro u ω hu
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro x
  change Tendsto (fun n => charFun (finiteDiagonalLaw t (u n)) x) atTop
    (𝓝 (charFun (finiteDiagonalLaw t ω) x))
  simpa only [charFun_finiteDiagonalLaw, Function.comp_def] using
    ((continuous_characteristic_finite t x).tendsto ω).comp hu

end OrbitalBeta.Foundations
