module

public import OrbitalBeta.Foundations.DiagonalContinuity
public import OrbitalBeta.Foundations.OVLimits
public import OrbitalBeta.Foundations.TraceMoments

/-! One-step Gamma weighted trace limits. No assertion about bottom orbital
marginals or joint exchangeability is made in this module. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal NNReal

namespace OrbitalBeta.Foundations
open Draft

def rowBoundary (a : Array) (n : ℕ) : Omega :=
  omegaOfDelta (statisticCoordinates a n) (statisticCoordinates_valid a n)

@[simp] theorem rowBoundary_coordinates (a : Array) (n : ℕ) :
    (rowBoundary a n).deltaCoordinates = statisticCoordinates a n :=
  omegaOfDelta_coordinates _ _

theorem rowBoundary_gamma2 (a : Array) (n : ℕ) : (rowBoundary a n).gamma2 = 0 := by
  have hp : (∑' k, (alphaPlusAt a n k)^2) = ∑ k ∈ Finset.range (n+1), (alphaPlusAt a n k)^2 := by
    apply tsum_eq_sum
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [alphaPlusAt, not_lt.mpr hk]
  have hm : (∑' k, (alphaMinusAt a n k)^2) = ∑ k ∈ Finset.range (n+1), (alphaMinusAt a n k)^2 := by
    apply tsum_eq_sum
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [alphaMinusAt, not_lt.mpr hk]
  have hd := deltaAt_eq_sum_alphaAt_sq a n
  rw [Fin.sum_univ_eq_sum_range (fun k => (alphaPlusAt a n k)^2) (n+1),
    Fin.sum_univ_eq_sum_range (fun k => (alphaMinusAt a n k)^2) (n+1)] at hd
  change deltaAt a n - ((∑' k, (alphaPlusAt a n k)^2) + ∑' k, (alphaMinusAt a n k)^2) = 0
  rw [hp, hm, hd, sub_self]

theorem tendsto_rowBoundary_of_ovLimit {a : Array} {ω : Omega} (h : OVLimit a ω) :
    Tendsto (rowBoundary a) atTop (𝓝 ω) := by
  apply isEmbedding_deltaCoordinates.tendsto_nhds_iff.mpr
  simpa only [Function.comp_def, rowBoundary_coordinates] using
    tendsto_statisticCoordinates h.1 h.2.1 h.2.2.1 h.2.2.2

theorem tendsto_finiteDiagonalLaw_rowBoundary {a : Array} {ω : Omega}
    (t : PositiveTheta) (h : OVLimit a ω) :
    Tendsto (fun n => (finiteDiagonalLaw t (rowBoundary a n)).toProbabilityMeasure)
      atTop (𝓝 (finiteDiagonalLaw t ω).toProbabilityMeasure) := by
  simpa only [Function.comp_def] using
    ((continuous_finiteDiagonalLaw t).tendsto ω).comp (tendsto_rowBoundary_of_ovLimit h)

theorem gammaMeasure_rateOne_div (t : PositiveTheta) :
    (gammaMeasure t.val 1).map (fun y : ℝ => y / t.val) = gammaMeasure t.val t.val := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) := isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  let : IsProbabilityMeasure (gammaMeasure t.val t.val) := isProbabilityMeasure_gammaMeasure t.property t.property
  apply Measure.ext_of_charFun
  funext x
  rw [show (fun y : ℝ => y / t.val) = (fun y => (1 / t.val) * y) by funext y; ring,
    charFun_map_mul, charFun_gammaMeasure t.property zero_lt_one,
    charFun_gammaMeasure t.property t.property]
  congr 2
  push_cast
  ring

def gammaTraceNoise (t : PositiveTheta) : Measure (ℕ → ℝ) :=
  letI : IsProbabilityMeasure (gammaMeasure t.val 1) := isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  Measure.infinitePi (fun _ : ℕ => gammaMeasure t.val 1)

instance gammaTraceNoise_isProbabilityMeasure (t : PositiveTheta) : IsProbabilityMeasure (gammaTraceNoise t) := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) := isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  unfold gammaTraceNoise
  infer_instance

theorem gammaTraceNoise_map_eval (t : PositiveTheta) (k : ℕ) :
    (gammaTraceNoise t).map (fun g => g k) = gammaMeasure t.val 1 := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) := isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  exact Measure.infinitePi_map_eval _ k

theorem gammaTraceNoise_iIndepFun (t : PositiveTheta) :
    iIndepFun (fun k (g : ℕ → ℝ) => g k) (gammaTraceNoise t) := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) := isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  exact iIndepFun_infinitePi (X := fun _ (y : ℝ) => y) (fun _ => measurable_id)

def unnormalizedGammaTrace (t : PositiveTheta) {N : ℕ} (b : Row N) (g : ℕ → ℝ) : ℝ :=
  ∑ j : Fin N, (b.val j / (N : ℝ)) * (g j.val / t.val)

theorem measurable_unnormalizedGammaTrace (t : PositiveTheta) {N : ℕ} (b : Row N) :
    Measurable (unnormalizedGammaTrace t b) :=
  Finset.measurable_fun_sum Finset.univ fun j _ => measurable_const.mul
    ((show Measurable (fun g : ℕ → ℝ => g j.val) from measurable_pi_apply j.val).div_const t.val)

instance unnormalizedGammaTrace_isProbabilityMeasure (t : PositiveTheta) {N : ℕ} (b : Row N) :
    IsProbabilityMeasure ((gammaTraceNoise t).map (unnormalizedGammaTrace t b)) := by
  infer_instance

theorem charFun_uncentered_normalizedGamma (t : PositiveTheta) (α x : ℝ) :
    charFun ((gammaMeasure t.val t.val).map (fun y : ℝ => α*y)) x =
      Complex.exp (Complex.I * (α : ℂ) * (x : ℂ)) * gammaFactor α t.val x := by
  rw [show (fun y : ℝ => α*y) = (fun z : ℝ => z+α) ∘ (fun y : ℝ => α*(y-1)) by funext y; dsimp; ring,
    ← Measure.map_map (by fun_prop) (by fun_prop), charFun_map_add_const,
    charFun_centered_scaled_gammaMeasure t.property]
  rw [mul_comm]
  apply congrArg (fun z : ℂ => z * gammaFactor α t.val x)
  apply congrArg Complex.exp
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  ring

theorem gammaFactor_split_max (z θ x : ℝ) :
    gammaFactor (max z 0) θ x * gammaFactor (-max (-z) 0) θ x = gammaFactor z θ x := by
  have hzero : gammaFactor 0 θ x = 1 := by simp [gammaFactor]
  by_cases hz : 0 ≤ z
  · simp [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), hzero]
  · have hz' : z ≤ 0 := le_of_not_ge hz
    simp [max_eq_right hz', max_eq_left (neg_nonneg.mpr hz'), hzero]

set_option backward.isDefEq.respectTransparency false in
theorem prod_gammaFactor_row_split (a : Array) (n : ℕ) (θ x : ℝ) :
    (∏ j : Fin (n+1), gammaFactor ((a n).val j / (n+1 : ℕ)) θ x) =
      (∏ k ∈ Finset.range (n+1), gammaFactor (alphaPlusAt a n k) θ x) *
        ∏ k ∈ Finset.range (n+1), gammaFactor (-alphaMinusAt a n k) θ x := by
  rw [← Fin.prod_univ_eq_prod_range (fun k => gammaFactor (alphaPlusAt a n k) θ x) (n+1),
    ← Fin.prod_univ_eq_prod_range (fun k => gammaFactor (-alphaMinusAt a n k) θ x) (n+1)]
  have hm : (∏ k : Fin (n+1), gammaFactor (-alphaMinusAt a n k) θ x) =
      ∏ k : Fin (n+1), gammaFactor (-(max (-(a n).val k) 0 / (n+1 : ℕ))) θ x := by
    simpa only [alphaMinusAt, dite_eq_left (Fin.is_lt _), Fin.revPerm_apply, Fin.rev,
      Nat.add_sub_add_right] using (Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin (n+1)))
        (fun k => gammaFactor (-(max (-(a n).val k) 0 / (n+1 : ℕ))) θ x))
  rw [hm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [alphaPlusAt, dite_eq_left j.is_lt]
  rw [← max_div_div_right (Nat.cast_nonneg (n+1)), zero_div,
    ← max_div_div_right (Nat.cast_nonneg (n+1)), zero_div, neg_div]
  exact (gammaFactor_split_max ((a n).val j / (n+1 : ℕ)) θ x).symm

theorem characteristic_rowBoundary (t : PositiveTheta) (a : Array) (n : ℕ) (x : ℝ) :
    characteristic (rowBoundary a n) (.finite t) x =
      Complex.exp (Complex.I * (gamma1At a n : ℂ) * (x : ℂ)) *
        ∏ j : Fin (n+1), gammaFactor ((a n).val j / (n+1 : ℕ)) t.val x := by
  have hp : (∏' k, gammaFactor (alphaPlusAt a n k) t.val x) =
      ∏ k ∈ Finset.range (n+1), gammaFactor (alphaPlusAt a n k) t.val x := by
    apply tprod_eq_prod
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [alphaPlusAt, not_lt.mpr hk, gammaFactor]
  have hm : (∏' k, gammaFactor (-alphaMinusAt a n k) t.val x) =
      ∏ k ∈ Finset.range (n+1), gammaFactor (-alphaMinusAt a n k) t.val x := by
    apply tprod_eq_prod
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp [alphaMinusAt, not_lt.mpr hk, gammaFactor]
  unfold characteristic
  rw [rowBoundary_gamma2]
  change Complex.exp (Complex.I * (gamma1At a n : ℂ) * (x : ℂ) - 0 * (x : ℂ)^2 / (2 * (t.val : ℂ))) *
    (∏' k, gammaFactor (alphaPlusAt a n k) t.val x) *
    (∏' k, gammaFactor (-alphaMinusAt a n k) t.val x) = _
  rw [hp, hm, prod_gammaFactor_row_split]
  simp only [zero_mul, zero_div, sub_zero, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem charFun_unnormalizedGammaTrace (t : PositiveTheta) (a : Array) (n : ℕ) (x : ℝ) :
    charFun ((gammaTraceNoise t).map (unnormalizedGammaTrace t (a n))) x =
      characteristic (rowBoundary a n) (.finite t) x := by
  have hi := iIndepFun.precomp (g := fun j : Fin (n+1) => j.val) Fin.val_injective (gammaTraceNoise_iIndepFun t)
  have hit := hi.comp (fun j y => ((a n).val j / (n+1 : ℕ)) * (y / t.val))
    (fun _ => measurable_const.mul (measurable_id.div_const t.val))
  have hterm (j : Fin (n+1)) :
      (gammaTraceNoise t).map (fun g => ((a n).val j / (n+1 : ℕ)) * (g j.val / t.val)) =
        (gammaMeasure t.val t.val).map (fun y => ((a n).val j / (n+1 : ℕ)) * y) := by
    let α : ℝ := (a n).val j / (n+1 : ℕ)
    change (gammaTraceNoise t).map (fun g => α * (g j.val / t.val)) =
      (gammaMeasure t.val t.val).map (fun y => α*y)
    rw [show (fun g : ℕ → ℝ => α*(g j.val/t.val)) =
      (fun y : ℝ => α*(y/t.val)) ∘ (fun g : ℕ → ℝ => g j.val) from rfl,
      ← Measure.map_map (μ := gammaTraceNoise t)
        (g := fun y : ℝ => α*(y/t.val)) (f := fun g : ℕ → ℝ => g j.val)
        (measurable_const.mul (measurable_id.div_const t.val)) (measurable_pi_apply j.val),
      gammaTraceNoise_map_eval,
      show (fun y : ℝ => α*(y/t.val)) = (fun y : ℝ => α*y) ∘ (fun y : ℝ => y/t.val) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gammaMeasure_rateOne_div]
  have hcf : charFun ((gammaTraceNoise t).map (unnormalizedGammaTrace t (a n))) x =
      ∏ j : Fin (n+1), charFun ((gammaTraceNoise t).map
        (fun g => ((a n).val j / (n+1 : ℕ)) * (g j.val / t.val))) x := by
    change charFun ((gammaTraceNoise t).map (fun g : ℕ → ℝ =>
      ∑ j : Fin (n+1), ((a n).val j / (n+1 : ℕ)) * (g j.val / t.val))) x = _
    simpa only [unnormalizedGammaTrace, Function.comp_def, Finset.prod_apply,
      Pi.mul_apply, Pi.div_apply, id_eq] using
      congrFun (hit.charFun_map_fun_sum_eq_prod (fun j : Fin (n+1) =>
        ((measurable_const.mul (measurable_id.div_const t.val)).comp
          (show Measurable (fun g : ℕ → ℝ => g j.val) from measurable_pi_apply j.val)).aemeasurable)) x
  rw [hcf]
  simp_rw [hterm, charFun_uncentered_normalizedGamma]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, characteristic_rowBoundary]
  congr 2
  unfold gamma1At rowSum
  rw [Finset.sum_div]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

theorem unnormalizedGammaTrace_law (t : PositiveTheta) (a : Array) (n : ℕ) :
    (gammaTraceNoise t).map (unnormalizedGammaTrace t (a n)) =
      finiteDiagonalLaw t (rowBoundary a n) := by
  apply Measure.ext_of_charFun
  exact funext fun x => (charFun_unnormalizedGammaTrace t a n x).trans
    (charFun_finiteDiagonalLaw t (rowBoundary a n) x).symm

theorem tendsto_unnormalizedGammaTraceLaw {a : Array} {ω : Omega}
    (t : PositiveTheta) (h : OVLimit a ω) :
    Tendsto (fun n => ((gammaTraceNoise t).map (unnormalizedGammaTrace t (a n))).toProbabilityMeasure)
      atTop (𝓝 (finiteDiagonalLaw t ω).toProbabilityMeasure) := by
  simpa only [unnormalizedGammaTrace_law] using tendsto_finiteDiagonalLaw_rowBoundary t h

end OrbitalBeta.Foundations
