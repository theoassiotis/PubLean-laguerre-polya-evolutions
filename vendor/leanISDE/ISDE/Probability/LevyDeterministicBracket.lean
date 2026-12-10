import ISDE.Probability.LevyDeterministicBracketTaylor
import MatrixBougerol.CharacteristicIncrementLaw
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Lévy's deterministic-bracket characterization for continuous real
martingales. Predictable first and centered second Taylor terms have zero
past-event mean. The resulting recurrence gives the Gaussian multiplier. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal

section Characterization

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private theorem setIntegral_eq_zero_of_condExp_eq_zero
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[m] A)
    {W : Ω → ℝ} (hW : Integrable W P) (hZ : P[W | m] =ᵐ[P] 0) :
    (∫ w in A, W w ∂P) = 0 := by
  rw [← setIntegral_condExp hm hW hA]
  rw [integral_congr_ae (ae_restrict_of_ae hZ)]
  simp

private theorem weighted_squareIncrement_centered_condExp_zero
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (q : ℝ≥0)
    (hSquare : Martingale (fun t w => M t w ^ 2 - (q : ℝ) * (t : ℝ)) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ)
    (C : ℝ) (hξb : ∀ᵐ w ∂P, ‖ξ w‖ ≤ C) :
    let Z (w : Ω) := (M t w - M s w)^2 - (q : ℝ) * ((t : ℝ) - (s : ℝ))
    Integrable (fun w => ξ w * Z w) P ∧
      P[fun w => ξ w * Z w | ℱ s] =ᵐ[P] 0 := by
  let V (t : ℝ≥0) (_ : Ω) := (q : ℝ) * (t : ℝ)
  let Z (w : Ω) := (M t w - M s w)^2 - (q : ℝ) * ((t : ℝ) - (s : ℝ))
  have h₂ := memLp_of_deterministicBracket ℱ M q hSquare hM
  have hZ : Integrable Z P :=
    (((h₂ t).sub (h₂ s)).integrable_sq).sub (integrable_const _)
  have hZ0 : P[Z | ℱ s] =ᵐ[P] 0 := by
    have h := martingale_mixedIncrement_sub_compensator_condExp_zero ℱ M M V hM hM h₂ h₂
      (by simpa only [pow_two, V] using hSquare) hst
    have he : Z = (fun w => (M t w - M s w) * (M t w - M s w) - (V t w - V s w)) := by
      funext w
      dsimp only [Z, V]
      ring
    rwa [he]
  have hi : Integrable (ξ * Z) P := hZ.bdd_mul (hξ.mono (ℱ.le s)).aestronglyMeasurable hξb
  refine ⟨hi, ?_⟩
  have h := condExp_mul_of_stronglyMeasurable_left hξ hi hZ
  filter_upwards [h, hZ0] with w hw hzero
  change P[ξ * Z | ℱ s] w = 0
  simpa only [Pi.mul_apply, hzero, Pi.zero_apply, mul_zero] using hw

private theorem abs_recurrence_error_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (b e : ℕ → ℝ) (h : ∀ j, b (j+1) = a * b j + e j) (j : ℕ) :
    |b j - a^j * b 0| ≤ ∑ i ∈ Finset.range j, |e i| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [h, pow_succ', Finset.sum_range_succ]
    have he : a * b j + e j - a * a^j * b 0 = a * (b j - a^j*b 0) + e j := by ring
    rw [he]
    calc
      _ ≤ |a * (b j - a^j*b 0)| + |e j| := abs_add_le _ _
      _ = a * |b j - a^j*b 0| + |e j| := by rw [abs_mul, abs_of_nonneg ha0]
      _ ≤ |b j - a^j*b 0| + |e j| := by
        exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) ha1) _
      _ ≤ _ := add_le_add_left ih _

private theorem event_mean_decay_of_deterministicBracket
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w)) (q : ℝ≥0)
    (hSquare : Martingale (fun t w => M t w ^ 2 - (q : ℝ) * (t : ℝ)) ℱ P)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hg1 : ∀ x, ‖g x‖ ≤ 1) (hdg1 : ∀ x, ‖deriv g x‖ ≤ 1)
    (hg2 : iteratedDeriv 2 g = -g) (hgu : UniformContinuous g)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, g (M t w) ∂P) =
      Real.exp (-(q : ℝ) * ((t : ℝ) - (s : ℝ)) / 2) * ∫ w in A, g (M s w) ∂P := by
  let u := shiftedUniformItoTime s t
  let a : ℝ := (q : ℝ) * ((t : ℝ) - (s : ℝ)) / 2
  let b (n j : ℕ) := ∫ w in A, g (M (u n j) w) ∂P
  let β (n : ℕ) : ℝ := 1 + (-a) / (n+1)
  let R (n j : ℕ) (w : Ω) :=
    secondOrderTaylorRemainder g (M (u n j) w) (M (u n (j+1)) w)
  have h₂ := memLp_of_deterministicBracket ℱ M q hSquare hM
  have hG (r : ℝ≥0) : Integrable (fun w => g (M r w)) P :=
    (integrable_const (1 : ℝ)).mono' (hg.continuous.comp_aestronglyMeasurable
      (hM.integrable r).aestronglyMeasurable) (Eventually.of_forall fun w => hg1 (M r w))
  have hstep (n j : ℕ) : Integrable (R n j) P ∧
      b n (j+1) = β n * b n j + ∫ w in A, R n j w ∂P := by
    let v := u n j
    let z := u n (j+1)
    have hvz : v ≤ z := shiftedUniformItoTime_mono s t n j.le_succ
    have hsv : s ≤ v := by
      simpa only [v, u, shiftedUniformItoTime_zero] using shiftedUniformItoTime_mono s t n (Nat.zero_le j)
    have haV : MeasurableSet[ℱ v] A := ℱ.mono hsv A hA
    let V (w : Ω) := M z w - M v w
    let G (w : Ω) := g (M v w)
    let dG (w : Ω) := deriv g (M v w)
    let L (w : Ω) := dG w * V w
    let W (w : Ω) := G w * (V w ^ 2 - (q : ℝ) * ((z : ℝ) - (v : ℝ)))
    have hGa : StronglyMeasurable[ℱ v] G :=
      hg.continuous.comp_stronglyMeasurable (hM.stronglyMeasurable v)
    have hdGa : StronglyMeasurable[ℱ v] dG :=
      (hg.continuous_deriv (by norm_num)).comp_stronglyMeasurable (hM.stronglyMeasurable v)
    have hVi : Integrable V P := (hM.integrable z).sub (hM.integrable v)
    have hLi : Integrable L P := hVi.bdd_mul (hdGa.mono (ℱ.le v)).aestronglyMeasurable
      (Eventually.of_forall fun w => hdg1 (M v w))
    have hL0 : (∫ w in A, L w ∂P) = 0 := setIntegral_eq_zero_of_condExp_eq_zero (ℱ.le v) haV hLi
      (martingale_predictable_increment_condExp_zero_of_integrable ℱ M hM hvz dG hdGa hLi)
    obtain ⟨hWi, hWz⟩ := weighted_squareIncrement_centered_condExp_zero ℱ M hM q hSquare
      hvz G hGa 1 (Eventually.of_forall fun w => hg1 (M v w))
    have hW0 : (∫ w in A, W w ∂P) = 0 :=
      setIntegral_eq_zero_of_condExp_eq_zero (ℱ.le v) haV (show Integrable W P from hWi) hWz
    have htime : (z : ℝ) - (v : ℝ) = ((t : ℝ) - (s : ℝ)) / (n+1) := by
      rw [show (z : ℝ) - (v : ℝ) =
        ((shiftedUniformItoTime s t n (j+1) : ℝ≥0) : ℝ) - (shiftedUniformItoTime s t n j : ℝ) from rfl,
        shiftedUniformItoTime_increment, NNReal.coe_sub hst]
    have hEq (w : Ω) : g (M z w) = (β n * G w + L w - (1/2) * W w) + R n j w := by
      simp only [R, secondOrderTaylorRemainder, v, z, V, G, L, W, dG, hg2, Pi.neg_apply]
      rw [show ((u n (j+1) : ℝ≥0) : ℝ) - (u n j : ℝ) =
        ((t : ℝ) - (s : ℝ)) / (n+1) from htime]
      dsimp only [β, a]
      ring
    have hβG : Integrable (fun w => β n * G w) P := (hG v).const_mul (β n)
    have hBG : Integrable (fun w => β n * G w + L w) P := hβG.add hLi
    have hW2 : Integrable (fun w => (1/2) * W w) P := (show Integrable W P from hWi).const_mul (1/2)
    have hBase : Integrable (fun w => β n * G w + L w - (1/2) * W w) P := hBG.sub hW2
    have hRi : Integrable (R n j) P := ((hG z).sub hBase).congr
      (Eventually.of_forall fun w => by
        simp only [Pi.sub_apply]
        linarith only [hEq w])
    refine ⟨hRi, ?_⟩
    change (∫ w in A, g (M z w) ∂P) = _
    have hh := integral_congr_ae (ae_of_all (P.restrict A) hEq)
    rw [integral_add hBase.integrableOn hRi.integrableOn,
      integral_sub hBG.integrableOn hW2.integrableOn,
      integral_add hβG.integrableOn hLi.integrableOn,
      integral_const_mul, integral_const_mul, hL0, hW0] at hh
    simpa only [mul_zero, sub_zero, add_zero, b, G, v] using hh
  have hRem := tendsto_integral_absTaylorRemainder_of_deterministicBracket ℱ M hM hMc q hSquare
    g hg 1 (fun x => by simpa only [hg2, Pi.neg_apply, norm_neg, NNReal.coe_one] using hg1 x)
    (by rw [hg2]; exact hgu.neg) hst
  have hPos : 0 ≤ a := by
    dsimp only [a]
    exact div_nonneg (mul_nonneg q.coe_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))) (by norm_num)
  have hFine : ∀ᶠ n : ℕ in atTop, a ≤ (n : ℝ) := by
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)
  let bEnd := ∫ w in A, g (M t w) ∂P
  let bStart := ∫ w in A, g (M s w) ∂P
  have hB (n : ℕ) (hn : a ≤ (n : ℝ)) :
      |bEnd - β n ^ (n+1) * bStart| ≤
        ∫ w, ∑ j ∈ Finset.range (n+1), ‖R n j w‖ ∂P := by
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hβ0 : 0 ≤ β n := by
      dsimp only [β]
      rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ hden, one_mul]
      linarith only [hn]
    have hβ1 : β n ≤ 1 := by
      dsimp only [β]
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hPos) hden.le)
    have h := abs_recurrence_error_le (β n) hβ0 hβ1 (b n) (fun j => ∫ w in A, R n j w ∂P)
      (fun j => (hstep n j).2) (n+1)
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), |∫ w in A, R n j w ∂P| := by
        simpa only [b, u, bEnd, bStart, shiftedUniformItoTime_zero, shiftedUniformItoTime_last hst] using h
      _ ≤ ∑ j ∈ Finset.range (n+1), ∫ w, ‖R n j w‖ ∂P := by
        apply Finset.sum_le_sum
        intro j _
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans
          (setIntegral_le_integral (hstep n j).1.norm (Eventually.of_forall fun w => norm_nonneg _))
      _ = _ := (integral_finsetSum _ (fun j _ => (hstep n j).1.norm)).symm
  have hβlim : Tendsto (fun n : ℕ => β n ^ (n+1)) atTop (𝓝 (Real.exp (-a))) := by
    apply ((Real.tendsto_one_add_div_pow_exp (-a)).comp (tendsto_add_atTop_nat 1)).congr
    intro n
    simp only [β, Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have hDiffLim : Tendsto (fun n : ℕ => |bEnd - β n ^ (n+1) * bStart|) atTop
      (𝓝 |bEnd - Real.exp (-a) * bStart|) :=
    (tendsto_const_nhds.sub (hβlim.mul_const bStart)).abs
  have hZero : Tendsto (fun n : ℕ => |bEnd - β n ^ (n+1) * bStart|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) (hFine.mono fun n hn => hB n hn) hRem
  have hEq0 := abs_eq_zero.mp (tendsto_nhds_unique hDiffLim hZero)
  have he : -a = -(q : ℝ) * ((t : ℝ) - (s : ℝ)) / 2 := by dsimp only [a]; ring
  simpa only [bEnd, bStart, he] using sub_eq_zero.mp hEq0

/-- The exponential compensation of a harmonic test function of a continuous
martingale is a martingale when its square has a deterministic linear
compensator. -/
theorem harmonic_martingale_of_deterministicBracket
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w)) (q : ℝ≥0)
    (hSquare : Martingale (fun t w => M t w ^ 2 - (q : ℝ) * (t : ℝ)) ℱ P)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hg1 : ∀ x, ‖g x‖ ≤ 1) (hdg1 : ∀ x, ‖deriv g x‖ ≤ 1)
    (hg2 : iteratedDeriv 2 g = -g) (hgu : UniformContinuous g) :
    Martingale (fun (t : ℝ≥0) w => Real.exp ((q : ℝ) * (t : ℝ) / 2) * g (M t w)) ℱ P := by
  let Y (t : ℝ≥0) (w : Ω) := Real.exp ((q : ℝ) * (t : ℝ) / 2) * g (M t w)
  have hy : StronglyAdapted ℱ Y := fun t => stronglyMeasurable_const.mul
    (hg.continuous.comp_stronglyMeasurable (hM.stronglyMeasurable t))
  have hi (t : ℝ≥0) : Integrable (Y t) P := by
    have hG : Integrable (fun w => g (M t w)) P :=
      (integrable_const (1 : ℝ)).mono' (hg.continuous.comp_aestronglyMeasurable
        (hM.integrable t).aestronglyMeasurable) (Eventually.of_forall fun w => hg1 (M t w))
    exact hG.const_mul _
  refine ⟨hy, fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) (fun A hA _ => ?_) (hy s).aestronglyMeasurable
  have h := event_mean_decay_of_deterministicBracket ℱ M hM hMc q hSquare
    g hg hg1 hdg1 hg2 hgu hst A hA
  simp only [integral_const_mul, h, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- For every real frequency, the two compensated trigonometric functions
of a continuous martingale with linear bracket are actual martingales. -/
theorem compensated_trig_martingales_of_deterministicBracket
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w)) (q : ℝ≥0)
    (hSquare : Martingale (fun t w => M t w ^ 2 - (q : ℝ) * (t : ℝ)) ℱ P) (θ : ℝ) :
    Martingale (fun (t : ℝ≥0) w => Real.exp (θ^2 * (q : ℝ) * (t : ℝ) / 2) *
      Real.cos (θ * M t w)) ℱ P ∧
    Martingale (fun (t : ℝ≥0) w => Real.exp (θ^2 * (q : ℝ) * (t : ℝ) / 2) *
      Real.sin (θ * M t w)) ℱ P := by
  let X (t : ℝ≥0) (w : Ω) := θ * M t w
  let v : ℝ≥0 := ⟨θ^2 * (q : ℝ), by positivity⟩
  have hX : Martingale X ℱ P := hM.smul θ
  have hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w) := hMc.mono fun _ h => continuous_const.mul h
  have hV : Martingale (fun t w => X t w ^ 2 - (v : ℝ) * (t : ℝ)) ℱ P := by
    convert hSquare.smul (θ^2) using 1
    funext t w
    change (θ * M t w)^2 - θ^2 * (q : ℝ) * (t : ℝ) =
      θ^2 * (M t w ^ 2 - (q : ℝ) * (t : ℝ))
    ring
  have hcos2 : iteratedDeriv 2 Real.cos = -Real.cos := by
    have h := Real.iteratedDeriv_even_cos 1
    funext x
    simpa only [mul_one, pow_one, Pi.mul_apply, Pi.neg_apply, Pi.ofNat_apply, Pi.neg_def,
      neg_one_mul] using congrFun h x
  have hsin2 : iteratedDeriv 2 Real.sin = -Real.sin := by
    have h := Real.iteratedDeriv_even_sin 1
    funext x
    simpa only [mul_one, pow_one, Pi.mul_apply, Pi.neg_apply, Pi.ofNat_apply, Pi.neg_def,
      neg_one_mul] using congrFun h x
  exact ⟨harmonic_martingale_of_deterministicBracket ℱ X hX hXc v hV
    Real.cos Real.contDiff_cos (fun x => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one x)
    (fun x => by simpa only [Real.deriv_cos, norm_neg, Real.norm_eq_abs] using Real.abs_sin_le_one x)
    hcos2 Real.lipschitzWith_cos.uniformContinuous,
    harmonic_martingale_of_deterministicBracket ℱ X hX hXc v hV
      Real.sin Real.contDiff_sin (fun x => by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one x)
      (fun x => by simpa only [Real.deriv_sin, Real.norm_eq_abs] using Real.abs_cos_le_one x)
      hsin2 Real.lipschitzWith_sin.uniformContinuous⟩

/-- The centered Gaussian increment law restricted to any event in the
given past, with variance equal to bracket rate times elapsed time. -/
theorem map_restrict_increment_of_deterministicBracket
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w)) (q : ℝ≥0)
    (hSquare : Martingale (fun t w => M t w ^ 2 - (q : ℝ) * (t : ℝ)) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (fun w => M t w - M s w) = P A • gaussianReal 0 (q * (t-s)) :=
  MatrixBougerol.CharacteristicIncrementLaw.map_restrict_increment_of_trig_martingales ℱ M
    hM.stronglyAdapted q
    (fun θ => (compensated_trig_martingales_of_deterministicBracket ℱ M hM hMc q hSquare θ).1)
    (fun θ => (compensated_trig_martingales_of_deterministicBracket ℱ M hM hMc q hSquare θ).2)
    hst A hA

end Characterization

end ISDE
