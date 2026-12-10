import GLNSpde.Entire.HuaPickrellLogItoCoefficients
import GLNSpde.Entire.HuaPickrellSPDEJetPrimitive
import GLNSpde.Stochastic.ContinuousMartingaleVectorItoBracket
import GLNSpde.Stochastic.ComplexProjectionMartingales

/-! Pathwise identification of the stopped vector Itô residual with
the logarithmic-derivative residual on a zero-free window. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology BigOperators

namespace GLNSpde
open Draft LaguerreGeneral.Internal

private theorem integral_mul_IocIndicator
    {E : Type*} [NormedField E] [NormedSpace ℝ E] [CompleteSpace E]
    (g a : ℝ → E) (t u : Time) :
    (∫ r in (0 : ℝ)..(t : ℝ), g r * (Ioc (0 : ℝ) (u : ℝ)).indicator a r) =
      ∫ r in (0 : ℝ)..((min t u : Time) : ℝ), g r * a r := by
  have he : (fun r => g r * (Ioc (0 : ℝ) (u : ℝ)).indicator a r) =
      (Ioc (0 : ℝ) (u : ℝ)).indicator (fun r => g r * a r) := by
    funext r
    by_cases hr : r ∈ Ioc (0 : ℝ) (u : ℝ) <;> simp [hr]
  rw [he, intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_of_le (min t u).coe_nonneg, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc, max_self, NNReal.coe_min, min_comm]

private theorem projection_mul_real (L : ℂ →L[ℝ] ℝ) (a : ℂ) (b : ℝ) :
    L (a * (b : ℂ)) = L a * b := by
  rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

/-- The stopped quotient has the exact spectral derivative of (68)'s
drift when integrated over a window on which the denominator stays nonzero. -/
theorem hpVectorItoDrift_eq_timeIntegral
    {μ : PathLaw (LP (1/2))} (s z w : ℂ) (τ : HPJetPath → Time) (site : Bool)
    (L : ℂ →L[ℝ] ℝ)
    (D : BoundedContinuousSemimartingale pathFiltration μ.toMeasure (hpStoppedJetProcess z w τ))
    (hD : ∀ i r p, D.drift i r p =
      (Ioc (0 : ℝ) (τ p : ℝ)).indicator
        (fun u => hpSpectralJetDrift s z w i (p u.toNNReal)) r)
    (hC : ∀ i j r p, D.covariance i j r p =
      (Ioc (0 : ℝ) (τ p : ℝ)).indicator
        (fun u => hpSpectralJetRealCovariance z w i j (p u.toNNReal)) r)
    (p : HPJetPath) (t : Time)
    (hZero : ∀ q ≤ τ p, (p q).val.val (hpJetSite z w site) ≠ 0) :
    vectorItoDrift D (fun x => L (hpJetLinear site true x / hpJetLinear site false x)) t p =
      L (timeIntegral (fun q => deriv (hpLogarithmicDrift s (p q).val) (hpJetSite z w site))
        (min t (τ p))) := by
  let X := hpStoppedJetProcess z w τ
  let A := hpJetLinear site true
  let B := hpJetLinear site false
  let T := min t (τ p)
  let Y (r : ℝ) := X r.toNNReal p
  let J (r : ℝ) := p r.toNNReal
  let d (i : HPJetIndex) (r : ℝ) := hpSpectralJetDrift s z w i (J r)
  let c (i j : HPJetIndex) (r : ℝ) := hpSpectralJetRealCovariance z w i j (J r)
  let g (i : HPJetIndex) (r : ℝ) :=
    complexQuotientGradient A B (Y r) i * (d i r : ℂ)
  let h (i j : HPJetIndex) (r : ℝ) :=
    complexQuotientHessian A B (Y r) i j * (c i j r : ℂ)
  have hY (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (T : ℝ)) (order : Bool) :
      hpJetLinear site order (Y r) =
        hpSpectralJet order (J r).val.val (hpJetSite z w site) := by
    have hle : r.toNNReal ≤ τ p :=
      (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _)
    simp only [Y, X, J, hpJetLinear_stoppedJetProcess, min_eq_left hle]
  have hB (r : ℝ) : B (Y r) ≠ 0 := by
    change hpJetLinear site false (hpStoppedJetProcess z w τ r.toNNReal p) ≠ 0
    rw [hpJetLinear_stoppedJetProcess]
    exact hZero _ (min_le_right _ _)
  have hYc : ContinuousOn Y (Icc (0 : ℝ) (T : ℝ)) :=
    ((continuous_hpStoppedJetProcess_path z w τ p).comp continuous_real_toNNReal).continuousOn
  have hg (i : HPJetIndex) : ContinuousOn (g i) (Icc (0 : ℝ) (T : ℝ)) := by
    unfold g complexQuotientGradient
    have hV := B.continuous.comp_continuousOn hYc
    have hU := A.continuous.comp_continuousOn hYc
    have hd : ContinuousOn (d i) (Icc (0 : ℝ) (T : ℝ)) := ((continuous_hpSpectralJetDrift s z w i).comp
      (p.continuous.comp continuous_real_toNNReal)).continuousOn
    exact ((continuousOn_const.div hV (fun r _ => hB r)).sub
      ((hU.mul continuousOn_const).div (hV.pow 2) (fun r _ => pow_ne_zero _ (hB r)))).mul
        (Complex.continuous_ofReal.comp_continuousOn hd)
  have hh (i j : HPJetIndex) : ContinuousOn (h i j) (Icc (0 : ℝ) (T : ℝ)) := by
    unfold h complexQuotientHessian
    dsimp only
    have hV := B.continuous.comp_continuousOn hYc
    have hU := A.continuous.comp_continuousOn hYc
    have hc : ContinuousOn (c i j) (Icc (0 : ℝ) (T : ℝ)) := ((continuous_hpSpectralJetRealCovariance z w i j).comp
      (p.continuous.comp continuous_real_toNNReal)).continuousOn
    exact ((((hU.const_mul 2).mul continuousOn_const).mul continuousOn_const).div
      (hV.pow 3) (fun r _ => pow_ne_zero _ (hB r)) |>.sub
      (continuousOn_const.div (hV.pow 2) (fun r _ => pow_ne_zero _ (hB r)))).mul
      (Complex.continuous_ofReal.comp_continuousOn hc)
  have hG (i : HPJetIndex) : ContinuousOn (fun r => L (g i r)) (Icc (0 : ℝ) (T : ℝ)) :=
    L.continuous.comp_continuousOn (hg i)
  have hH (i j : HPJetIndex) : ContinuousOn (fun r => L (h i j r)) (Icc (0 : ℝ) (T : ℝ)) :=
    L.continuous.comp_continuousOn (hh i j)
  have h₁ (i : HPJetIndex) :
      (∫ r in (0 : ℝ)..(t : ℝ),
        vectorPartial (fun x => L (A x / B x)) i (Y r) * D.drift i r p) =
          ∫ r in (0 : ℝ)..(T : ℝ), L (g i r) := by
    have he (r : ℝ) := vectorPartial_complexQuotientGradient A B L (hB r) i
    simp_rw [hD, he]
    rw [integral_mul_IocIndicator]
    simp_rw [g, projection_mul_real] <;> rfl
  have h₂ (i j : HPJetIndex) :
      (∫ r in (0 : ℝ)..(t : ℝ),
        vectorSecondPartial (fun x => L (A x / B x)) i j (Y r) * D.covariance i j r p) =
          ∫ r in (0 : ℝ)..(T : ℝ), L (h i j r) := by
    have he (r : ℝ) := vectorSecondPartial_complexQuotientHessian A B L (hB r) i j
    simp_rw [hC, he]
    rw [integral_mul_IocIndicator]
    simp_rw [h, projection_mul_real] <;> rfl
  unfold vectorItoDrift
  change (∑ i, ∫ r in (0 : ℝ)..(t : ℝ), vectorPartial (fun x => L (A x / B x)) i (Y r) *
        D.drift i r p) + (1 / 2 : ℝ) * ∑ i, ∑ j, ∫ r in (0 : ℝ)..(t : ℝ),
        vectorSecondPartial (fun x => L (A x / B x)) i j (Y r) * D.covariance i j r p = _
  simp_rw [h₁, h₂]
  have hSumG := continuousOn_finsetSum Finset.univ (fun i _ => hG i)
  have hSumH (i : HPJetIndex) := continuousOn_finsetSum Finset.univ (fun j _ => hH i j)
  have hSumHH := continuousOn_finsetSum Finset.univ (fun i _ => hSumH i)
  have hTc : (0 : ℝ) ≤ (T : ℝ) := T.coe_nonneg
  rw [← intervalIntegral.integral_finsetSum (fun i _ => (hG i).intervalIntegrable_of_Icc hTc)]
  simp_rw [← intervalIntegral.integral_finsetSum (fun j _ => (hH _ j).intervalIntegrable_of_Icc hTc)]
  rw [← intervalIntegral.integral_finsetSum (fun i _ => (hSumH i).intervalIntegrable_of_Icc hTc),
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hSumG.intervalIntegrable_of_Icc hTc)
      ((hSumHH.const_mul (1 / 2 : ℝ)).intervalIntegrable_of_Icc hTc)]
  let G (r : ℝ) := (∑ i, g i r) + (1 / 2 : ℂ) * ∑ i, ∑ j, h i j r
  have hGcont : ContinuousOn G (Icc (0 : ℝ) (T : ℝ)) :=
    (continuousOn_finsetSum Finset.univ (fun i _ => hg i)).add
      ((continuousOn_finsetSum Finset.univ (fun i _ => continuousOn_finsetSum Finset.univ
        (fun j _ => hh i j))).const_mul _)
  have hMap (r : ℝ) :
      (∑ i, L (g i r)) + (1 / 2 : ℝ) * ∑ i, ∑ j, L (h i j r) = L (G r) := by
    unfold G
    rw [map_add, map_sum]
    have he : (1 / 2 : ℂ) * ∑ i, ∑ j, h i j r = (1 / 2 : ℝ) • ∑ i, ∑ j, h i j r := by
      simp [Complex.real_smul]
    rw [he, map_smul]
    simp only [map_sum, smul_eq_mul]
  simp_rw [hMap]
  rw [L.intervalIntegral_comp_comm (hGcont.intervalIntegrable_of_Icc hTc)]
  apply congrArg L
  unfold timeIntegral
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hTc]
  intro r hr
  have hle : r.toNNReal ≤ τ p :=
    (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _)
  exact hpJetDriftContract_eq s z w (J r) site (Y r) (hY r hr) (hZero _ hle)

/-- The real bracket tested by either pair of real and imaginary coordinates
of two logarithmic derivatives. -/
def hpLogDerivativeRealCovariance (z w : ℂ) (q r : Bool) (f : LP (1/2)) : ℝ :=
  let x := hpJetStateVector z w f
  let a := complexQuotientGradient (hpJetLinear false true) (hpJetLinear false false) x
  let b := complexQuotientGradient (hpJetLinear true true) (hpJetLinear true false) x
  ∑ i, ∑ j, (complexProjection q (a i) * complexProjection r (b j)) *
    hpSpectralJetRealCovariance z w i j f

theorem hpJetLinear_stateVector (z w : ℂ) (f : LP (1/2)) (site order : Bool) :
    hpJetLinear site order (hpJetStateVector z w f) =
      hpSpectralJet order f.val.val (hpJetSite z w site) := by
  rw [hpJetLinear_apply]
  simp [hpJetStateVector, complexProjection, Complex.re_add_im]

private theorem continuousOn_complexQuotientGradient {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace S] {E : Set S} {X : S → ι → ℝ} (hX : ContinuousOn X E)
    (A B : (ι → ℝ) →L[ℝ] ℂ) (hB : ∀ x ∈ E, B (X x) ≠ 0) (i : ι) :
    ContinuousOn (fun x => complexQuotientGradient A B (X x) i) E := by
  unfold complexQuotientGradient
  have hU := A.continuous.comp_continuousOn hX
  have hV := B.continuous.comp_continuousOn hX
  exact (continuousOn_const.div hV hB).sub
    ((hU.mul continuousOn_const).div (hV.pow 2) (fun x hx => pow_ne_zero _ (hB x hx)))

private theorem hpLogDerivativeRealCovariance_terms_continuousOn
    (z w : ℂ) (q r : Bool) (p : HPJetPath) (S T : Time)
    (hz : ∀ u ∈ Icc S T, (p u).val.val z ≠ 0) (hw : ∀ u ∈ Icc S T, (p u).val.val w ≠ 0)
    (i j : HPJetIndex) :
    let a := fun u => complexQuotientGradient (hpJetLinear false true) (hpJetLinear false false)
      (hpJetStateVector z w (p u)) i
    let b := fun u => complexQuotientGradient (hpJetLinear true true) (hpJetLinear true false)
      (hpJetStateVector z w (p u)) j
    ContinuousOn (fun x : ℝ =>
      (complexProjection q (a x.toNNReal) * complexProjection r (b x.toNNReal)) *
        hpSpectralJetRealCovariance z w i j (p x.toNNReal)) (Icc (S : ℝ) (T : ℝ)) := by
  dsimp only
  have hX := (continuous_hpJetStateVector z w).comp (p.continuous.comp continuous_real_toNNReal)
  have hmem (x : ℝ) (hx : x ∈ Icc (S : ℝ) (T : ℝ)) : x.toNNReal ∈ Icc S T := by
    refine ⟨NNReal.coe_le_coe.mp ?_, Real.toNNReal_le_iff_le_coe.mpr hx.2⟩
    rw [Real.coe_toNNReal _ (S.coe_nonneg.trans hx.1)]
    exact hx.1
  have ha := continuousOn_complexQuotientGradient hX.continuousOn
    (hpJetLinear false true) (hpJetLinear false false)
    (E := Icc (S : ℝ) (T : ℝ)) (fun x hx => by
      rw [Function.comp_apply, Function.comp_apply, hpJetLinear_stateVector]
      exact hz _ (hmem x hx)) i
  have hb := continuousOn_complexQuotientGradient hX.continuousOn
    (hpJetLinear true true) (hpJetLinear true false)
    (E := Icc (S : ℝ) (T : ℝ)) (fun x hx => by
      rw [Function.comp_apply, Function.comp_apply, hpJetLinear_stateVector]
      exact hw _ (hmem x hx)) j
  exact (((complexProjection q).continuous.comp_continuousOn ha).mul
    ((complexProjection r).continuous.comp_continuousOn hb)).mul
    (((continuous_hpSpectralJetRealCovariance z w i j).comp
      (p.continuous.comp continuous_real_toNNReal)).continuousOn)

/-- The stopped real-vector product compensator is the integral of the
joint spectral quotient rate on the same window. -/
theorem hpVectorItoMixedBracket_eq_timeIntegral
    {μ : PathLaw (LP (1/2))} (z w : ℂ) (τ : HPJetPath → Time) (q r : Bool)
    (D : BoundedContinuousSemimartingale pathFiltration μ.toMeasure (hpStoppedJetProcess z w τ))
    (hC : ∀ i j a p, D.covariance i j a p =
      (Ioc (0 : ℝ) (τ p : ℝ)).indicator
        (fun u => hpSpectralJetRealCovariance z w i j (p u.toNNReal)) a)
    (p : HPJetPath) (t : Time)
    (hz : ∀ u ≤ τ p, (p u).val.val z ≠ 0) (hw : ∀ u ≤ τ p, (p u).val.val w ≠ 0) :
    vectorItoMixedBracket D
      (fun x => complexProjection q (hpJetLinear false true x / hpJetLinear false false x))
      (fun x => complexProjection r (hpJetLinear true true x / hpJetLinear true false x)) t p =
      timeIntegral (fun u => hpLogDerivativeRealCovariance z w q r (p u)) (min t (τ p)) := by
  let T := min t (τ p)
  let g (site p : Bool) (x : HPJetIndex → ℝ) :=
    complexProjection p (hpJetLinear site true x / hpJetLinear site false x)
  let a (x : HPJetIndex → ℝ) (i : HPJetIndex) :=
    complexQuotientGradient (hpJetLinear false true) (hpJetLinear false false) x i
  let b (x : HPJetIndex → ℝ) (j : HPJetIndex) :=
    complexQuotientGradient (hpJetLinear true true) (hpJetLinear true false) x j
  let x (u : ℝ) := hpStoppedJetProcess z w τ u.toNNReal p
  let y (u : ℝ) := hpJetStateVector z w (p u.toNNReal)
  let c (i j : HPJetIndex) (u : ℝ) := hpSpectralJetRealCovariance z w i j (p u.toNNReal)
  let v (i j : HPJetIndex) (u : ℝ) :=
    (complexProjection q (a (y u) i) * complexProjection r (b (y u) j)) * c i j u
  have hA (u : ℝ) (i : HPJetIndex) :
      vectorPartial (g false q) i (x u) = complexProjection q (a (x u) i) :=
    vectorPartial_complexQuotientGradient _ _ _
      (by rw [hpJetLinear_stoppedJetProcess]; exact hz _ (min_le_right _ _)) i
  have hB (u : ℝ) (j : HPJetIndex) :
      vectorPartial (g true r) j (x u) = complexProjection r (b (x u) j) :=
    vectorPartial_complexQuotientGradient _ _ _
      (by rw [hpJetLinear_stoppedJetProcess]; exact hw _ (min_le_right _ _)) j
  have hx (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (T : ℝ)) : x u = y u := by
    have hle := (Real.toNNReal_le_iff_le_coe.mpr hu.2).trans (min_le_right t (τ p))
    change hpJetStateVector z w (p (min u.toNNReal (τ p))) = hpJetStateVector z w (p u.toNNReal)
    rw [min_eq_left hle]
  have hV (i j : HPJetIndex) : ContinuousOn (v i j) (Icc (0 : ℝ) (T : ℝ)) :=
    hpLogDerivativeRealCovariance_terms_continuousOn z w q r p 0 T
      (fun u hu => hz u (hu.2.trans (min_le_right _ _)))
      (fun u hu => hw u (hu.2.trans (min_le_right _ _))) i j
  have hTerm (i j : HPJetIndex) :
      (∫ u in (0 : ℝ)..(t : ℝ),
        (vectorPartial (g false q) i (x u) * vectorPartial (g true r) j (x u)) *
          D.covariance i j u p) = ∫ u in (0 : ℝ)..(T : ℝ), v i j u := by
    simp_rw [hA, hB, hC]
    rw [integral_mul_IocIndicator]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le T.coe_nonneg]
    intro u hu
    simp [v, hx u hu, c]
  change (∑ i, ∑ j, ∫ u in (0 : ℝ)..(t : ℝ),
    (vectorPartial (g false q) i (x u) * vectorPartial (g true r) j (x u)) *
      D.covariance i j u p) = _
  simp_rw [hTerm]
  simp_rw [← intervalIntegral.integral_finsetSum
    (fun j _ => (hV _ j).intervalIntegrable_of_Icc T.coe_nonneg)]
  rw [← intervalIntegral.integral_finsetSum (fun i _ =>
    (continuousOn_finsetSum _ (fun j _ => hV i j)).intervalIntegrable_of_Icc T.coe_nonneg)]
  rfl

theorem hpLogDerivativeRealCovariance_intervalIntegrable_window
    (z w : ℂ) (q r : Bool) (p : HPJetPath) (S T : Time) (hST : S ≤ T)
    (hz : ∀ u ∈ Icc S T, (p u).val.val z ≠ 0) (hw : ∀ u ∈ Icc S T, (p u).val.val w ≠ 0) :
    IntervalIntegrable (fun u : ℝ => hpLogDerivativeRealCovariance z w q r (p u.toNNReal))
      volume (S : ℝ) (T : ℝ) := by
  apply ContinuousOn.intervalIntegrable_of_Icc (NNReal.coe_le_coe.mpr hST)
  exact continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ =>
    hpLogDerivativeRealCovariance_terms_continuousOn z w q r p S T hz hw i j))

theorem hpLogDerivativeRealCovariance_intervalIntegrable
    (z w : ℂ) (q r : Bool) (p : HPJetPath) (T : Time)
    (hz : ∀ u ≤ T, (p u).val.val z ≠ 0) (hw : ∀ u ≤ T, (p u).val.val w ≠ 0) :
    IntervalIntegrable (fun u : ℝ => hpLogDerivativeRealCovariance z w q r (p u.toNNReal))
      volume 0 (T : ℝ) :=
  hpLogDerivativeRealCovariance_intervalIntegrable_window z w q r p 0 T zero_le
    (fun u hu => hz u hu.2) (fun u hu => hw u hu.2)

end GLNSpde
