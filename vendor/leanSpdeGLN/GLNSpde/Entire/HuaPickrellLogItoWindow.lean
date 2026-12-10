import GLNSpde.Entire.HuaPickrellStoppedLogIto
import GLNSpde.Stochastic.SmoothVectorWindow

/-! Identification of smooth cutoff Itô increments between the endpoints
of a window that can start away from time zero. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology BigOperators

namespace GLNSpde
open Draft LaguerreGeneral.Internal

private theorem projection_mul_real (L : ℂ →L[ℝ] ℝ) (a : ℂ) (b : ℝ) :
    L (a * (b : ℂ)) = L a * b := by
  rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

private theorem complexProjection_half (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L ((1 / 2 : ℂ) * v) = (1 / 2 : ℝ) * L v := by
  rw [mul_comm (1 / 2 : ℝ), ← projection_mul_real L v (1 / 2)]
  congr 1
  push_cast
  ring

section Window

variable {μ : PathLaw (LP (1/2))} (s z w : ℂ) (τ : HPJetPath → Time)
  (D : BoundedContinuousSemimartingale pathFiltration μ.toMeasure (hpStoppedJetProcess z w τ))
  (p : HPJetPath) (a b : Time) (hab : a ≤ b) (hb : b ≤ τ p)

include hb in
private theorem hpStoppedJetProcess_window (u : Time) (hu : u ≤ b) :
    hpStoppedJetProcess z w τ u p = hpJetStateVector z w (p u) := by
  change hpJetStateVector z w (p (min u (τ p))) = hpJetStateVector z w (p u)
  rw [min_eq_left (hu.trans hb)]

include hb in
private theorem hpJetWindow_nonzero (site : Bool)
    (hz : ∀ u ∈ Icc a b, (p u).val.val (hpJetSite z w site) ≠ 0)
    {u : Time} (hu : u ∈ Icc a b) :
    hpJetLinear site false (hpStoppedJetProcess z w τ u p) ≠ 0 := by
  rw [hpStoppedJetProcess_window z w τ p b hb u hu.2, hpJetLinear_stateVector]
  exact hz u hu

private theorem toNNReal_mem_window {r : ℝ} (hr : r ∈ Icc (a : ℝ) (b : ℝ)) :
    r.toNNReal ∈ Icc a b := by
  refine ⟨NNReal.coe_le_coe.mp ?_, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  rw [Real.coe_toNNReal _ (a.coe_nonneg.trans hr.1)]
  exact hr.1

include hb in
private theorem hpJetWindow_rate_eq {A : LP (1/2) → ℝ} {r : ℝ} (hr : r ∈ Ioc (a : ℝ) (b : ℝ)) :
    (Ioc (0 : ℝ) (τ p : ℝ)).indicator (fun u => A (p u.toNNReal)) r = A (p r.toNNReal) := by
  apply indicator_of_mem
  exact ⟨a.coe_nonneg.trans_lt hr.1, hr.2.trans (NNReal.coe_le_coe.mpr hb)⟩

private theorem intervalIntegral_congr_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (h : EqOn f g (Ioc a b)) :
    (∫ r in a..b, f r) = ∫ r in a..b, g r := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_fun measurableSet_Ioc h

include hab hb

set_option maxHeartbeats 1000000 in
/-- On a closed safe interval the increment of the smooth cutoff Itô
residual is the exact increment of (68). -/
theorem hpVectorItoResidual_window
    (hD : ∀ i r p, D.drift i r p = hpJetStopRate τ (hpSpectralJetDrift s z w i) r p)
    (hC : ∀ i j r p, D.covariance i j r p = hpJetStopRate τ (hpSpectralJetRealCovariance z w i j) r p)
    (site : Bool) (L : ℂ →L[ℝ] ℝ) (f : (HPJetIndex → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hz : ∀ u ∈ Icc a b, (p u).val.val (hpJetSite z w site) ≠ 0)
    (hChart : ∀ u ∈ Icc a b, f =ᶠ[𝓝 (hpStoppedJetProcess z w τ u p)]
      (fun y => L (hpJetLinear site true y / hpJetLinear site false y))) :
    vectorItoResidual D f b p - vectorItoResidual D f a p =
      L (logDeriv (p b).val.val (hpJetSite z w site) -
        logDeriv (p a).val.val (hpJetSite z w site) -
        ∫ r in (a : ℝ)..(b : ℝ), deriv (hpLogarithmicDrift s (p r.toNNReal).val) (hpJetSite z w site)) := by
  let X (u : Time) := hpStoppedJetProcess z w τ u p
  let A := hpJetLinear site true
  let B := hpJetLinear site false
  let v := hpJetSite z w site
  let ℓ (r : ℝ) := deriv (hpLogarithmicDrift s (p r.toNNReal).val) v
  have hVal (u : Time) (hu : u ∈ Icc a b) : f (X u) = L (logDeriv (p u).val.val v) := by
    rw [(hChart u hu).eq_of_nhds]
    change L (A (X u) / B (X u)) = _
    simp only [A, B, X, logDeriv_apply, hpStoppedJetProcess_window z w τ p b hb u hu.2,
      hpJetLinear_stateVector, hpSpectralJet, Bool.false_eq_true, ite_false, ite_true, v]
  have hRate (r : ℝ) (hr : r ∈ Ioc (a : ℝ) (b : ℝ)) :
      (∑ i, vectorPartial f i (X r.toNNReal) * D.drift i r p) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, vectorSecondPartial f i j (X r.toNNReal) * D.covariance i j r p =
      L (ℓ r) := by
    have hu := toNNReal_mem_window a b ⟨hr.1.le, hr.2⟩
    have hNZ : B (X r.toNNReal) ≠ 0 :=
      hpJetWindow_nonzero z w τ p a b hb site hz hu
    have hGrad (i : HPJetIndex) : vectorPartial f i (X r.toNNReal) =
        L (complexQuotientGradient A B (X r.toNNReal) i) :=
      ((vectorPartials_eq_of_eventuallyEq (hChart _ hu)).1 i).trans
        (vectorPartial_complexQuotientGradient A B L hNZ i)
    have hHess (i j : HPJetIndex) : vectorSecondPartial f i j (X r.toNNReal) =
        L (complexQuotientHessian A B (X r.toNNReal) i j) :=
      ((vectorPartials_eq_of_eventuallyEq (hChart _ hu)).2 i j).trans
        (vectorSecondPartial_complexQuotientHessian A B L hNZ i j)
    have he := hpJetDriftContract_eq s z w (p r.toNNReal) site (X r.toNNReal)
      (fun d => by rw [show X r.toNNReal = hpJetStateVector z w (p r.toNNReal) from
        hpStoppedJetProcess_window z w τ p b hb _ hu.2, hpJetLinear_stateVector])
      (hz _ hu)
    dsimp only at he
    have hD' (i : HPJetIndex) :=
      (hD i r p).trans (hpJetWindow_rate_eq τ p a b hb (A := hpSpectralJetDrift s z w i) hr)
    have hC' (i j : HPJetIndex) :=
      (hC i j r p).trans (hpJetWindow_rate_eq τ p a b hb (A := hpSpectralJetRealCovariance z w i j) hr)
    simp_rw [hGrad, hHess, hD', hC']
    dsimp only [ℓ]
    rw [← he, map_add, complexProjection_half]
    simp only [map_sum, projection_mul_real, A, B]
  have hℓ : IntervalIntegrable ℓ volume (a : ℝ) (b : ℝ) := by
    let J (r : ℝ) : Entire × ℂ := ((p r.toNNReal).val, v)
    have hJ : Continuous J := (continuous_subtype_val.comp
      (p.continuous.comp continuous_real_toNNReal)).prodMk continuous_const
    have hM : MapsTo J (Icc (a : ℝ) (b : ℝ)) {q | q.1.val q.2 ≠ 0} :=
      fun r hr => hz _ (toNNReal_mem_window a b hr)
    have hJ' : ContinuousOn J (Icc (a : ℝ) (b : ℝ)) := hJ.continuousOn
    have hcont := (continuousOn_hpLogarithmicDriftDerivative s).comp hJ' hM
    have hℓ' : ℓ = (fun q : Entire × ℂ => deriv (hpLogarithmicDrift s q.1) q.2) ∘ J := rfl
    rw [hℓ']
    exact hcont.intervalIntegrable_of_Icc (NNReal.coe_le_coe.mpr hab)
  have hInt := intervalIntegral_congr_Ioc (NNReal.coe_le_coe.mpr hab) hRate
  rw [L.intervalIntegral_comp_comm hℓ] at hInt
  rw [map_sub, map_sub]
  unfold vectorItoResidual
  rw [hVal b ⟨hab, le_rfl⟩, hVal a ⟨le_rfl, hab⟩]
  have hd := vectorItoDrift_sub_eq_integral D f hf p (continuous_hpStoppedJetProcess_path z w τ p) a b
  change vectorItoDrift D f b p - vectorItoDrift D f a p = _ at hd
  rw [hInt] at hd
  change _ = _ - L (∫ r in (a : ℝ)..(b : ℝ), ℓ r)
  linarith only [hd]

set_option maxHeartbeats 1000000 in
/-- On the same window the smooth mixed bracket has the exact real
projection density of the two spectral quotient observations. -/
theorem hpVectorItoMixedBracket_window
    (hC : ∀ i j r p, D.covariance i j r p = hpJetStopRate τ (hpSpectralJetRealCovariance z w i j) r p)
    (q r : Bool) (f g : (HPJetIndex → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hz : ∀ u ∈ Icc a b, (p u).val.val z ≠ 0) (hw : ∀ u ∈ Icc a b, (p u).val.val w ≠ 0)
    (hChart₁ : ∀ u ∈ Icc a b, f =ᶠ[𝓝 (hpStoppedJetProcess z w τ u p)]
      (fun y => complexProjection q (hpJetLinear false true y / hpJetLinear false false y)))
    (hChart₂ : ∀ u ∈ Icc a b, g =ᶠ[𝓝 (hpStoppedJetProcess z w τ u p)]
      (fun y => complexProjection r (hpJetLinear true true y / hpJetLinear true false y))) :
    vectorItoMixedBracket D f g b p - vectorItoMixedBracket D f g a p =
      ∫ u in (a : ℝ)..(b : ℝ), hpLogDerivativeRealCovariance z w q r (p u.toNNReal) := by
  rw [vectorItoMixedBracket_sub_eq_integral D f g hf hg p (continuous_hpStoppedJetProcess_path z w τ p)]
  apply intervalIntegral_congr_Ioc (NNReal.coe_le_coe.mpr hab)
  intro u hu
  have ht := toNNReal_mem_window a b ⟨hu.1.le, hu.2⟩
  let x := hpStoppedJetProcess z w τ u.toNNReal p
  have hf' (i : HPJetIndex) : vectorPartial f i x = complexProjection q
      (complexQuotientGradient (hpJetLinear false true) (hpJetLinear false false) x i) :=
    ((vectorPartials_eq_of_eventuallyEq (hChart₁ _ ht)).1 i).trans
      (vectorPartial_complexQuotientGradient _ _ _ (hpJetWindow_nonzero z w τ p a b hb false hz ht) i)
  have hg' (j : HPJetIndex) : vectorPartial g j x = complexProjection r
      (complexQuotientGradient (hpJetLinear true true) (hpJetLinear true false) x j) :=
    ((vectorPartials_eq_of_eventuallyEq (hChart₂ _ ht)).1 j).trans
      (vectorPartial_complexQuotientGradient _ _ _ (hpJetWindow_nonzero z w τ p a b hb true hw ht) j)
  have hC' (i j : HPJetIndex) :=
    (hC i j u p).trans (hpJetWindow_rate_eq τ p a b hb (A := hpSpectralJetRealCovariance z w i j) hu)
  change (∑ i, ∑ j, (vectorPartial f i x * vectorPartial g j x) * D.covariance i j u p) = _
  simp_rw [hf', hg', hC']
  simp only [x, hpStoppedJetProcess_window z w τ p b hb _ ht.2, hpLogDerivativeRealCovariance]

end Window

end GLNSpde
