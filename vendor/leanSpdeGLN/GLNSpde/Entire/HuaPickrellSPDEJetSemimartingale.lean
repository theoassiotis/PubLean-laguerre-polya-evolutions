import GLNSpde.Entire.HuaPickrellSPDEJetCharacteristics
import GLNSpde.Stochastic.ContinuousMartingaleVectorIto
import Mathlib.Analysis.Complex.Liouville

/-! Real stopped value/first-jet characteristics for the finite-vector
Itô theorem, on the actual raw entire-path filtration. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

namespace GLNSpde
open Draft MatrixBougerol.CharacteristicIncrementLaw

def hpStoppedJetNoise (s z w : ℂ) (τ : HPJetPath → Time) (i : HPJetIndex) :
    Time → HPJetPath → ℝ :=
  fun t p => complexProjection i.2.2 (hpStoppedJetResidual s τ i.2.1 t p (hpJetSite z w i.1))

def hpStoppedJetRealCompensator (z w : ℂ) (τ : HPJetPath → Time)
    (i j : HPJetIndex) (t : Time) (p : HPJetPath) : ℝ :=
  hpJetRealBracket i.2.2 j.2.2
    (hpStoppedJetComplexCompensator τ i.2.1 j.2.1 t p (hpJetSite z w i.1) (hpJetSite z w j.1),
      hpStoppedJetComplexCompensator τ i.2.1 j.2.1 t p (hpJetSite z w i.1) (conj (hpJetSite z w j.1)))

private theorem hpJetSite_mem_centers (z w : ℂ) (i : Bool) : hpJetSite z w i ∈ hpJetCenters z w := by
  cases i <;> simp [hpJetSite, hpJetCenters]

private theorem hpJetSite_conj_mem_centers (z w : ℂ) (i : Bool) :
    conj (hpJetSite z w i) ∈ hpJetCenters z w := by
  cases i <;> simp [hpJetSite, hpJetCenters]

/-- Every pair of real jet coordinates uses the same stopped clock and
raw filtration, including cross-covariation between the two sites. -/
theorem hpStoppedJetCharacteristics {s z w : ℂ} {ρ : ℝ}
    {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (h : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M) (hρ : 0 < ρ)
    {τ : HPJetPath → Time} (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (bounds : HPStoppedJetBounds s z w ρ τ) :
    (∀ i, Martingale (hpStoppedJetNoise s z w τ i) pathFiltration μ.toMeasure) ∧
    ∀ i j, Martingale (fun t p => hpStoppedJetNoise s z w τ i t p *
      hpStoppedJetNoise s z w τ j t p - hpStoppedJetRealCompensator z w τ i j t p)
      pathFiltration μ.toMeasure := by
  obtain ⟨hM, hB⟩ := hpStoppedComplexJetCharacteristics h hρ hτ bounds
  refine ⟨fun i => martingale_continuousLinearMap pathFiltration _
    (hM _ _ (hpJetSite_mem_centers z w i.1)) (complexProjection i.2.2), fun i j => ?_⟩
  let u := hpJetSite z w i.1
  let v := hpJetSite z w j.1
  have h₁ := hB i.2.1 j.2.1 u (hpJetSite_mem_centers z w i.1) v (hpJetSite_mem_centers z w j.1)
  have h₂ := hB i.2.1 j.2.1 u (hpJetSite_mem_centers z w i.1) (conj v)
    (hpJetSite_conj_mem_centers z w j.1)
  simp_rw [hpStoppedJetResidual_conj] at h₂
  exact martingale_hpJetRealBracket h₁ h₂ i.2.2 j.2.2

private theorem continuous_hpStoppedJetNoise_path (s z w : ℂ) (τ : HPJetPath → Time)
    (i : HPJetIndex) (p : HPJetPath) : Continuous (fun t => hpStoppedJetNoise s z w τ i t p) := by
  let H (t : Time) := hpResidualPath s p (min t (τ p))
  have hH : Continuous H := (hpResidualPath s p).continuous.comp (continuous_id.min continuous_const)
  apply (complexProjection i.2.2).continuous.comp
  cases he : i.2.1
  · exact continuous_entire_eval.comp (hH.prodMk continuous_const)
  · exact continuous_entire_eval.comp ((continuous_entireDeriv.comp hH).prodMk continuous_const)

private theorem hpStoppedJetNoise_zero (s z w : ℂ) (τ : HPJetPath → Time)
    (i : HPJetIndex) (p : HPJetPath) : hpStoppedJetNoise s z w τ i 0 p = 0 := by
  have h : (hpStoppedSpectralResidual s τ 0 p : ℂ → ℂ) = 0 := by
    funext u
    simp [hpStoppedSpectralResidual, hpResidualPath_eval, timeIntegral]
  cases he : i.2.1 <;>
    simp [hpStoppedJetNoise, hpStoppedJetResidual, hpSpectralJet, he, h]

private theorem norm_hpStoppedJetNoise_le {s z w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {τ : HPJetPath → Time} (bounds : HPStoppedJetBounds s z w ρ τ)
    (i : HPJetIndex) (t : Time) (p : HPJetPath) :
    ‖hpStoppedJetNoise s z w τ i t p‖ ≤ (bounds.cap : ℝ) + (bounds.cap : ℝ) / ρ := by
  let u := hpJetSite z w i.1
  let H := hpStoppedSpectralResidual s τ t p
  have hHD : Differentiable ℂ H := (hpResidualPath s p (min t (τ p))).2
  have hBound {y : ℂ} (hy : y ∈ Metric.closedBall u ρ) : ‖H y‖ ≤ (bounds.cap : ℝ) :=
    bounds.residual p _ (min_le_right _ _) y (hpJetSpectralSet_contains (hpJetSite_mem_centers z w i.1) hy)
  have hD : ‖deriv H u‖ ≤ (bounds.cap : ℝ) / ρ :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hHD.diffContOnCl
      (fun _ hz => hBound (Metric.sphere_subset_closedBall hz))
  have hV := hBound (Metric.mem_closedBall_self hρ.le)
  have hP (q : Bool) (v : ℂ) : ‖complexProjection q v‖ ≤ ‖v‖ := by
    cases q
    · exact Complex.abs_re_le_norm v
    · exact Complex.abs_im_le_norm v
  apply (hP i.2.2 _).trans
  cases he : i.2.1
  · exact hV.trans (le_add_of_nonneg_right (div_nonneg bounds.cap.coe_nonneg hρ.le))
  · exact hD.trans (le_add_of_nonneg_left bounds.cap.coe_nonneg)

/-- Cut the rate off strictly after time zero and through first contact.
This gives zero rate on paths stopped at zero. -/
def hpJetStopRate (τ : HPJetPath → Time) (A : LP (1/2) → ℝ) (r : ℝ)
    (p : HPJetPath) : ℝ :=
  (Ioc (0 : ℝ) (τ p : ℝ)).indicator (fun u => A (p u.toNNReal)) r

private theorem hpJetStopRate_integrable (τ : HPJetPath → Time) {A : LP (1/2) → ℝ}
    (hA : Continuous A) (p : HPJetPath) (t : Time) :
    IntervalIntegrable (fun r => hpJetStopRate τ A r p) volume 0 (t : ℝ) := by
  rw [intervalIntegrable_iff]
  have h : IntegrableOn (fun r : ℝ => A (p r.toNNReal)) (uIoc (0 : ℝ) (t : ℝ)) volume :=
    intervalIntegrable_iff.mp ((hA.comp (p.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)
  exact h.indicator measurableSet_Ioc

theorem hpJetStopRate_integral (τ : HPJetPath → Time) (A : LP (1/2) → ℝ)
    (p : HPJetPath) (t : Time) :
    (∫ r in (0 : ℝ)..(t : ℝ), hpJetStopRate τ A r p) =
      timeIntegral (fun u => A (p u)) (min t (τ p)) := by
  unfold hpJetStopRate timeIntegral
  rw [intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_of_le (min t (τ p)).coe_nonneg,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Ioc, max_self, NNReal.coe_min, min_comm]

private theorem norm_hpJetStopRate_le {τ : HPJetPath → Time} {A : LP (1/2) → ℝ} {C : ℝ≥0}
    (hA : ∀ p t, 0 < t → t ≤ τ p → ‖A (p t)‖ ≤ (C : ℝ)) (p : HPJetPath) (r : ℝ) :
    ‖hpJetStopRate τ A r p‖ ≤ (C : ℝ) := by
  unfold hpJetStopRate
  by_cases hr : r ∈ Ioc (0 : ℝ) (τ p : ℝ)
  · rw [indicator_of_mem hr]
    exact hA p r.toNNReal (Real.toNNReal_pos.mpr hr.1) (Real.toNNReal_le_iff_le_coe.mpr hr.2)
  · rw [indicator_of_notMem hr, norm_zero]
    exact C.coe_nonneg

private theorem hpJetTimeIntegral_compCLM {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F) {A : Time → E} (hA : Continuous A) (t : Time) :
    timeIntegral (fun u => L (A u)) t = L (timeIntegral A t) :=
  L.intervalIntegral_comp_comm ((hA.comp continuous_real_toNNReal).intervalIntegrable _ _)

private theorem hpJetTimeIntegral_pair {A B : Time → ℂ} (hA : Continuous A)
    (hB : Continuous B) (t : Time) :
    timeIntegral (fun u => (A u, B u)) t = (timeIntegral A t, timeIntegral B t) := by
  apply Prod.ext
  · exact (hpJetTimeIntegral_compCLM (ContinuousLinearMap.fst ℝ ℂ ℂ) (hA.prodMk hB) t).symm
  · exact (hpJetTimeIntegral_compCLM (ContinuousLinearMap.snd ℝ ℂ ℂ) (hA.prodMk hB) t).symm

theorem hpStoppedJetRealCompensator_eq_integral (z w : ℂ) (τ : HPJetPath → Time)
    (i j : HPJetIndex) (t : Time) (p : HPJetPath) :
    hpStoppedJetRealCompensator z w τ i j t p =
      ∫ r in (0 : ℝ)..(t : ℝ), hpJetStopRate τ (hpSpectralJetRealCovariance z w i j) r p := by
  rw [hpJetStopRate_integral]
  unfold hpStoppedJetRealCompensator hpStoppedJetComplexCompensator hpStoppedSpectralBracket
  simp only [hpSpectralDoubleJet_hpJetBracketPrimitive]
  let A (u : Time) := hpSpectralDoubleJet i.2.1 j.2.1 (hpJetKernel (p u))
    (hpJetSite z w i.1) (hpJetSite z w j.1)
  let B (u : Time) := hpSpectralDoubleJet i.2.1 j.2.1 (hpJetKernel (p u))
    (hpJetSite z w i.1) (conj (hpJetSite z w j.1))
  have hA : Continuous A :=
    (continuous_hpJetKernelDoubleJet_at i.2.1 j.2.1 (hpJetSite z w i.1)
      (hpJetSite z w j.1)).comp p.continuous
  have hB : Continuous B :=
    (continuous_hpJetKernelDoubleJet_at i.2.1 j.2.1 (hpJetSite z w i.1)
      (conj (hpJetSite z w j.1))).comp p.continuous
  change hpJetRealBracket i.2.2 j.2.2 (timeIntegral A _, timeIntegral B _) =
    timeIntegral (fun u => hpJetRealBracket i.2.2 j.2.2 (A u, B u)) _
  rw [hpJetTimeIntegral_compCLM _ (hA.prodMk hB), hpJetTimeIntegral_pair hA hB]

theorem hpStoppedJetProcess_equation (s z w : ℂ) (τ : HPJetPath → Time)
    (t : Time) (p : HPJetPath) (i : HPJetIndex) :
    hpStoppedJetProcess z w τ t p i = hpStoppedJetProcess z w τ 0 p i +
      (hpStoppedJetNoise s z w τ i t p - hpStoppedJetNoise s z w τ i 0 p) +
      ∫ r in (0 : ℝ)..(t : ℝ), hpJetStopRate τ (hpSpectralJetDrift s z w i) r p := by
  let u := hpJetSite z w i.1
  let L := complexProjection i.2.2
  let A (r : Time) := hpSpectralJet i.2.1 (hpDrift s (p r).1.1) u
  have hA : Continuous A := by
    have hC : Continuous (fun r => hpJetDriftEntire s (p r)) :=
      (continuous_hpJetDriftEntire s).comp p.continuous
    unfold A
    simp_rw [← hpJetDriftEntire_eval s]
    cases he : i.2.1
    · exact continuous_entire_eval.comp (hC.prodMk continuous_const)
    · exact continuous_entire_eval.comp ((continuous_entireDeriv.comp hC).prodMk continuous_const)
  have h0 : min (0 : Time) (τ p) = 0 := min_eq_left (bot_le : (0 : Time) ≤ τ p)
  have hc := congrArg L (hpSpectralJet_hpResidualEquation s p (min t (τ p)) i.2.1 u)
  rw [map_add, map_add, ← hpJetTimeIntegral_compCLM L hA] at hc
  rw [hpJetStopRate_integral, hpStoppedJetNoise_zero, sub_zero]
  simp only [hpStoppedJetProcess, hpJetStateVector, h0, hpStoppedJetNoise, hpStoppedJetResidual,
    hpSpectralJetDrift]
  exact hc

theorem hpStoppedJetRealCompensator_lipschitz {s z w : ℂ} {ρ : ℝ} {τ : HPJetPath → Time}
    (bounds : HPStoppedJetBounds s z w ρ τ) (i j : HPJetIndex) (p : HPJetPath)
    {a b : Time} (hab : a ≤ b) :
    ‖hpStoppedJetRealCompensator z w τ i j b p - hpStoppedJetRealCompensator z w τ i j a p‖ ≤
      (bounds.cap : ℝ) * ((b : ℝ) - (a : ℝ)) := by
  rw [hpStoppedJetRealCompensator_eq_integral, hpStoppedJetRealCompensator_eq_integral]
  exact intervalIntegral_norm_primitive_sub_le
    (hpJetStopRate_integrable τ (continuous_hpSpectralJetRealCovariance z w i j) p) bounds.cap
    (fun r _ => norm_hpJetStopRate_le (fun p t ht hu => bounds.covariance p t ht hu i j) p r) hab

/-- Bounded finite-vector Itô input for the two spectral values and their
first derivatives. -/
def hpBoundedStoppedJetSemimartingale {s : ℂ}
    {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (h : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M)
    (z w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (τ : HPJetPath → Time) (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (bounds : HPStoppedJetBounds s z w ρ τ) :
    BoundedContinuousSemimartingale pathFiltration μ.toMeasure (hpStoppedJetProcess z w τ) := by
  obtain ⟨hM, hB⟩ := hpStoppedJetCharacteristics h hρ hτ bounds
  let C := (bounds.cap : ℝ) + (bounds.cap : ℝ) / ρ
  have hC : 0 ≤ C := add_nonneg bounds.cap.coe_nonneg (div_nonneg bounds.cap.coe_nonneg hρ.le)
  refine {
    noise := hpStoppedJetNoise s z w τ
    drift := fun i => hpJetStopRate τ (hpSpectralJetDrift s z w i)
    covariance := fun i j => hpJetStopRate τ (hpSpectralJetRealCovariance z w i j)
    noiseBound := fun _ => C.toNNReal
    driftBound := fun _ => bounds.cap
    covarianceBound := fun _ _ => bounds.cap
    noise_martingale := hM
    noise_continuous := fun i => ae_of_all _ (continuous_hpStoppedJetNoise_path s z w τ i)
    noise_bounded := fun i t p => by
      rw [Real.coe_toNNReal _ hC]
      exact norm_hpStoppedJetNoise_le hρ bounds i t p
    drift_integrable := fun i => hpJetStopRate_integrable τ (continuous_hpSpectralJetDrift s z w i)
    drift_bounded := fun i p r _ => norm_hpJetStopRate_le (fun p t ht hu => bounds.drift p t ht hu i) p r
    covariance_integrable := fun i j =>
      hpJetStopRate_integrable τ (continuous_hpSpectralJetRealCovariance z w i j)
    covariance_bounded := fun i j p r _ =>
      norm_hpJetStopRate_le (fun p t ht hu => bounds.covariance p t ht hu i j) p r
    product_martingale := ?_
    equation := ae_of_all _ fun p t i => hpStoppedJetProcess_equation s z w τ t p i }
  intro i j
  simpa only [hpStoppedJetRealCompensator_eq_integral] using hB i j

end GLNSpde
