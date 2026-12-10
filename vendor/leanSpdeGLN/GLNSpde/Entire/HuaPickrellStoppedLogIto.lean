import GLNSpde.Entire.HuaPickrellLogItoStopped
import GLNSpde.Entire.HuaPickrellFixedContourMartingale
import GLNSpde.Entire.HuaPickrellSPDEJetSemimartingale
import GLNSpde.Stochastic.StoppedComplexQuotientIto
import GLNSpde.Stochastic.ComplexProjectionIntegrals

/-! Finite-vector Itô gives the actual complex logarithmic residual and
bilinear product on a bounded stopped Cauchy chart. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace GLNSpde
open Draft LaguerreGeneral.Internal

theorem hpLogDerivativeRealCovariance_bilinear (z w : ℂ) (f : LP (1/2))
    (hz : f.val.val z ≠ 0) (hw : f.val.val w ≠ 0) :
    complexBilinearCompensator (fun q r => hpLogDerivativeRealCovariance z w q r f) =
      hpLogarithmicNoiseBracketDensity f z w := by
  unfold hpLogDerivativeRealCovariance
  rw [complexBilinearCompensator_realContraction]
  exact hpJetCovariationContract_eq z w f false true (hpJetStateVector z w f)
    (hpJetLinear_stateVector z w f) hz hw

/-- At two fixed spectral points on the stopped chart, the complex residuals
and the compensated bilinear product in (68) have continuous martingale
versions in the raw path filtration. -/
theorem hpStoppedLogDerivative_martingaleVersions
    {μ : PathLaw (LP (1/2))} (s z w : ℂ) (τ : HPJetPath → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (D : BoundedContinuousSemimartingale pathFiltration μ.toMeasure (hpStoppedJetProcess z w τ))
    (hD : ∀ i r p, D.drift i r p = (Ioc (0 : ℝ) (τ p : ℝ)).indicator
      (fun u => hpSpectralJetDrift s z w i (p u.toNNReal)) r)
    (hC : ∀ i j r p, D.covariance i j r p = (Ioc (0 : ℝ) (τ p : ℝ)).indicator
      (fun u => hpSpectralJetRealCovariance z w i j (p u.toNNReal)) r)
    (hDa : ∀ i, StronglyAdapted pathFiltration
      (fun t p => ∫ q in (0 : ℝ)..(t : ℝ), D.drift i q p))
    (R δ : ℝ) (hδ : 0 < δ) (E : Set HPJetPath) (hE : MeasurableSet[pathFiltration 0] E)
    (hChart : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ t : Time,
      ‖hpStoppedJetProcess z w τ t p‖ ≤ R ∧
      δ ≤ ‖(p (min t (τ p))).val.val z‖ ∧ δ ≤ ‖(p (min t (τ p))).val.val w‖) :
    let a : HPJetPath → Time := fun _ => 0
    let b (t : Time) (p : HPJetPath) := min t (τ p)
    ∃ M N Q : Time → HPJetPath → ℂ,
      Martingale M pathFiltration μ.toMeasure ∧ Martingale N pathFiltration μ.toMeasure ∧
      StronglyAdapted pathFiltration Q ∧
      Martingale (fun t p => M t p * N t p - Q t p) pathFiltration μ.toMeasure ∧
      (∀ p, Continuous (fun t => M t p) ∧ Continuous (fun t => N t p) ∧ Continuous (fun t => Q t p)) ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ t,
        M t p = hpFixedContourLogResidual s id a b E t p z ∧
        N t p = hpFixedContourLogResidual s id a b E t p w ∧
        Q t p = hpFixedContourLogCompensator id a b E t p z w := by
  intro a b
  let X := hpStoppedJetProcess z w τ
  let A := hpJetLinear false true
  let B := hpJetLinear false false
  let A' := hpJetLinear true true
  let B' := hpJetLinear true false
  let g (site q : Bool) (x : HPJetIndex → ℝ) :=
    complexProjection q (hpJetLinear site true x / hpJetLinear site false x)
  have hCh : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ t,
      ‖X t p‖ ≤ R ∧ δ ≤ ‖B (X t p)‖ ∧ δ ≤ ‖B' (X t p)‖ := by
    filter_upwards [hChart] with p hp h t
    simpa [X, B, B', hpJetLinear_stoppedJetProcess, hpSpectralJet, hpJetSite] using hp h t
  have hPair (q r : Bool) := stoppedComplexQuotientIto_pair_on_initialEvent D
    (stronglyAdapted_hpStoppedJetProcess z w τ hτ) (continuous_hpStoppedJetProcess_path z w τ) hDa
    A B A' B' (complexProjection q) (complexProjection r) R δ hδ E hE hCh
  choose U V C hU hV hCa hUV hCont hZero hAgree using hPair
  have hNonzero : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ t ≤ τ p,
      (p t).val.val z ≠ 0 ∧ (p t).val.val w ≠ 0 := by
    filter_upwards [hChart] with p hp h t ht
    have hb := (hp h t).2
    rw [min_eq_left ht] at hb
    exact ⟨norm_pos_iff.mp (hδ.trans_le hb.1), norm_pos_iff.mp (hδ.trans_le hb.2)⟩
  let H (site : Bool) (t : Time) (p : HPJetPath) :=
    hpFixedContourLogResidual s id a b E t p (hpJetSite z w site)
  let K (t : Time) (p : HPJetPath) := hpFixedContourLogCompensator id a b E t p z w
  have hIdentity (site q : Bool) (p : HPJetPath) (t : Time)
      (hn : p ∈ E → ∀ u ≤ τ p, (p u).val.val (hpJetSite z w site) ≠ 0) :
      E.indicator (vectorItoResidual D (g site q) t) p = complexProjection q (H site t p) := by
    by_cases hp : p ∈ E
    · simp only [H, hpFixedContourLogResidual, id_eq, indicator_of_mem hp, a, b, map_sub]
      unfold vectorItoResidual
      rw [hpVectorItoDrift_eq_timeIntegral s z w τ site (complexProjection q) D hD hC p t (hn hp)]
      simp [g, logDeriv_apply, hpJetLinear_stoppedJetProcess, hpSpectralJet, timeIntegral,
        min_eq_left (zero_le : (0 : Time) ≤ τ p)]
    · simp [H, hpFixedContourLogResidual, indicator_of_notMem hp]
  have hReal : ∀ q r, ∀ᵐ p ∂μ.toMeasure, ∀ t,
      U q r t p = complexProjection q (H false t p) ∧
        V q r t p = complexProjection r (H true t p) := by
    intro q r
    filter_upwards [hNonzero, hAgree q r] with p hn hp t
    exact ⟨(hp t).1.trans (hIdentity false q p t (fun he u hu => (hn he u hu).1)),
      (hp t).2.1.trans (hIdentity true r p t (fun he u hu => (hn he u hu).2))⟩
  have hK : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      complexBilinearCompensator (fun q r => C q r t p) = K t p := by
    filter_upwards [hNonzero, ae_all_iff.mpr (fun q => ae_all_iff.mpr (hAgree q))] with p hn hp t
    by_cases he : p ∈ E
    · have hz := fun u hu => (hn he u hu).1
      have hw := fun u hu => (hn he u hu).2
      have hQ (q r : Bool) : C q r t p =
          timeIntegral (fun u => hpLogDerivativeRealCovariance z w q r (p u)) (min t (τ p)) := by
        rw [(hp q r t).2.2, indicator_of_mem he]
        exact hpVectorItoMixedBracket_eq_timeIntegral z w τ q r D hC p t hz hw
      simp only [hQ, K, hpFixedContourLogCompensator, id_eq, a, b, indicator_of_mem he, timeIntegral]
      rw [complexBilinearCompensator_intervalIntegral
        (fun q r u => hpLogDerivativeRealCovariance z w q r (p u.toNNReal))
        (fun q r => hpLogDerivativeRealCovariance_intervalIntegrable z w q r p _
          (fun u hu => hz u (hu.trans (min_le_right _ _)))
          (fun u hu => hw u (hu.trans (min_le_right _ _))))]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (min t (τ p)).coe_nonneg]
      intro u hu
      have hle := (Real.toNNReal_le_iff_le_coe.mpr hu.2).trans (min_le_right t (τ p))
      exact hpLogDerivativeRealCovariance_bilinear z w _ (hz _ hle) (hw _ hle)
    · have hz (q r : Bool) : C q r t p = 0 := by
        rw [(hp q r t).2.2, indicator_of_notMem he]
      apply Complex.ext <;>
        simp [K, hpFixedContourLogCompensator, indicator_of_notMem he, hz, complexBilinearCompensator]
  exact exists_complexMartingale_pair_of_realVersions (H false) (H true) K U V C
    (fun q r => ⟨hU q r, hV q r, hUV q r⟩) hCont hReal hK

/-- Equation (68) on a bounded zero-free chart, directly from the
entire-valued Cauchy SPDE and its bilinear martingale tests. -/
theorem hpSPDE_stoppedLogDerivative_martingaleVersions
    {s : ℂ} {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (hSPDE : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M)
    (z w : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (τ : HPJetPath → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (bounds : HPStoppedJetBounds s z w ρ τ)
    (R δ : ℝ) (hδ : 0 < δ) (E : Set HPJetPath) (hE : MeasurableSet[pathFiltration 0] E)
    (hChart : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ t : Time,
      ‖hpStoppedJetProcess z w τ t p‖ ≤ R ∧
      δ ≤ ‖(p (min t (τ p))).val.val z‖ ∧ δ ≤ ‖(p (min t (τ p))).val.val w‖) :
    let a : HPJetPath → Time := fun _ => 0
    let b (t : Time) (p : HPJetPath) := min t (τ p)
    ∃ U V Q : Time → HPJetPath → ℂ,
      Martingale U pathFiltration μ.toMeasure ∧ Martingale V pathFiltration μ.toMeasure ∧
      StronglyAdapted pathFiltration Q ∧
      Martingale (fun t p => U t p * V t p - Q t p) pathFiltration μ.toMeasure ∧
      (∀ p, Continuous (fun t => U t p) ∧ Continuous (fun t => V t p) ∧ Continuous (fun t => Q t p)) ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ t,
        U t p = hpFixedContourLogResidual s id a b E t p z ∧
        V t p = hpFixedContourLogResidual s id a b E t p w ∧
        Q t p = hpFixedContourLogCompensator id a b E t p z w := by
  let D := hpBoundedStoppedJetSemimartingale hSPDE z w ρ hρ τ hτ bounds
  have hXa := stronglyAdapted_hpStoppedJetProcess z w τ hτ
  have hDa : ∀ i, StronglyAdapted pathFiltration
      (fun t p => ∫ q in (0 : ℝ)..(t : ℝ), D.drift i q p) :=
    stronglyAdapted_vectorItoDriftPrimitive_of_equation D hXa
      (fun p t => hpStoppedJetProcess_equation s z w τ t p)
  exact hpStoppedLogDerivative_martingaleVersions s z w τ hτ D (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) hDa R δ hδ E hE hChart

end GLNSpde
