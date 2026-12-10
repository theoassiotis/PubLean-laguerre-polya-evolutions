import GLNSpde.Entire.HuaPickrellLogItoWindow
import GLNSpde.Stochastic.StoppedComplexQuotientSelectedWindow

/-! Assemble the projected quotient tests on a selected stochastic
window. The coefficient identification only uses the window itself. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace GLNSpde
open Draft LaguerreGeneral.Internal

/-- Combine the smooth, centered Itô tests on a stopped interval into
the exact logarithmic tests. The denominator floor and cutoff germ
conditions concern the chosen interval. -/
theorem hpLogWindow_martingaleVersions_of_smoothTests
    {μ : PathLaw (LP (1/2))} (s z w : ℂ)
    (τ a β : HPJetPath → Time) (hOrder : ∀ p, a p ≤ β p) (hBound : ∀ p, β p ≤ τ p)
    (D : BoundedContinuousSemimartingale pathFiltration μ.toMeasure (hpStoppedJetProcess z w τ))
    (hD : ∀ i r p, D.drift i r p = hpJetStopRate τ (hpSpectralJetDrift s z w i) r p)
    (hC : ∀ i j r p, D.covariance i j r p = hpJetStopRate τ (hpSpectralJetRealCovariance z w i j) r p)
    (E : Set HPJetPath)
    (f g : Bool → Bool → (HPJetIndex → ℝ) → ℝ)
    (hf : ∀ q r, ContDiff ℝ 2 (f q r)) (hg : ∀ q r, ContDiff ℝ 2 (g q r))
    (hChart : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ t ∈ Icc (a p) (β p),
      (p t).val.val z ≠ 0 ∧ (p t).val.val w ≠ 0 ∧
      ∀ q r, (f q r =ᶠ[𝓝 (hpStoppedJetProcess z w τ t p)]
        (fun x => complexProjection q (hpJetLinear false true x / hpJetLinear false false x))) ∧
      (g q r =ᶠ[𝓝 (hpStoppedJetProcess z w τ t p)]
        (fun x => complexProjection r (hpJetLinear true true x / hpJetLinear true false x)))) :
    let b (t : Time) (p : HPJetPath) := max (a p) (min t (β p))
    let U (q r : Bool) (t : Time) := E.indicator (fun p =>
      vectorItoResidual D (f q r) (min t (β p)) p - vectorItoResidual D (f q r) (min t (a p)) p)
    let V (q r : Bool) (t : Time) := E.indicator (fun p =>
      vectorItoResidual D (g q r) (min t (β p)) p - vectorItoResidual D (g q r) (min t (a p)) p)
    let C (q r : Bool) (t : Time) := E.indicator (fun p =>
      vectorItoMixedBracket D (f q r) (g q r) (min t (β p)) p -
        vectorItoMixedBracket D (f q r) (g q r) (min t (a p)) p)
    (∀ q r, Martingale (U q r) pathFiltration μ.toMeasure ∧
      Martingale (V q r) pathFiltration μ.toMeasure ∧
      Martingale (fun t p => U q r t p * V q r t p - C q r t p) pathFiltration μ.toMeasure) →
    ∃ U' V' Q : Time → HPJetPath → ℂ,
      Martingale U' pathFiltration μ.toMeasure ∧ Martingale V' pathFiltration μ.toMeasure ∧
      StronglyAdapted pathFiltration Q ∧
      Martingale (fun t p => U' t p * V' t p - Q t p) pathFiltration μ.toMeasure ∧
      (∀ p, Continuous (fun t => U' t p) ∧ Continuous (fun t => V' t p) ∧ Continuous (fun t => Q t p)) ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ t,
        U' t p = hpFixedContourLogResidual s id a b E t p z ∧
        V' t p = hpFixedContourLogResidual s id a b E t p w ∧
        Q t p = hpFixedContourLogCompensator id a b E t p z w := by
  intro b U V C hTests
  let H (t : Time) (p : HPJetPath) := hpFixedContourLogResidual s id a b E t p z
  let G (t : Time) (p : HPJetPath) := hpFixedContourLogResidual s id a b E t p w
  let K (t : Time) (p : HPJetPath) := hpFixedContourLogCompensator id a b E t p z w
  have hX := continuous_hpStoppedJetProcess_path z w τ
  have hCont (q r : Bool) (p : HPJetPath) :
      Continuous (fun t => U q r t p) ∧ Continuous (fun t => V q r t p) ∧
        Continuous (fun t => C q r t p) := by
    by_cases he : p ∈ E
    · simp only [U, V, C, indicator_of_mem he]
      have ha : Continuous (fun t : Time => min t (a p)) := continuous_id.min continuous_const
      have hb : Continuous (fun t : Time => min t (β p)) := continuous_id.min continuous_const
      have hf' := continuous_vectorItoResidual D (f q r) (hf q r) p (hX p)
      have hg' := continuous_vectorItoResidual D (g q r) (hg q r) p (hX p)
      have hc' := continuous_vectorItoMixedBracket D (f q r) (g q r) (hf q r) (hg q r) p (hX p)
      exact ⟨(hf'.comp hb).sub (hf'.comp ha), (hg'.comp hb).sub (hg'.comp ha),
        (hc'.comp hb).sub (hc'.comp ha)⟩
    · simp only [U, V, C, indicator_of_notMem he, continuous_const, and_self]
  have hWindow : ∀ᵐ p ∂μ.toMeasure, ∀ t, p ∈ E →
      a p ≤ b t p ∧ b t p ≤ τ p ∧
      ∀ u ∈ Icc (a p) (b t p), (p u).val.val z ≠ 0 ∧ (p u).val.val w ≠ 0 ∧
        ∀ q r, (f q r =ᶠ[𝓝 (hpStoppedJetProcess z w τ u p)]
          (fun x => complexProjection q (hpJetLinear false true x / hpJetLinear false false x))) ∧
        (g q r =ᶠ[𝓝 (hpStoppedJetProcess z w τ u p)]
          (fun x => complexProjection r (hpJetLinear true true x / hpJetLinear true false x))) := by
    filter_upwards [hChart] with p hp t he
    have hb₀ : b t p ≤ β p := max_le (hOrder p) (min_le_right _ _)
    exact ⟨le_max_left _ _, hb₀.trans (hBound p), fun u hu => hp he u ⟨hu.1, hu.2.trans hb₀⟩⟩
  have hEq : ∀ᵐ p ∂μ.toMeasure, ∀ t q r,
      U q r t p = complexProjection q (H t p) ∧
      V q r t p = complexProjection r (G t p) ∧
      C q r t p = E.indicator (fun p => ∫ u in (a p : ℝ)..(b t p : ℝ),
        hpLogDerivativeRealCovariance z w q r (p u.toNNReal)) p := by
    filter_upwards [hWindow] with p hp t q r
    by_cases he : p ∈ E
    · by_cases ht : a p ≤ t
      · obtain ⟨hab, hb, h⟩ := hp t he
        have ha : min t (a p) = a p := min_eq_right ht
        have hβ : min t (β p) = b t p := (max_eq_right (le_min ht (hOrder p))).symm
        simp only [U, V, C, ha, hβ, indicator_of_mem he, H, G, hpFixedContourLogResidual, id_eq]
        exact ⟨hpVectorItoResidual_window s z w τ D p (a p) (b t p) hab hb hD hC false
          (complexProjection q) (f q r) (hf q r) (fun u hu => (h u hu).1) (fun u hu => ((h u hu).2.2 q r).1),
          hpVectorItoResidual_window s z w τ D p (a p) (b t p) hab hb hD hC true
            (complexProjection r) (g q r) (hg q r) (fun u hu => (h u hu).2.1) (fun u hu => ((h u hu).2.2 q r).2),
          hpVectorItoMixedBracket_window z w τ D p (a p) (b t p) hab hb hC q r
            (f q r) (g q r) (hf q r) (hg q r) (fun u hu => (h u hu).1) (fun u hu => (h u hu).2.1)
            (fun u hu => ((h u hu).2.2 q r).1) (fun u hu => ((h u hu).2.2 q r).2)⟩
      · have hta := le_of_lt (lt_of_not_ge ht)
        have hβ := hta.trans (hOrder p)
        have hSame : b t p = a p := by
          change max (a p) (min t (β p)) = a p
          rw [min_eq_left hβ, max_eq_left hta]
        simp [U, V, C, H, G, hpFixedContourLogResidual, he, hSame, min_eq_left hta,
          min_eq_left hβ]
    · simp [U, V, C, H, G, hpFixedContourLogResidual, he]
  have hK : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      complexBilinearCompensator (fun q r => C q r t p) = K t p := by
    filter_upwards [hEq, hWindow] with p heq hwin t
    by_cases he : p ∈ E
    · obtain ⟨hab, _, hz⟩ := hwin t he
      simp only [fun q r => (heq t q r).2.2, indicator_of_mem he, K, hpFixedContourLogCompensator, id_eq]
      rw [complexBilinearCompensator_intervalIntegral
        (fun q r u => hpLogDerivativeRealCovariance z w q r (p u.toNNReal))
        (fun q r => hpLogDerivativeRealCovariance_intervalIntegrable_window z w q r p (a p)
          (b t p) hab (fun u hu => (hz u hu).1) (fun u hu => (hz u hu).2.1))]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (NNReal.coe_le_coe.mpr hab)]
      intro u hu
      have hU : u.toNNReal ∈ Icc (a p) (b t p) := by
        refine ⟨NNReal.coe_le_coe.mp ?_, Real.toNNReal_le_iff_le_coe.mpr hu.2⟩
        rw [Real.coe_toNNReal _ ((a p).coe_nonneg.trans hu.1)]
        exact hu.1
      exact hpLogDerivativeRealCovariance_bilinear z w _ (hz _ hU).1 (hz _ hU).2.1
    · apply Complex.ext <;>
        simp [fun q r => (heq t q r).2.2, K, hpFixedContourLogCompensator, he, complexBilinearCompensator]
  apply exists_complexMartingale_pair_of_realVersions H G K U V C hTests hCont ?_ hK
  intro q r
  exact hEq.mono fun p hp t => ⟨(hp t q r).1, (hp t q r).2.1⟩

/-- The stopped logarithmic stochastic equation on a chart selected at
a raw stopping time, directly from the supplied entire Cauchy SPDE. -/
theorem hpSPDE_logWindow_martingaleVersions
    {s : ℂ} {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (hSPDE : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M)
    (z w : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (τ : HPJetPath → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (bounds : HPStoppedJetBounds s z w ρ τ)
    (T : Time) (a β : HPJetPath → Time)
    (ha : IsStoppingTime pathFiltration (fun p => (a p : WithTop Time)))
    (hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)))
    (hOrder : ∀ p, a p ≤ β p) (hBound : ∀ p, β p ≤ τ p) (hHorizon : ∀ p, β p ≤ T)
    (R δ : ℝ) (hδ : 0 < δ) (E : Set HPJetPath) (hE : MeasurableSet[ha.measurableSpace] E)
    (hChart : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ t ∈ Icc (a p) (β p),
      ‖hpStoppedJetProcess z w τ t p‖ ≤ R ∧
      δ ≤ ‖(p t).val.val z‖ ∧ δ ≤ ‖(p t).val.val w‖) :
    let b (t : Time) (p : HPJetPath) := max (a p) (min t (β p))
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
      (fun t p => ∫ u in (0 : ℝ)..(t : ℝ), D.drift i u p) :=
    stronglyAdapted_vectorItoDriftPrimitive_of_equation D hXa
      (fun p t => hpStoppedJetProcess_equation s z w τ t p)
  have hSelect (q r : Bool) := exists_stoppedComplexQuotientIto_selectedWindow_pair D hXa
    (continuous_hpStoppedJetProcess_path z w τ) hDa
    (hpJetLinear false true) (hpJetLinear false false) (hpJetLinear true true) (hpJetLinear true false)
    (complexProjection q) (complexProjection r) R δ hδ T a β ha hβ hOrder hHorizon E hE
  choose f g F₀ F₁ F₂ G₀ G₁ G₂ hF hG hTests using hSelect
  refine hpLogWindow_martingaleVersions_of_smoothTests s z w τ a β hOrder hBound D
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) E f g (fun q r => (hF q r).1)
    (fun q r => (hG q r).1) ?_ ?_
  · filter_upwards [hChart] with p hp he u hu
    obtain ⟨hX, hz, hw⟩ := hp he u hu
    have ht : u ≤ τ p := hu.2.trans (hBound p)
    have hz' : δ ≤ ‖hpJetLinear false false (hpStoppedJetProcess z w τ u p)‖ := by
      rw [hpJetLinear_stoppedJetProcess, min_eq_left ht]
      exact hz
    have hw' : δ ≤ ‖hpJetLinear true false (hpStoppedJetProcess z w τ u p)‖ := by
      rw [hpJetLinear_stoppedJetProcess, min_eq_left ht]
      exact hw
    exact ⟨norm_pos_iff.mp (hδ.trans_le hz), norm_pos_iff.mp (hδ.trans_le hw), fun q r =>
      ⟨(hF q r).2.2.2.2 _ hX hz', (hG q r).2.2.2.2 _ hX hw'⟩⟩
  · intro q r
    exact ⟨(hTests q r).1, (hTests q r).2.1, (hTests q r).2.2.2.1⟩

end GLNSpde
