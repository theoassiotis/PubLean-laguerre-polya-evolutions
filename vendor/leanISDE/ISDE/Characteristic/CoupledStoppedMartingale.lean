import ISDE.Characteristic.StoppingPastTests
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passage of stopped martingale identities under the coupling in
§4.2 of arXiv:2408.00717v2. The two observables may be a stopped residual
or a stopped product minus its covariation. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction Topology

namespace ISDE

private theorem ae_norm_limit_le_of_eventually_ae_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {y D : Ω → ℝ}
    (hy : ∀ᵐ w ∂P, Tendsto (fun n => Y n w) atTop (𝓝 (y w)))
    (hB : ∀ᶠ n in atTop, ∀ᵐ w ∂P, ‖Y n w‖ ≤ D w) : ∀ᵐ w ∂P, ‖y w‖ ≤ D w := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hB
  have hA : ∀ᵐ w ∂P, ∀ n : Ici N, ‖Y n.val w‖ ≤ D w :=
    ae_all_iff.mpr fun n => hN n.val n.property
  filter_upwards [hy,hA] with w hw hAw
  apply le_of_tendsto ((continuous_norm.tendsto (y w)).comp hw)
  exact eventually_atTop.mpr ⟨N, fun n hn => hAw ⟨n,hn⟩⟩

private theorem integrable_of_coupled_bound {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {X : Ω → Y} {F : Y → ℝ} {D : Ω → ℝ} (hmX : AEMeasurable X P)
    (hmF : AEMeasurable F (P.map X)) (hD : Integrable D P) (hB : ∀ᵐ w ∂P, ‖F (X w)‖ ≤ D w) :
    Integrable F (P.map X) :=
  (integrable_map_measure hmF.aestronglyMeasurable hmX).mpr
    (hD.mono' (hmF.comp_aemeasurable hmX).aestronglyMeasurable hB)

section Coupling

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [PolishSpace E]
  [MeasurableSpace E] [BorelSpace E]

omit [PolishSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem tendsto_coupled_stopped_test_integral {P : Measure Ω} (s : Time)
    {pN : ℕ → Ω → Path E} {p : Ω → Path E} (hpN : ∀ n, AEMeasurable (pN n) P)
    (hPath : ∀ᵐ w ∂P, Tendsto (fun n => pN n w) atTop (𝓝 (p w)))
    {FN : ℕ → Path E → ℝ} {F : Path E → ℝ}
    (hmFN : ∀ᶠ n in atTop, AEMeasurable (FN n) (P.map (pN n)))
    (hConv : ∀ᵐ w ∂P, Tendsto (fun n => FN n (pN n w)) atTop (𝓝 (F (p w))))
    {D : Ω → ℝ} (hD : Integrable D P)
    (hBound : ∀ᶠ n in atTop, ∀ᵐ w ∂P, ‖FN n (pN n w)‖ ≤ D w) (H : Path E →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, H (stopPathAtTime (pN n w) s) * FN n (pN n w) ∂P) atTop
      (𝓝 (∫ w, H (stopPathAtTime (p w) s) * F (p w) ∂P)) := by
  let B (q : Path E) := H (stopPathAtTime q s)
  have hB : Continuous B := H.continuous.comp
    (continuous_stopPathAtTime.comp (continuous_id.prodMk continuous_const))
  apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖H‖ * D w)
  · exact hmFN.mono fun n hm => ((hB.measurable.comp_aemeasurable (hpN n)).mul
      (hm.comp_aemeasurable (hpN n))).aestronglyMeasurable
  · exact hBound.mono fun n hn => hn.mono fun w hw => by
      rw [norm_mul]
      exact mul_le_mul (H.norm_coe_le_norm _) hw (norm_nonneg _) (norm_nonneg _)
  · exact hD.const_mul ‖H‖
  · filter_upwards [hPath,hConv] with w hw hc
    exact ((hB.tendsto (p w)).comp hw).mul hc

/-- Transfer one eventwise stopped martingale identity to the limiting
canonical law. A common integrable bound on the coupling suffices, and the
finite measurability, bounds and identities may all hold eventually. -/
theorem coupled_stoppedObservables_setIntegral_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Time) (pN : ℕ → Ω → Path E) (p : Ω → Path E)
    (hpN : ∀ n, AEMeasurable (pN n) P) (hp : AEMeasurable p P)
    (hPath : ∀ᵐ w ∂P, Tendsto (fun n => pN n w) atTop (𝓝 (p w)))
    (μN : ℕ → Measure (Path E)) (μ : Measure (Path E))
    (hLawN : ∀ n, P.map (pN n) = μN n) (hLaw : P.map p = μ)
    (FN GN : ℕ → Path E → ℝ) (F G : Path E → ℝ)
    (hmFN : ∀ᶠ n in atTop, AEMeasurable (FN n) (μN n))
    (hmGN : ∀ᶠ n in atTop, AEMeasurable (GN n) (μN n))
    (hmF : AEMeasurable F μ) (hmG : AEMeasurable G μ)
    (hConvF : ∀ᵐ w ∂P, Tendsto (fun n => FN n (pN n w)) atTop (𝓝 (F (p w))))
    (hConvG : ∀ᵐ w ∂P, Tendsto (fun n => GN n (pN n w)) atTop (𝓝 (G (p w))))
    (D : Ω → ℝ) (hD : Integrable D P)
    (hBound : ∀ᶠ n in atTop, ∀ᵐ w ∂P, ‖FN n (pN n w)‖ ≤ D w ∧ ‖GN n (pN n w)‖ ≤ D w)
    (hFinite : ∀ᶠ n in atTop, ∀ A : Set (Path E), MeasurableSet[pathFiltration s] A →
      (∫ q in A, FN n q ∂(μN n)) = ∫ q in A, GN n q ∂(μN n)) :
    (Integrable F μ ∧ Integrable G μ) ∧
      ∀ A : Set (Path E), MeasurableSet[pathFiltration s] A →
        (∫ q in A, F q ∂μ) = ∫ q in A, G q ∂μ := by
  have hLN : (fun n => P.map (pN n)) = μN := funext hLawN
  subst μN μ
  have hBF : ∀ᶠ n in atTop, ∀ᵐ w ∂P, ‖FN n (pN n w)‖ ≤ D w :=
    hBound.mono fun _ h => h.mono fun _ hw => hw.1
  have hBG : ∀ᶠ n in atTop, ∀ᵐ w ∂P, ‖GN n (pN n w)‖ ≤ D w :=
    hBound.mono fun _ h => h.mono fun _ hw => hw.2
  have hFi : Integrable F (P.map p) := integrable_of_coupled_bound hp hmF hD
    (ae_norm_limit_le_of_eventually_ae_bound hConvF hBF)
  have hGi : Integrable G (P.map p) := integrable_of_coupled_bound hp hmG hD
    (ae_norm_limit_le_of_eventually_ae_bound hConvG hBG)
  refine ⟨⟨hFi,hGi⟩, setIntegral_eq_on_pathFiltration_of_boundedContinuous_tests s hFi hGi ?_⟩
  intro H
  let B (q : Path E) := H (stopPathAtTime q s)
  have hPast : Measurable[pathFiltration s, inferInstance] B :=
    H.continuous.measurable.comp (measurable_stopPathAtTime_pathFiltration s)
  have hmB : Measurable B := hPast.mono (pathFiltration.le s) le_rfl
  have hEq : ∀ᶠ n in atTop,
      (∫ w, B (pN n w) * FN n (pN n w) ∂P) = ∫ w, B (pN n w) * GN n (pN n w) ∂P := by
    filter_upwards [hmFN, hmGN, hBound, hFinite] with n hmfn hmgn hb he
    have hFn := integrable_of_coupled_bound (hpN n) hmfn hD (hb.mono fun _ hw => hw.1)
    have hGn := integrable_of_coupled_bound (hpN n) hmgn hD (hb.mono fun _ hw => hw.2)
    have hfn : AEStronglyMeasurable (fun q => B q * FN n q) (P.map (pN n)) :=
      (hmB.aemeasurable.mul hmfn).aestronglyMeasurable
    have hgn : AEStronglyMeasurable (fun q => B q * GN n q) (P.map (pN n)) :=
      (hmB.aemeasurable.mul hmgn).aestronglyMeasurable
    have hh := integral_mul_eq_of_setIntegral_eq_on_pathFiltration s hFn hGn he B hPast
      (fun q => H.norm_coe_le_norm (stopPathAtTime q s))
    rw [integral_map (hpN n) hfn, integral_map (hpN n) hgn] at hh
    exact hh
  have hFT := tendsto_coupled_stopped_test_integral s hpN hPath hmFN hConvF hD hBF H
  have hGT := tendsto_coupled_stopped_test_integral s hpN hPath hmGN hConvG hD hBG H
  have hc : (∫ w, B (p w) * F (p w) ∂P) = ∫ w, B (p w) * G (p w) ∂P :=
    tendsto_nhds_unique hFT (hGT.congr' (hEq.mono fun _ hw => hw.symm))
  have hmBF : AEStronglyMeasurable (fun q => B q * F q) (P.map p) :=
    (hmB.aemeasurable.mul hmF).aestronglyMeasurable
  have hmBG : AEStronglyMeasurable (fun q => B q * G q) (P.map p) :=
    (hmB.aemeasurable.mul hmG).aestronglyMeasurable
  change (∫ q, B q * F q ∂(P.map p)) = ∫ q, B q * G q ∂(P.map p)
  rw [integral_map hp hmBF, integral_map hp hmBG]
  exact hc

end Coupling

end ISDE
