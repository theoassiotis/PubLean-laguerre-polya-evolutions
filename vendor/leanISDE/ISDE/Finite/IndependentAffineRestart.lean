import ISDE.Finite.IndependentAffineDiffusions

/-! Restart of the independent scalar copies at deterministic times,
with tests of the entire future increment path. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ae_independentAffineProcess_from_raw (D : SourceBrownianBasis 1 Ω P) (b : ℝ)
    (x : Fin N → ℝ) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin N => P), ∀ t : ℝ≥0,
      independentAffinePathMap b t (x, fun i r => D.B 0 r (w i)) =
        independentAffineProcess D b x t w := by
  filter_upwards [ae_continuous_affineDrivers D N] with w hw
  intro t
  funext i
  change scalarAffinePathMap b t (x i, fun r => D.B 0 r (w i)) =
    scalarAffineProcess b (x i) (D.B 0) t (w i)
  rw [scalarAffinePathMap_eq_flow _ _ _ (hw i), scalarAffineProcess_eq_flow _ _ _ _ _ (hw i)]

/-- Tonelli's identity for a past weight multiplied by an arbitrary
nonnegative measurable test of the current row and all future increments. -/
theorem lintegral_independentAffineFuture (D : SourceBrownianBasis 1 Ω P) (b : ℝ)
    (x : Fin N → ℝ) (s : ℝ≥0) {g : (Fin N → Ω) → ℝ≥0∞}
    (hg : Measurable[independentAffineDriverFiltration D N s] g)
    {F : ((Fin N → ℝ) × (Fin N → ℝ≥0 → ℝ)) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, g w * F (independentAffineProcess D b x s w,
        fun i r => D.B 0 (s + r) (w i) - D.B 0 s (w i)) ∂Measure.pi (fun _ : Fin N => P)) =
      ∫⁻ w, g w * (∫⁻ w', F (independentAffineProcess D b x s w,
        fun i r => D.B 0 r (w' i)) ∂Measure.pi (fun _ : Fin N => P)) ∂Measure.pi (fun _ : Fin N => P) := by
  let μ := Measure.pi (fun _ : Fin N => P)
  let X := independentAffineProcess D b x s
  let H := (Fin N → ℝ) × ℝ≥0∞
  let Q := Fin N → ℝ≥0 → ℝ
  let U (w : Fin N → Ω) : H := (X w, g w)
  let V (w : Fin N → Ω) : Q := fun i r => D.B 0 (s + r) (w i) - D.B 0 s (w i)
  let R (w : Fin N → Ω) : Q := fun i r => D.B 0 r (w i)
  have hV : Measurable V := Measurable.of_eval fun i =>
    (measurable_affineFutureDriver D s).comp (measurable_pi_apply i)
  have hR : Measurable R := Measurable.of_eval fun i =>
    (measurable_affineRawDriver D).comp (measurable_pi_apply i)
  have hUp : Measurable[independentAffineDriverFiltration D N s] U :=
    (measurable_independentAffineProcess_natural D b x s).prodMk hg
  have hU : Measurable U := hUp.mono ((independentAffineDriverFiltration D N).le s) le_rfl
  have hUV : IndepFun U V μ := indep_of_indep_of_le_left
    (indep_independentAffineFuture_history D N s).symm (measurable_iff_comap_le.mp hUp)
  have hJoint := hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable
  let G (p : H × Q) := p.1.2 * F (p.1.1, p.2)
  have hG : Measurable G := measurable_fst.snd.mul (hF.comp (measurable_fst.fst.prodMk measurable_snd))
  let : IsFiniteMeasure (μ.map R) := Measure.isFiniteMeasure_map μ _
  calc
    (∫⁻ w, g w * F (X w, V w) ∂μ) = ∫⁻ p, G p ∂(μ.map U).prod (μ.map R) := by
      rw [← map_independentAffineFuture_eq_raw D N s, ← hJoint, lintegral_map hG (hU.prodMk hV)]
    _ = ∫⁻ u, ∫⁻ v, G (u,v) ∂μ.map R ∂μ.map U := lintegral_prod G hG.aemeasurable
    _ = ∫⁻ w, ∫⁻ v, G (U w,v) ∂μ.map R ∂μ := lintegral_map hG.lintegral_prod_right' hU
    _ = ∫⁻ w, g w * (∫⁻ w', F (X w, R w') ∂μ) ∂μ := by
      apply lintegral_congr
      intro w
      have hFr : Measurable (fun v : Q => F (X w,v)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ v, g w * F (X w,v) ∂μ.map R) = _
      rw [lintegral_const_mul _ hFr, lintegral_map hFr hR]

end ISDE.Finite
