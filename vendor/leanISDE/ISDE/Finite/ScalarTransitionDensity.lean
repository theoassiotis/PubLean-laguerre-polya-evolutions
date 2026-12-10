import ISDE.Finite.ScalarAffineFlow
import ISDE.Finite.ScalarBridgeDensity
import Mathlib.MeasureTheory.Integral.Prod

/-! The transition law of the scalar diffusion (76)–(77) is a mixture of
the conditional bridge densities. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

/-- Change the affine path integral to normalized time and separate the
endpoint from the residual bridge. -/
theorem scalarAffineFlow_eq_scalarBridgeEndpoint_of_decomposition
    (b x : ℝ) (T : ℝ≥0) (w : ℝ≥0 → ℝ) (β : C(BrownianBridgeTime, ℝ))
    (hw : ∀ r : BrownianBridgeTime, w (T * (r : ℝ≥0)) = β r + ((r : ℝ≥0) : ℝ) * w T) :
    scalarAffineFlow b w x T = scalarBridgeEndpoint b T x β (w T) := by
  let a := b - 1 / 2
  let c := a * (T : ℝ)
  let E := Real.exp (w T + c)
  let f (s : ℝ) := (scalarAffineExp b w s.toNNReal)⁻¹
  have hscale : ((T : ℝ) * ∫ r in (0 : ℝ)..1, f ((T : ℝ) * r)) = ∫ s in (0 : ℝ)..T, f s := by
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f (T : ℝ)
  have hI : (∫ r in (0 : ℝ)..1, E * f ((T : ℝ) * r)) =
      ∫ r in (0 : ℝ)..1, Real.exp ((1 - r) * (w T + c) - β (scalarBridgeTimeAt r)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    have htime : (((T : ℝ) * r).toNNReal) = T * (scalarBridgeTimeAt r : ℝ≥0) := by
      have hmul : ((T : ℝ) * r).toNNReal = (T : ℝ).toNNReal * r.toNNReal :=
        Real.toNNReal_mul T.property
      rw [hmul, Real.toNNReal_coe, scalarBridgeTimeAt_val_of_mem hr]
    have hrval : ((scalarBridgeTimeAt r : ℝ≥0) : ℝ) = r := by
      rw [scalarBridgeTimeAt_val_of_mem hr, Real.coe_toNNReal r hr.1]
    change E * f ((T : ℝ) * r) = Real.exp ((1 - r) * (w T + c) - β (scalarBridgeTimeAt r))
    simp only [E, f, scalarAffineExp, htime, hw, ← Real.exp_neg, ← Real.exp_add, NNReal.coe_mul, hrval]
    congr 1
    dsimp only [c, a]
    ring
  change E * (x + 1 / 2 * ∫ s in (0 : ℝ)..T, f s) =
    x * E + ((T : ℝ) / 2) * ∫ r in (0 : ℝ)..1,
      Real.exp ((1 - r) * (w T + c) - β (scalarBridgeTimeAt r))
  rw [← hscale, ← hI, intervalIntegral.integral_const_mul]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The actual stochastic affine endpoint agrees almost surely with its
deterministic function of the endpoint and bridge. -/
theorem scalarAffineProcess_ae_eq_scalarBridgeEndpoint {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (b x : ℝ) (T : ℝ≥0) :
    scalarAffineProcess b x B T =ᵐ[P] fun ω =>
      scalarBridgeEndpoint b T x (normalizedBrownianBridgePath B T ω) (B T ω) := by
  filter_upwards [hB.cont, normalizedBrownianBridgePath_ae_eq hB T] with ω hω hbridge
  rw [scalarAffineProcess_eq_flow b x B T ω hω]
  apply scalarAffineFlow_eq_scalarBridgeEndpoint_of_decomposition
  intro r
  have he := congrFun hbridge r
  change normalizedBrownianBridgePath B T ω r = B (T * (r : ℝ≥0)) ω - ((r : ℝ≥0) : ℝ) * B T ω at he
  linarith

variable [IsProbabilityMeasure P]

/-- The transition is the image of the product of the Gaussian terminal
law and the Brownian bridge law under the deterministic endpoint map. -/
theorem scalarAffineTransitionKernel_eq_bridgeMap (D : SourceBrownianBasis 1 Ω P)
    (b x : ℝ) (T : ℝ≥0) : scalarAffineTransitionKernel D b T x =
    ((gaussianReal 0 T).prod (P.map (normalizedBrownianBridgePath (D.B 0) T))).map
      (fun p : ℝ × C(BrownianBridgeTime, ℝ) => scalarBridgeEndpoint b T x p.2 p.1) := by
  let W (ω : Ω) := (D.B 0 T ω, normalizedBrownianBridgePath (D.B 0) T ω)
  let G (p : ℝ × C(BrownianBridgeTime, ℝ)) := scalarBridgeEndpoint b T x p.2 p.1
  have hW : AEMeasurable W P := ((D.brownian 0).aemeasurable T).prodMk
    (aemeasurable_normalizedBrownianBridgePath (D.brownian 0) T)
  have hG : Measurable G := (continuous_scalarBridgeEndpoint_pair b T x).measurable
  have he : scalarAffineProcess b x (D.B 0) T =ᵐ[P] G ∘ W :=
    scalarAffineProcess_ae_eq_scalarBridgeEndpoint (D.brownian 0) b x T
  rw [scalarAffineTransitionKernel_apply, Measure.map_congr he,
    ← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hW]
  rw [show P.map W = (gaussianReal 0 T).prod (P.map (normalizedBrownianBridgePath (D.B 0) T)) from
    map_terminal_normalizedBrownianBridgePath (D.brownian 0) T]

/-- At positive times and nonnegative starts, the actual diffusion
transition has a Lebesgue density. -/
theorem scalarAffineTransitionKernel_absolutelyContinuous (D : SourceBrownianBasis 1 Ω P)
    (b x : ℝ) (T : ℝ≥0) (hT : 0 < T) (hx : 0 ≤ x) :
    scalarAffineTransitionKernel D b T x ≪ volume := by
  let G (p : ℝ × C(BrownianBridgeTime, ℝ)) := scalarBridgeEndpoint b T x p.2 p.1
  have hG : Measurable G := (continuous_scalarBridgeEndpoint_pair b T x).measurable
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hnull
  rw [scalarAffineTransitionKernel_eq_bridgeMap, Measure.map_apply hG hs, Measure.prod_apply_symm (hG hs)]
  have he (β : C(BrownianBridgeTime, ℝ)) : (gaussianReal 0 T) ((fun u => (u, β)) ⁻¹' (G ⁻¹' s)) = 0 := by
    change (gaussianReal 0 T) ((scalarBridgeEndpoint b T x β) ⁻¹' s) = 0
    rw [← Measure.map_apply (continuous_scalarBridgeEndpoint b T x β).measurable hs]
    exact scalarBridgeEndpoint_map_absolutelyContinuous b T x β hT hx hnull
  simp only [he, lintegral_zero]

private theorem continuous_scalarBridgeEndpoint_startEndpointBridge (b : ℝ) (T : ℝ≥0) :
    Continuous (fun p : ℝ × ℝ × C(BrownianBridgeTime, ℝ) => scalarBridgeEndpoint b T p.1 p.2.2 p.2.1) := by
  have hzero := (continuous_scalarBridgeEndpoint_pair b T 0).comp
    (continuous_snd : Continuous (Prod.snd : ℝ × ℝ × C(BrownianBridgeTime, ℝ) → _))
  have he (p : ℝ × ℝ × C(BrownianBridgeTime, ℝ)) : scalarBridgeEndpoint b T p.1 p.2.2 p.2.1 =
      p.1 * Real.exp (p.2.1 + (b - 1 / 2) * (T : ℝ)) + scalarBridgeEndpoint b T 0 p.2.2 p.2.1 := by
    simp [scalarBridgeEndpoint]
  simp_rw [he]
  exact (by fun_prop : Continuous (fun p : ℝ × ℝ × C(BrownianBridgeTime, ℝ) =>
    p.1 * Real.exp (p.2.1 + (b - 1 / 2) * (T : ℝ)))).add hzero

private theorem measurable_scalarBridgeEndpointDeriv_startEndpointBridge (b : ℝ) (T : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ × C(BrownianBridgeTime, ℝ) => scalarBridgeEndpointDeriv b T p.1 p.2.2 p.2.1) := by
  let A := ℝ × ℝ × C(BrownianBridgeTime, ℝ)
  let c := (b - 1 / 2) * (T : ℝ)
  let f (p : A × ℝ) := (1 - p.2) * Real.exp ((1 - p.2) * (p.1.2.1 + c) -
    p.1.2.2 (scalarBridgeTimeAt p.2))
  have hf : Continuous f := by
    have hβ : Continuous (fun p : A × ℝ => p.1.2.2 (scalarBridgeTimeAt p.2)) :=
      continuous_eval.comp (continuous_fst.snd.snd.prodMk
        (continuous_scalarBridgeTimeAt.comp continuous_snd))
    have hr : Continuous (fun p : A × ℝ => 1 - p.2) := continuous_const.sub continuous_snd
    have hu : Continuous (fun p : A × ℝ => p.1.2.1 + c) := continuous_fst.snd.fst.add continuous_const
    exact hr.mul (Real.continuous_exp.comp ((hr.mul hu).sub hβ))
  have hI : Measurable (fun p : A => ∫ r in (0 : ℝ)..1, f (p, r)) := by
    simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (hf.measurable.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ).restrict (Ioc 0 1))).measurable
  change Measurable (fun p : A => p.1 * Real.exp (p.2.1 + c) + (T : ℝ) / 2 * ∫ r in (0 : ℝ)..1, f (p, r))
  exact (by fun_prop : Measurable (fun p : A => p.1 * Real.exp (p.2.1 + c))).add
    (measurable_const.mul hI)

private noncomputable def bridgeInverseOnPositive (b : ℝ) (T : ℝ≥0) (hT : 0 < T)
    (p : ℝ≥0 × ℝ × C(BrownianBridgeTime, ℝ)) : ℝ :=
  if 0 < p.2.1 then scalarBridgeEndpointInverse b T p.1 p.2.2 hT p.1.property p.2.1 else 0

private theorem measurable_bridgeInverseOnPositive (b : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    Measurable (bridgeInverseOnPositive b T hT) := by
  let A := ℝ≥0 × ℝ × C(BrownianBridgeTime, ℝ)
  let U : Set A := {p | 0 < p.2.1}
  have hU : MeasurableSet U := measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  apply measurable_of_Iio
  intro y
  let V : Set A := {p | p.2.1 < scalarBridgeEndpoint b T p.1 p.2.2 y}
  have hG : Measurable (fun p : A => scalarBridgeEndpoint b T p.1 p.2.2 y) :=
    (continuous_scalarBridgeEndpoint_startEndpointBridge b T).measurable.comp
      (by fun_prop : Measurable (fun p : A => ((p.1 : ℝ), y, p.2.2)))
  have hV : MeasurableSet V := measurableSet_lt (measurable_fst.comp measurable_snd) hG
  have hpre : (bridgeInverseOnPositive b T hT) ⁻¹' Iio y = (U ∩ V) ∪ (if 0 < y then Uᶜ else ∅) := by
    ext p
    have hUp : p ∈ U ↔ 0 < p.2.1 := Iff.rfl
    have hVp : p ∈ V ↔ p.2.1 < scalarBridgeEndpoint b T p.1 p.2.2 y := Iff.rfl
    by_cases hz : 0 < p.2.1
    · have hzrange : p.2.1 ∈ range (scalarBridgeEndpoint b T p.1 p.2.2) := by
        rw [range_scalarBridgeEndpoint b T p.1 p.2.2 hT p.1.property]
        exact hz
      obtain ⟨u, hu⟩ := hzrange
      have hinv : scalarBridgeEndpointInverse b T p.1 p.2.2 hT p.1.property p.2.1 = u := by
        rw [← hu]
        exact scalarBridgeEndpointInverse_leftInverse b T p.1 p.2.2 hT p.1.property u
      have hlt : u < y ↔ p.2.1 < scalarBridgeEndpoint b T p.1 p.2.2 y := by
        rw [← hu]
        exact (strictMono_scalarBridgeEndpoint b T p.1 p.2.2 hT p.1.property).lt_iff_lt.symm
      by_cases hy : 0 < y <;> simp [bridgeInverseOnPositive, hUp, hVp, hz, hy, hinv, hlt]
    · by_cases hy : 0 < y <;> simp [bridgeInverseOnPositive, hUp, hVp, hz, hy]
  rw [hpre]
  exact (hU.inter hV).union (by split_ifs <;> simp [hU.compl])

/-- The conditional density is jointly measurable in the nonnegative start,
the endpoint value, and the continuous bridge. -/
theorem measurable_scalarBridgeEndpointDensity_startValueBridge (b : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    Measurable (fun p : ℝ≥0 × ℝ × C(BrownianBridgeTime, ℝ) =>
      scalarBridgeEndpointDensity b T p.1 p.2.2 hT p.1.property p.2.1) := by
  let A := ℝ≥0 × ℝ × C(BrownianBridgeTime, ℝ)
  let H := bridgeInverseOnPositive b T hT
  have hH : Measurable H := measurable_bridgeInverseOnPositive b T hT
  have hD : Measurable (fun p : A => scalarBridgeEndpointDeriv b T p.1 p.2.2 (H p)) :=
    (measurable_scalarBridgeEndpointDeriv_startEndpointBridge b T).comp
      (measurable_coe_nnreal_real.comp measurable_fst |>.prodMk
        (hH.prodMk (measurable_snd.comp measurable_snd)))
  have he (p : A) : scalarBridgeEndpointDensity b T p.1 p.2.2 hT p.1.property p.2.1 =
      if 0 < p.2.1 then gaussianPDF 0 T (H p) /
        ENNReal.ofReal (scalarBridgeEndpointDeriv b T p.1 p.2.2 (H p)) else 0 := by
    by_cases hy : 0 < p.2.1 <;> simp [H, bridgeInverseOnPositive, scalarBridgeEndpointDensity, hy]
  simp_rw [he]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
    (((measurable_gaussianPDF 0 T).comp hH).div hD.ennreal_ofReal) measurable_const

/-- Average the conditional endpoint densities over the actual bridge law. -/
noncomputable def scalarAffineTransitionDensityENNReal (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) (x : ℝ≥0) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ β, scalarBridgeEndpointDensity b T x β hT x.property z
    ∂(P.map (normalizedBrownianBridgePath (D.B 0) T))

theorem measurable_scalarAffineTransitionDensityENNReal (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    Measurable (fun p : ℝ≥0 × ℝ => scalarAffineTransitionDensityENNReal D b T hT p.1 p.2) := by
  let μ := P.map (normalizedBrownianBridgePath (D.B 0) T)
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  have hm : Measurable (fun p : (ℝ≥0 × ℝ) × C(BrownianBridgeTime, ℝ) =>
      scalarBridgeEndpointDensity b T p.1.1 p.2 hT p.1.1.property p.1.2) :=
    (measurable_scalarBridgeEndpointDensity_startValueBridge b T hT).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact hm.lintegral_prod_right' (ν := μ)

theorem scalarAffineTransitionKernel_eq_withDensityENNReal (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) (x : ℝ≥0) :
    scalarAffineTransitionKernel D b T x =
      volume.withDensity (scalarAffineTransitionDensityENNReal D b T hT x) := by
  let μ := P.map (normalizedBrownianBridgePath (D.B 0) T)
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  let G (p : ℝ × C(BrownianBridgeTime, ℝ)) := scalarBridgeEndpoint b T x p.2 p.1
  have hG : Measurable G := (continuous_scalarBridgeEndpoint_pair b T x).measurable
  ext s hs
  rw [scalarAffineTransitionKernel_eq_bridgeMap, Measure.map_apply hG hs,
    Measure.prod_apply_symm (hG hs), withDensity_apply _ hs]
  have he (β : C(BrownianBridgeTime, ℝ)) :
      (gaussianReal 0 T) ((fun u => (u, β)) ⁻¹' (G ⁻¹' s)) =
        ∫⁻ z in s, scalarBridgeEndpointDensity b T x β hT x.property z := by
    change (gaussianReal 0 T) ((scalarBridgeEndpoint b T x β) ⁻¹' s) = _
    rw [← Measure.map_apply (continuous_scalarBridgeEndpoint b T x β).measurable hs,
      scalarBridgeEndpoint_map_eq_withDensity b T x β hT x.property, withDensity_apply _ hs]
  simp only [he, scalarAffineTransitionDensityENNReal]
  have hm : Measurable (fun p : C(BrownianBridgeTime, ℝ) × ℝ =>
      scalarBridgeEndpointDensity b T x p.1 hT x.property p.2) :=
    (measurable_scalarBridgeEndpointDensity_startValueBridge b T hT).comp
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  exact lintegral_lintegral_swap hm.aemeasurable

/-- Real-valued transition density on nonnegative spatial starts. -/
noncomputable def scalarAffineTransitionDensity (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) (x : ℝ≥0) (z : ℝ) : ℝ :=
  (scalarAffineTransitionDensityENNReal D b T hT x z).toReal

theorem measurable_scalarAffineTransitionDensity (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    Measurable (fun p : ℝ≥0 × ℝ => scalarAffineTransitionDensity D b T hT p.1 p.2) :=
  (measurable_scalarAffineTransitionDensityENNReal D b T hT).ennreal_toReal

omit [IsProbabilityMeasure P] in
theorem scalarAffineTransitionDensity_nonneg (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) (x : ℝ≥0) (z : ℝ) :
    0 ≤ scalarAffineTransitionDensity D b T hT x z := ENNReal.toReal_nonneg

theorem scalarAffineTransitionKernel_eq_withDensity (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (T : ℝ≥0) (hT : 0 < T) (x : ℝ≥0) :
    scalarAffineTransitionKernel D b T x = volume.withDensity
      (fun z => ENNReal.ofReal (scalarAffineTransitionDensity D b T hT x z)) := by
  let q := scalarAffineTransitionDensityENNReal D b T hT x
  have hm : Measurable q := (measurable_scalarAffineTransitionDensityENNReal D b T hT).comp
    (measurable_const.prodMk measurable_id)
  have hk := scalarAffineTransitionKernel_eq_withDensityENNReal D b T hT x
  have hmass : ∫⁻ z, q z = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply q MeasurableSet.univ]
    rw [← hk, measure_univ]
  rw [hk]
  apply withDensity_congr_ae
  filter_upwards [ae_lt_top hm (by rw [hmass]; simp)] with z hz
  exact (ENNReal.ofReal_toReal hz.ne).symm

end ISDE.Finite
