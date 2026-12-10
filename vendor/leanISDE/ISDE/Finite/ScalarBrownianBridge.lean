import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! Separate the endpoint of the real Brownian driver from its bridge on a
fixed horizon. This supports the scalar density regularity used in the
backward equation argument in §3.2 of arXiv:2408.00717v2. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

namespace ISDE.Finite

/-- The unit interval of normalized Brownian bridge times. -/
abbrev BrownianBridgeTime := Set.Icc (0 : ℝ≥0) 1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The residual after subtracting the linear interpolation to `B T`. -/
noncomputable def normalizedBrownianBridge (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ω : Ω) (r : BrownianBridgeTime) : ℝ :=
  B (T * (r : ℝ≥0)) ω - ((r : ℝ≥0) : ℝ) * B T ω

private theorem bridge_terminal_isGaussianProcess (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    IsGaussianProcess (Sum.elim
      (fun r : BrownianBridgeTime => fun ω => normalizedBrownianBridge B T ω r)
      (fun _ : Unit => B T)) P := by
  classical
  apply hB.isGaussianProcess.of_isGaussianProcess
  rintro (r | ⟨⟩)
  · refine ⟨{T, T * (r : ℝ≥0)},
      { toFun x := x ⟨T * (r : ℝ≥0), by simp⟩ - ((r : ℝ≥0) : ℝ) * x ⟨T, by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, fun _ => rfl⟩
  · refine ⟨{T},
      { toFun x := x ⟨T, by simp⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }, fun _ => rfl⟩

/-- The endpoint is independent of the entire normalized residual field. -/
theorem indepFun_normalizedBrownianBridge_terminal (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    IndepFun (normalizedBrownianBridge B T) (B T) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h := (bridge_terminal_isGaussianProcess hB T).indepFun_of_covariance_eq_zero
    (fun r => (hB.aemeasurable (T * (r : ℝ≥0))).sub (aemeasurable_const.mul (hB.aemeasurable T)))
    (fun _ => hB.aemeasurable T) ?_
  · exact h.comp (φ := id) (ψ := fun f : Unit → ℝ => f ()) measurable_id (measurable_pi_apply ())
  · intro r _
    have htime : T * (r : ℝ≥0) ≤ T := mul_le_of_le_one_right zero_le r.property.2
    have hLp (t : ℝ≥0) : MemLp (B t) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    change cov[fun ω => B (T * (r : ℝ≥0)) ω - ((r : ℝ≥0) : ℝ) * B T ω, B T; P] = 0
    rw [covariance_fun_sub_left (hLp _) ((hLp T).const_mul _) (hLp T),
      covariance_const_mul_left, hB.covariance_eval, hB.covariance_eval, min_eq_left htime,
      min_self, NNReal.coe_mul, mul_comm (T : ℝ), sub_self]

/-- On the original time interval, the endpoint is independent of the
residual field obtained by subtracting the affine endpoint interpolation. -/
theorem indepFun_terminal_brownianBridge (hB : IsPreBrownianReal B P) {T : ℝ≥0} (hT : 0 < T) :
    IndepFun (B T)
      (fun ω (s : Set.Iic T) => B s ω - ((s : ℝ≥0) : ℝ) / (T : ℝ) * B T ω) P := by
  let r (s : Set.Iic T) : BrownianBridgeTime :=
    ⟨(s : ℝ≥0) / T, zero_le, (div_le_one₀ hT).mpr s.property⟩
  have h := (indepFun_normalizedBrownianBridge_terminal hB T).symm.comp
    (φ := id) (ψ := fun f s => f (r s)) measurable_id
    (measurable_pi_iff.mpr fun s => measurable_pi_apply (r s))
  change IndepFun (B T) (fun ω s => normalizedBrownianBridge B T ω (r s)) P at h
  have he (ω : Ω) (s : Set.Iic T) : normalizedBrownianBridge B T ω (r s) =
      B s ω - ((s : ℝ≥0) : ℝ) / (T : ℝ) * B T ω := by
    simp [r, normalizedBrownianBridge, mul_div_cancel₀ _ hT.ne']
  simpa only [he] using h

/-- Bundle the normalized residual as a continuous path. The zero path
serves as its value on the exceptional set of discontinuous driver paths. -/
noncomputable def normalizedBrownianBridgePath (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ω : Ω) : C(BrownianBridgeTime, ℝ) := by
  classical
  exact if h : Continuous (B · ω) then
    ⟨normalizedBrownianBridge B T ω, by unfold normalizedBrownianBridge; fun_prop⟩ else 0

/-- The bundled bridge equals the explicit residual simultaneously at all
normalized times, almost surely. -/
theorem normalizedBrownianBridgePath_ae_eq (hB : IsBrownianReal B P) (T : ℝ≥0) :
    (fun ω r => normalizedBrownianBridgePath B T ω r) =ᵐ[P] normalizedBrownianBridge B T := by
  filter_upwards [hB.cont] with ω hω
  funext r
  simp [normalizedBrownianBridgePath, hω]

/-- The residual path is a Borel path-valued random variable up to a null set. -/
theorem aemeasurable_normalizedBrownianBridgePath (hB : IsBrownianReal B P) (T : ℝ≥0) :
    AEMeasurable (normalizedBrownianBridgePath B T) P := by
  apply NullMeasurable.aemeasurable
  have h : @Measurable (NullMeasurableSpace Ω P) (C(BrownianBridgeTime, ℝ)) _ _
      (normalizedBrownianBridgePath B T) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro r
    have hm : AEMeasurable (fun ω => normalizedBrownianBridge B T ω r) P :=
      (hB.toIsPreBrownianReal.aemeasurable (T * (r : ℝ≥0))).sub
      (aemeasurable_const.mul (hB.toIsPreBrownianReal.aemeasurable T))
    exact (hm.nullMeasurable.congr ((normalizedBrownianBridgePath_ae_eq hB T).symm.mono
      fun _ he => congrFun he r)).measurable'
  exact h

/-- Independence holds on the continuous path space with the Borel
sigma-algebra of compact-open convergence. -/
theorem indepFun_terminal_normalizedBrownianBridgePath (hB : IsBrownianReal B P) (T : ℝ≥0) :
    IndepFun (B T) (normalizedBrownianBridgePath B T) P := by
  have h := (indepFun_normalizedBrownianBridge_terminal hB.toIsPreBrownianReal T).symm.congr
    Filter.EventuallyEq.rfl (normalizedBrownianBridgePath_ae_eq hB T).symm
  change Indep (MeasurableSpace.comap (B T) inferInstance)
    (MeasurableSpace.comap (normalizedBrownianBridgePath B T) inferInstance) P
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  change Indep (MeasurableSpace.comap (B T) inferInstance)
    (MeasurableSpace.comap (fun ω r => normalizedBrownianBridgePath B T ω r)
      MeasurableSpace.pi) P at h
  simpa only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def] using h

/-- The joint endpoint–bridge law factors on the actual continuous path space. -/
theorem map_terminal_normalizedBrownianBridgePath (hB : IsBrownianReal B P) (T : ℝ≥0) :
    P.map (fun ω => (B T ω, normalizedBrownianBridgePath B T ω)) =
      (gaussianReal 0 T).prod (P.map (normalizedBrownianBridgePath B T)) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  rw [(indepFun_terminal_normalizedBrownianBridgePath hB T).map_prod_eq_prod_map_map
    (hB.toIsPreBrownianReal.aemeasurable T) (aemeasurable_normalizedBrownianBridgePath hB T),
    (hB.toIsPreBrownianReal.hasLaw_eval T).map_eq]

end ISDE.Finite
