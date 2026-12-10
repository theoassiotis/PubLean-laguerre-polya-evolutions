import ISDE.Finite.ScalarBrownianBridge
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-! The scalar affine endpoint conditioned on a Brownian bridge. Its endpoint
map is strictly increasing and gives an absolutely continuous law in the
Gaussian endpoint variable, including for a zero spatial start. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ISDE.Finite

/-- Extend a normalized bridge to real times by clamping to its interval. -/
noncomputable def scalarBridgeTimeAt (r : ℝ) : BrownianBridgeTime :=
  projIcc (0 : ℝ≥0) 1 zero_le_one r.toNNReal

@[continuity, fun_prop]
theorem continuous_scalarBridgeTimeAt : Continuous scalarBridgeTimeAt :=
  continuous_projIcc.comp continuous_real_toNNReal

theorem scalarBridgeTimeAt_val_of_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (scalarBridgeTimeAt r : ℝ≥0) = r.toNNReal := by
  have h : r.toNNReal ∈ Icc (0 : ℝ≥0) 1 := ⟨zero_le, by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1, NNReal.coe_one]
    exact hr.2⟩
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one h)

private noncomputable def bridgeExponential (c : ℝ) (β : C(BrownianBridgeTime, ℝ))
    (u r : ℝ) : ℝ :=
  Real.exp ((1 - r) * (u + c) - β (scalarBridgeTimeAt r))

/-- The terminal value at start `x`, linear drift `b`, and time `T`, given a
fixed normalized bridge `β` and the Gaussian endpoint `u`. -/
noncomputable def scalarBridgeEndpoint (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (u : ℝ) : ℝ :=
  let c := (b - 1 / 2) * (T : ℝ)
  x * Real.exp (u + c) + ((T : ℝ) / 2) * ∫ r in (0 : ℝ)..1, bridgeExponential c β u r

/-- The slope of the scalar endpoint map in its Gaussian endpoint. -/
noncomputable def scalarBridgeEndpointDeriv (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (u : ℝ) : ℝ :=
  let c := (b - 1 / 2) * (T : ℝ)
  x * Real.exp (u + c) + ((T : ℝ) / 2) * ∫ r in (0 : ℝ)..1, (1 - r) * bridgeExponential c β u r

private theorem continuous_bridgeExponential (c : ℝ) (β : C(BrownianBridgeTime, ℝ)) :
    Continuous (Function.uncurry (bridgeExponential c β)) := by
  unfold Function.uncurry bridgeExponential
  fun_prop

private theorem continuous_unitIntervalIntegral {X : Type*} [TopologicalSpace X]
    {F : X → ℝ → ℝ} (hF : Continuous F.uncurry) :
    Continuous (fun p => ∫ r in (0 : ℝ)..1, F p r) := by
  let CUnit := C(Icc (0 : ℝ) 1, ℝ)
  let f (p : X) : CUnit := ⟨fun r => F p r,
    hF.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry _ <|
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let cl := projIcc (0 : ℝ) 1 zero_le_one
  have hcl : Continuous cl := continuous_projIcc
  let L : CUnit →ₗ[ℝ] ℝ :=
    { toFun g := ∫ r in (0 : ℝ)..1, g (cl r)
      map_add' g k := by
        change (∫ r in (0 : ℝ)..1, g (cl r) + k (cl r)) = _
        exact intervalIntegral.integral_add ((g.continuous.comp hcl).intervalIntegrable _ _)
          ((k.continuous.comp hcl).intervalIntegrable _ _)
      map_smul' c g := by
        change (∫ r in (0 : ℝ)..1, c * g (cl r)) = c * ∫ r in (0 : ℝ)..1, g (cl r)
        exact intervalIntegral.integral_const_mul _ _ }
  let I : CUnit →L[ℝ] ℝ := L.mkContinuous 1 fun g => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun r _ => g.norm_coe_le_norm (cl r))
    simpa [L] using h
  have he (p : X) : (∫ r in (0 : ℝ)..1, F p r) = I (f p) := by
    change (∫ r in (0 : ℝ)..1, F p r) = ∫ r in (0 : ℝ)..1, F p (cl r)
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    change F p r = F p (cl r)
    rw [show (cl r : ℝ) = r from congrArg Subtype.val (projIcc_of_mem zero_le_one hr)]
  simpa only [he, Function.comp_def] using I.continuous.comp hf

private theorem hasDerivAt_integral_bridgeExponential (c : ℝ) (β : C(BrownianBridgeTime, ℝ))
    (u : ℝ) :
    HasDerivAt (fun v => ∫ r in (0 : ℝ)..1, bridgeExponential c β v r)
      (∫ r in (0 : ℝ)..1, (1 - r) * bridgeExponential c β u r) u := by
  let F := bridgeExponential c β
  let F' (v r : ℝ) := (1 - r) * F v r
  let S := Icc (u - 1) (u + 1)
  have hS : S ∈ 𝓝 u := Icc_mem_nhds (by linarith) (by linarith)
  have hF : Continuous F.uncurry := continuous_bridgeExponential c β
  have hF' : Continuous F'.uncurry := (continuous_const.sub continuous_snd).mul hF
  have hK : IsCompact (S ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.bddAbove_image hF'.norm.continuousOn
  have hFcont (v : ℝ) : Continuous (F v) := hF.comp (continuous_const.prodMk continuous_id)
  have hF'cont (v : ℝ) : Continuous (F' v) := hF'.comp (continuous_const.prodMk continuous_id)
  have hFderiv (v r : ℝ) : HasDerivAt (fun s => F s r) (F' v r) v := by
    exact (((hasDerivAt_id v).add_const c).const_mul (1 - r) |>.sub_const
      (β (scalarBridgeTimeAt r)) |>.exp).congr_deriv (by simp [F', F, bridgeExponential, mul_comm])
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (a := 0) (b := 1) (μ := volume) (bound := fun _ => M) hS
    (Eventually.of_forall fun v => (hFcont v).aestronglyMeasurable)
    ((hFcont u).intervalIntegrable _ _) ((hF'cont u).aestronglyMeasurable) ?_
    (intervalIntegrable_const) (Eventually.of_forall fun r _ v _ => hFderiv v r)).2
  filter_upwards with r hr v hv
  apply hM
  refine ⟨(v, r), ⟨hv, ?_⟩, rfl⟩
  rw [uIoc_of_le zero_le_one] at hr
  exact Ioc_subset_Icc_self hr

/-- Differentiation of the conditional endpoint map under the bridge integral. -/
theorem hasDerivAt_scalarBridgeEndpoint (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (u : ℝ) :
    HasDerivAt (scalarBridgeEndpoint b T x β) (scalarBridgeEndpointDeriv b T x β u) u := by
  let c := (b - 1 / 2) * (T : ℝ)
  change HasDerivAt (fun v => scalarBridgeEndpoint b T x β v) (scalarBridgeEndpointDeriv b T x β u) u
  simpa only [scalarBridgeEndpoint, scalarBridgeEndpointDeriv, mul_one, id_eq, Pi.add_def, c] using
    ((((hasDerivAt_id u).add_const c).exp).const_mul x).add
      ((hasDerivAt_integral_bridgeExponential c β u).const_mul ((T : ℝ) / 2))

/-- The slope varies continuously with the Gaussian endpoint. -/
theorem continuous_scalarBridgeEndpointDeriv (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) : Continuous (scalarBridgeEndpointDeriv b T x β) := by
  let c := (b - 1 / 2) * (T : ℝ)
  let F (u r : ℝ) := (1 - r) * bridgeExponential c β u r
  have hF : Continuous F.uncurry :=
    (continuous_const.sub continuous_snd).mul (continuous_bridgeExponential c β)
  have hI := continuous_unitIntervalIntegral hF
  change Continuous (fun u => x * Real.exp (u + c) + (T : ℝ) / 2 * ∫ r in (0 : ℝ)..1, F u r)
  fun_prop

theorem continuous_scalarBridgeEndpoint (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) : Continuous (scalarBridgeEndpoint b T x β) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_scalarBridgeEndpoint b T x β u).continuousAt

theorem contDiff_one_scalarBridgeEndpoint (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) : ContDiff ℝ 1 (scalarBridgeEndpoint b T x β) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun u => (hasDerivAt_scalarBridgeEndpoint b T x β u).differentiableAt, ?_⟩
  have he : deriv (scalarBridgeEndpoint b T x β) = scalarBridgeEndpointDeriv b T x β :=
    funext fun u => (hasDerivAt_scalarBridgeEndpoint b T x β u).deriv
  rw [he]
  exact continuous_scalarBridgeEndpointDeriv b T x β

/-- The map is jointly continuous in the Gaussian endpoint and the bridge
path, so it can be applied to their joint Borel law. -/
theorem continuous_scalarBridgeEndpoint_pair (b : ℝ) (T : ℝ≥0) (x : ℝ) :
    Continuous (fun p : ℝ × C(BrownianBridgeTime, ℝ) => scalarBridgeEndpoint b T x p.2 p.1) := by
  let c := (b - 1 / 2) * (T : ℝ)
  let F (p : ℝ × C(BrownianBridgeTime, ℝ)) := bridgeExponential c p.2 p.1
  have hF : Continuous F.uncurry := by
    have hβ : Continuous (fun p : (ℝ × C(BrownianBridgeTime, ℝ)) × ℝ =>
        p.1.2 (scalarBridgeTimeAt p.2)) :=
      continuous_eval.comp (continuous_fst.snd.prodMk (continuous_scalarBridgeTimeAt.comp continuous_snd))
    unfold Function.uncurry F bridgeExponential
    fun_prop
  have hI := continuous_unitIntervalIntegral hF
  change Continuous (fun p : ℝ × C(BrownianBridgeTime, ℝ) =>
    x * Real.exp (p.1 + c) + (T : ℝ) / 2 * ∫ r in (0 : ℝ)..1, F p r)
  fun_prop

/-- The immigration integral makes the slope strictly positive even at `x = 0`. -/
theorem scalarBridgeEndpointDeriv_pos (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (hT : 0 < T) (hx : 0 ≤ x) (u : ℝ) :
    0 < scalarBridgeEndpointDeriv b T x β u := by
  let c := (b - 1 / 2) * (T : ℝ)
  let f (r : ℝ) := (1 - r) * bridgeExponential c β u r
  have hf : Continuous f := (continuous_const.sub continuous_id).mul
    ((continuous_bridgeExponential c β).comp (continuous_const.prodMk continuous_id))
  have hp : 0 < ∫ r in (0 : ℝ)..1, f r := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable _ _) _ zero_lt_one
    exact fun r hr => mul_pos (sub_pos.mpr hr.2) (Real.exp_pos _)
  change 0 < x * Real.exp (u + c) + (T : ℝ) / 2 * ∫ r in (0 : ℝ)..1, f r
  have hT' : (0 : ℝ) < T := hT
  exact add_pos_of_nonneg_of_pos (mul_nonneg hx (Real.exp_pos _).le) (mul_pos (half_pos hT') hp)

theorem strictMono_scalarBridgeEndpoint (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (hT : 0 < T) (hx : 0 ≤ x) :
    StrictMono (scalarBridgeEndpoint b T x β) := by
  apply strictMono_of_deriv_pos
  intro u
  rw [(hasDerivAt_scalarBridgeEndpoint b T x β u).deriv]
  exact scalarBridgeEndpointDeriv_pos b T x β hT hx u

theorem scalarBridgeEndpoint_pos (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (hT : 0 < T) (hx : 0 ≤ x) (u : ℝ) :
    0 < scalarBridgeEndpoint b T x β u := by
  let c := (b - 1 / 2) * (T : ℝ)
  have hf : Continuous (bridgeExponential c β u) :=
    (continuous_bridgeExponential c β).comp (continuous_const.prodMk continuous_id)
  have hp := intervalIntegral.intervalIntegral_pos_of_pos (hf.intervalIntegrable 0 1)
    (fun _ => Real.exp_pos _) zero_lt_one
  have hT' : (0 : ℝ) < T := hT
  exact add_pos_of_nonneg_of_pos (mul_nonneg hx (Real.exp_pos _).le) (mul_pos (half_pos hT') hp)

/-- The integral contribution tends to zero as the Gaussian endpoint tends
to negative infinity. The fixed endpoint `r = 1` is a Lebesgue-null set. -/
theorem tendsto_scalarBridgeEndpoint_atBot (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) : Tendsto (scalarBridgeEndpoint b T x β) atBot (𝓝 0) := by
  let c := (b - 1 / 2) * (T : ℝ)
  let F := bridgeExponential c β
  have hF (u : ℝ) : Continuous (F u) :=
    (continuous_bridgeExponential c β).comp (continuous_const.prodMk continuous_id)
  have hu : Tendsto (fun u : ℝ => u + c) atBot atBot :=
    tendsto_atBot_add_const_right atBot c tendsto_id
  have hI : Tendsto (fun u => ∫ r in (0 : ℝ)..1, F u r) atBot (𝓝 0) := by
    suffices h : Tendsto (fun u => ∫ r in (0 : ℝ)..1, F u r) atBot
        (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) by
      simpa only [intervalIntegral.integral_zero] using h
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := F) (bound := fun _ => Real.exp ‖β‖)
    · exact Eventually.of_forall fun u => (hF u).aestronglyMeasurable
    · filter_upwards [eventually_le_atBot (-(c))] with u hu
      filter_upwards with r hr
      rw [uIoc_of_le zero_le_one] at hr
      rw [show ‖F u r‖ = F u r from Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.2)
        (show u + c ≤ 0 by linarith)
      have hβ : -β (scalarBridgeTimeAt r) ≤ ‖β‖ := (neg_le_abs _).trans <| by
        simpa only [Real.norm_eq_abs] using β.norm_coe_le_norm (scalarBridgeTimeAt r)
      change (1 - r) * (u + c) - β (scalarBridgeTimeAt r) ≤ ‖β‖
      linarith
    · exact intervalIntegrable_const
    · filter_upwards [(volume : Measure ℝ).ae_ne (1 : ℝ)] with r hne hr
      rw [uIoc_of_le zero_le_one] at hr
      have hpos : 0 < 1 - r := sub_pos.mpr (lt_of_le_of_ne hr.2 hne)
      have harg : Tendsto (fun u : ℝ => (1 - r) * (u + c) - β (scalarBridgeTimeAt r)) atBot atBot := by
        simpa only [sub_eq_add_neg] using
          tendsto_atBot_add_const_right atBot (-(β (scalarBridgeTimeAt r))) (hu.const_mul_atBot hpos)
      exact Real.tendsto_exp_atBot.comp harg
  change Tendsto (fun u => x * Real.exp (u + c) + (T : ℝ) / 2 * ∫ r in (0 : ℝ)..1, F u r)
    atBot (𝓝 0)
  simpa only [mul_zero, add_zero, Function.comp_def] using ((Real.tendsto_exp_atBot.comp hu).const_mul x).add
    (hI.const_mul ((T : ℝ) / 2))

/-- A positive-length portion of the bridge integral diverges as the
Gaussian endpoint tends to positive infinity, even at start zero. -/
theorem tendsto_scalarBridgeEndpoint_atTop (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (hT : 0 < T) (hx : 0 ≤ x) :
    Tendsto (scalarBridgeEndpoint b T x β) atTop atTop := by
  let c := (b - 1 / 2) * (T : ℝ)
  let F := bridgeExponential c β
  have hF (u : ℝ) : Continuous (F u) :=
    (continuous_bridgeExponential c β).comp (continuous_const.prodMk continuous_id)
  have hT' : (0 : ℝ) < T := hT
  have half_le_one : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hlower : Tendsto (fun u : ℝ => ((T : ℝ) / 2 * (1 / 2)) *
      Real.exp ((1 / 2) * (u + c) - ‖β‖)) atTop atTop := by
    have hu : Tendsto (fun u : ℝ => u + c) atTop atTop :=
      tendsto_atTop_add_const_right atTop c tendsto_id
    have harg : Tendsto (fun u : ℝ => (1 / 2) * (u + c) - ‖β‖) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-‖β‖)
        (hu.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    exact (Real.tendsto_exp_atTop.comp harg).const_mul_atTop (mul_pos (half_pos hT') (by norm_num))
  apply tendsto_atTop_mono' atTop _ hlower
  filter_upwards [eventually_ge_atTop (-(c))] with u hu
  let m := Real.exp ((1 / 2) * (u + c) - ‖β‖)
  have hpoint (r : ℝ) (hr : r ∈ Icc 0 (1 / 2 : ℝ)) : m ≤ F u r := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - r by linarith [hr.2])
      (show 0 ≤ u + c by linarith)
    have hβ : β (scalarBridgeTimeAt r) ≤ ‖β‖ := β.apply_le_norm _
    change (1 / 2) * (u + c) - ‖β‖ ≤ (1 - r) * (u + c) - β (scalarBridgeTimeAt r)
    linarith
  have hfirst : (∫ r in (0 : ℝ)..(1 / 2), m) ≤ ∫ r in (0 : ℝ)..(1 / 2), F u r :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      ((hF u).intervalIntegrable _ _) hpoint
  have hsecond : (∫ r in (0 : ℝ)..(1 / 2), F u r) ≤ ∫ r in (0 : ℝ)..1, F u r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hF u).intervalIntegrable _ _)
      ((hF u).intervalIntegrable (1 / 2) 1)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall half_le_one
      (fun _ => (Real.exp_pos _).le))
  calc
    ((T : ℝ) / 2 * (1 / 2)) * m = (T : ℝ) / 2 * ∫ r in (0 : ℝ)..(1 / 2), m := by
      rw [intervalIntegral.integral_const]
      ring
    _ ≤ (T : ℝ) / 2 * ∫ r in (0 : ℝ)..1, F u r :=
      mul_le_mul_of_nonneg_left (hfirst.trans hsecond) (half_pos hT').le
    _ ≤ scalarBridgeEndpoint b T x β u := le_add_of_nonneg_left (mul_nonneg hx (Real.exp_pos _).le)

/-- The endpoint map takes the real Gaussian endpoint onto the positive line. -/
theorem range_scalarBridgeEndpoint (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (hT : 0 < T) (hx : 0 ≤ x) :
    Set.range (scalarBridgeEndpoint b T x β) = Set.Ioi 0 := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact scalarBridgeEndpoint_pos b T x β hT hx u
  · intro hy
    have hy' : 0 < y := hy
    obtain ⟨a, ha⟩ := ((tendsto_scalarBridgeEndpoint_atBot b T x β).eventually (Iio_mem_nhds hy')).exists
    obtain ⟨d, hd⟩ := ((tendsto_scalarBridgeEndpoint_atTop b T x β hT hx).eventually_gt_atTop y).exists
    exact intermediate_value_univ a d (continuous_scalarBridgeEndpoint b T x β) ⟨ha.le, hd.le⟩

private theorem measurableEmbedding_scalarBridgeEndpoint (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (hT : 0 < T) (hx : 0 ≤ x) :
    MeasurableEmbedding (scalarBridgeEndpoint b T x β) :=
  (continuous_scalarBridgeEndpoint b T x β).measurable.measurableEmbedding
    (strictMono_scalarBridgeEndpoint b T x β hT hx).injective

/-- Invert the endpoint map on its positive range. The values outside the
range are immaterial for the conditional density. -/
noncomputable def scalarBridgeEndpointInverse (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (hT : 0 < T) (hx : 0 ≤ x) : ℝ → ℝ :=
  (measurableEmbedding_scalarBridgeEndpoint b T x β hT hx).invFun

theorem scalarBridgeEndpointInverse_leftInverse (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (hT : 0 < T) (hx : 0 ≤ x) :
    Function.LeftInverse (scalarBridgeEndpointInverse b T x β hT hx) (scalarBridgeEndpoint b T x β) :=
  (measurableEmbedding_scalarBridgeEndpoint b T x β hT hx).leftInverse_invFun

/-- The conditional density at a positive value is the endpoint Gaussian
density divided by the positive slope, both at the inverse image. -/
noncomputable def scalarBridgeEndpointDensity (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (hT : 0 < T) (hx : 0 ≤ x) (y : ℝ) : ℝ≥0∞ :=
  if 0 < y then
    let u := scalarBridgeEndpointInverse b T x β hT hx y
    gaussianPDF 0 T u / ENNReal.ofReal (scalarBridgeEndpointDeriv b T x β u)
  else 0

theorem measurable_scalarBridgeEndpointDensity (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (hT : 0 < T) (hx : 0 ≤ x) :
    Measurable (scalarBridgeEndpointDensity b T x β hT hx) := by
  let H := scalarBridgeEndpointInverse b T x β hT hx
  have hH : Measurable H := (measurableEmbedding_scalarBridgeEndpoint b T x β hT hx).measurable_invFun
  have hD : Measurable (fun u => ENNReal.ofReal (scalarBridgeEndpointDeriv b T x β u)) :=
    (continuous_scalarBridgeEndpointDeriv b T x β).measurable.ennreal_ofReal
  exact Measurable.ite measurableSet_Ioi ((measurable_gaussianPDF 0 T).comp hH |>.div (hD.comp hH))
    measurable_const

/-- The conditional law is exactly the Lebesgue density obtained by changing
variables from the Gaussian endpoint. -/
theorem scalarBridgeEndpoint_map_eq_withDensity (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (hT : 0 < T) (hx : 0 ≤ x) :
    (gaussianReal 0 T).map (scalarBridgeEndpoint b T x β) =
      volume.withDensity (scalarBridgeEndpointDensity b T x β hT hx) := by
  let G := scalarBridgeEndpoint b T x β
  let D := scalarBridgeEndpointDeriv b T x β
  let q := scalarBridgeEndpointDensity b T x β hT hx
  have hG : Measurable G := (continuous_scalarBridgeEndpoint b T x β).measurable
  have hmono := strictMono_scalarBridgeEndpoint b T x β hT hx
  have hweight (u : ℝ) : ENNReal.ofReal (D u) * q (G u) = gaussianPDF 0 T u := by
    have hGpos : 0 < G u := scalarBridgeEndpoint_pos b T x β hT hx u
    have hDpos : 0 < D u := scalarBridgeEndpointDeriv_pos b T x β hT hx u
    have hleft : scalarBridgeEndpointInverse b T x β hT hx (G u) = u :=
      scalarBridgeEndpointInverse_leftInverse b T x β hT hx u
    simp only [q, scalarBridgeEndpointDensity, ite_eq_left hGpos, hleft]
    exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hDpos).ne' ENNReal.ofReal_ne_top
  have hsupport : (Ioi (0 : ℝ)).indicator q = q := by
    funext y
    by_cases hy : 0 < y <;> simp [q, scalarBridgeEndpointDensity, Set.indicator, hy]
  ext s hs
  rw [Measure.map_apply hG hs, gaussianReal_of_var_ne_zero 0 hT.ne',
    withDensity_apply _ (hG hs), withDensity_apply _ hs]
  calc
    (∫⁻ u in G ⁻¹' s, gaussianPDF 0 T u) = ∫⁻ u in G ⁻¹' s, ENNReal.ofReal (D u) * q (G u) := by
      simp only [hweight]
    _ = ∫⁻ y in G '' (G ⁻¹' s), q y :=
      (lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (hG hs)
        (fun u _ => (hasDerivAt_scalarBridgeEndpoint b T x β u).hasDerivWithinAt)
        (hmono.monotone.monotoneOn _) q).symm
    _ = ∫⁻ y in s, q y := by
      rw [image_preimage_eq_inter_range, show range G = Ioi 0 from range_scalarBridgeEndpoint b T x β hT hx]
      nth_rw 2 [← hsupport]
      rw [setLIntegral_indicator measurableSet_Ioi, inter_comm]

/-- Given a fixed continuous bridge, the conditional endpoint law has a
Lebesgue density for every nonnegative start. -/
theorem scalarBridgeEndpoint_map_absolutelyContinuous (b : ℝ) (T : ℝ≥0) (x : ℝ)
    (β : C(BrownianBridgeTime, ℝ)) (hT : 0 < T) (hx : 0 ≤ x) :
    (gaussianReal 0 T).map (scalarBridgeEndpoint b T x β) ≪ volume := by
  rw [scalarBridgeEndpoint_map_eq_withDensity b T x β hT hx]
  exact withDensity_absolutelyContinuous _ _

end ISDE.Finite
