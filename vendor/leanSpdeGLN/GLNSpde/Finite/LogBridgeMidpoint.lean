module

public import GLNSpde.Finite.LogBrownianBridge

/-! The midpoint component of a standard Brownian bridge is an independent
Gaussian coefficient of a deterministic function positive on the interior. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace GLNSpde
open Draft

/-- Covariance of two evaluations of a unit Brownian bridge on `[0,T]`. -/
def bridgeCov (T u v : Time) : ℝ :=
  (min u v : Time) - (u : ℝ) * (v : ℝ) / (T : ℝ)

private theorem bridgeCov_pos {T u v : Time}
    (hu : 0 < u) (huT : u < T) (hv : 0 < v) (hvT : v < T) :
    0 < bridgeCov T u v := by
  have hT : 0 < (T : ℝ) := by exact_mod_cast hu.trans huT
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have huT' : (u : ℝ) < T := by exact_mod_cast huT
  have hvT' : (v : ℝ) < T := by exact_mod_cast hvT
  unfold bridgeCov
  rw [sub_pos, div_lt_iff₀ hT]
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv]
    exact mul_lt_mul_of_pos_left hvT' hu'
  · rw [min_eq_right hvu]
    simpa only [mul_comm (u : ℝ) (v : ℝ)] using mul_lt_mul_of_pos_left huT' hv'

/-- The normalized covariance with an interior bridge value. Its
restriction to the bridge window is zero at the endpoints and positive
throughout the interior. -/
def bridgeMidpointTent (T m : Time) : Path ℝ :=
  ⟨fun u => bridgeCov T (min u T) m / bridgeCov T m m, by
    unfold bridgeCov
    fun_prop⟩

theorem bridgeMidpointTent_pos {T m u : Time}
    (hm : 0 < m) (hmT : m < T) (hu : 0 < u) (huT : u < T) :
    0 < bridgeMidpointTent T m u := by
  change 0 < bridgeCov T (min u T) m / bridgeCov T m m
  rw [min_eq_left huT.le]
  exact div_pos (bridgeCov_pos hu huT hm hmT) (bridgeCov_pos hm hmT hm hmT)

@[simp] theorem bridgeMidpointTent_zero (T m : Time) : bridgeMidpointTent T m 0 = 0 := by
  change bridgeCov T (min 0 T) m / bridgeCov T m m = 0
  simp [bridgeCov]

@[simp] theorem bridgeMidpointTent_terminal {T m : Time}
    (hT : T ≠ 0) (hmT : m ≤ T) : bridgeMidpointTent T m T = 0 := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT
  change bridgeCov T (min T T) m / bridgeCov T m m = 0
  simp [bridgeCov, min_eq_right hmT, hT', mul_div_cancel_left₀]

/-- Remove the normalized midpoint mode from the centered bridge. -/
def bridgeWithoutMidpoint {Ω : Type} (T m : Time) (B : Ω → Path ℝ) (ω : Ω) : Path ℝ :=
  brownianBridgeResidualPath T B ω -
    brownianBridgeResidual T B m ω • bridgeMidpointTent T m

theorem measurable_bridgeWithoutMidpoint {Ω : Type} [MeasurableSpace Ω]
    (T m : Time) {B : Ω → Path ℝ} (hB : Measurable B) :
    Measurable (bridgeWithoutMidpoint T m B) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  have hR := measurable_brownianBridgeResidualPath T hB
  change Measurable (fun ω => brownianBridgeResidualPath T B ω u -
    brownianBridgeResidualPath T B ω m * bridgeMidpointTent T m u)
  exact ((ContinuousMap.measurable_eval u).comp hR).sub
    (((ContinuousMap.measurable_eval m).comp hR).mul measurable_const)

private theorem bridgeMidpoint_isGaussianProcess {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (T m : Time) :
    IsGaussianProcess (Sum.elim (fun u ω => bridgeWithoutMidpoint T m B ω u)
      (fun _ : Unit => brownianBridgeResidual T B m)) P := by
  let Q := brownianBridgeResidual_endpoint_isGaussianProcess hB T
  have hQ : IsGaussianProcess (brownianBridgeResidual T B) P := Q.comp_right Sum.inl
  apply hQ.of_isGaussianProcess
  rintro (u | ⟨⟩)
  · let K : Finset Time := {u, m}
    refine ⟨K, (ContinuousLinearMap.proj (R := ℝ) (⟨u, by simp [K]⟩ : K)) -
      bridgeMidpointTent T m u • (ContinuousLinearMap.proj (R := ℝ)
        (⟨m, by simp [K]⟩ : K)), ?_⟩
    intro ω
    simp only [Sum.elim_inl, bridgeWithoutMidpoint, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Finset.restrict]
    change brownianBridgeResidual T B u ω -
      brownianBridgeResidual T B m ω * bridgeMidpointTent T m u =
      brownianBridgeResidual T B u ω -
        bridgeMidpointTent T m u * brownianBridgeResidual T B m ω
    ring
  · refine ⟨{m}, ContinuousLinearMap.proj (R := ℝ)
      (⟨m, by simp⟩ : ({m} : Finset Time)), ?_⟩
    intro ω
    rfl

private theorem bridgeMidpoint_covariance {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) {T m : Time}
    (hm : 0 < m) (hmT : m < T) (u : Time) :
    cov[(fun ω => bridgeWithoutMidpoint T m B ω u), brownianBridgeResidual T B m; P] = 0 := by
  have hT := (hm.trans hmT).ne'
  let H := brownianBridgeResidual_endpoint_isGaussianProcess hB T
  have hp (v : Time) : MemLp (brownianBridgeResidual T B v) 2 P :=
    (H.hasGaussianLaw_eval (Sum.inl v)).memLp_two
  have hmin : brownianBridgeResidual T B u = brownianBridgeResidual T B (min u T) := by
    funext ω
    simp [brownianBridgeResidual]
  change cov[(fun ω => brownianBridgeResidual T B u ω -
    brownianBridgeResidual T B m ω * bridgeMidpointTent T m u), brownianBridgeResidual T B m; P] = 0
  simp_rw [mul_comm (brownianBridgeResidual T B m _) (bridgeMidpointTent T m u)]
  rw [covariance_fun_sub_left (hp u) ((hp m).const_mul _) (hp m), covariance_const_mul_left]
  nth_rw 1 [hmin]
  rw [brownianBridgeResidual_covariance hB hT (min u T) m (min_le_right u T) hmT.le,
    brownianBridgeResidual_covariance hB hT m m hmT.le hmT.le]
  change bridgeCov T (min u T) m -
    (bridgeCov T (min u T) m / bridgeCov T m m) * bridgeCov T m m = 0
  rw [div_mul_cancel₀ _ (bridgeCov_pos hm hmT hm hmT).ne', sub_self]

/-- The residual path is independent of the removed bridge value, whose
law is diffuse. -/
theorem bridgeWithoutMidpoint_indep_and_diffuse {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) {T m : Time}
    (hm : 0 < m) (hmT : m < T) :
    IndepFun (bridgeWithoutMidpoint T m B) (brownianBridgeResidual T B m) P ∧
      NullSingletonClass (P.map (brownianBridgeResidual T B m)) := by
  let hG := bridgeMidpoint_isGaussianProcess hB T m
  have hraw := hG.indepFun_of_covariance_eq_zero
    (fun u => hG.aemeasurable (Sum.inl u)) (fun i => hG.aemeasurable (Sum.inr i))
    (fun u _ => bridgeMidpoint_covariance hB hm hmT u)
  constructor
  · apply indep_of_indep_of_le_left (hraw.comp measurable_id (measurable_pi_apply ()))
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro u
    rw [MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun p : Time → ℝ => p u) (measurable_pi_apply u) rfl
  · have hY : HasGaussianLaw (brownianBridgeResidual T B m) P := hG.hasGaussianLaw_eval (Sum.inr ())
    rw [hY.map_eq_gaussianReal]
    apply nullSingletonClass_gaussianReal
    have hvar : 0 < Var[brownianBridgeResidual T B m; P] := by
      rw [← covariance_self hY.aemeasurable,
        brownianBridgeResidual_covariance hB (hm.trans hmT).ne' m m hmT.le hmT.le]
      exact bridgeCov_pos hm hmT hm hmT
    exact (Real.toNNReal_pos.mpr hvar).ne'

end GLNSpde
