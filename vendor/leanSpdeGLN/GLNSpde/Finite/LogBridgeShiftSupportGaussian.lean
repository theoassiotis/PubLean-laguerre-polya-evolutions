module

public import GLNSpde.Finite.LogBridgeMidpoint
public import Mathlib.MeasureTheory.Measure.Prod

/-! A finite covariance-mode shift preserves the null sets of the
centered Brownian bridge. Each mode uses only one scalar Gaussian shift. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace GLNSpde
open Draft

/-- The covariance of the clipped bridge with its value at (m), as a
continuous path in the first argument. -/
def bridgeCovariancePath (T m : Time) : Path ℝ :=
  ⟨fun t => bridgeCov T (min t T) m, by unfold bridgeCov; fun_prop⟩

theorem bridgeCovariancePath_eq_smul_tent {T m : Time} (hm : 0 < m) (hmT : m < T) :
    bridgeCovariancePath T m = bridgeCov T m m • bridgeMidpointTent T m := by
  have hT : 0 < (T : ℝ) := (hm.trans hmT : _)
  have hM : 0 < (m : ℝ) := hm
  have hmT' : (m : ℝ) < (T : ℝ) := hmT
  have hC : 0 < bridgeCov T m m := by
    simp only [bridgeCov, min_self, sub_pos]
    exact (div_lt_iff₀ hT).mpr (mul_lt_mul_of_pos_left hmT' hM)
  ext t
  change bridgeCov T (min t T) m = bridgeCov T m m *
    (bridgeCov T (min t T) m / bridgeCov T m m)
  rw [mul_comm (bridgeCov T m m), div_mul_cancel₀ _ hC.ne']

private theorem measurable_bridgeAdd (q : Path ℝ) :
    Measurable (fun p : Path ℝ => p + q) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval t).add measurable_const

private theorem map_bridgeAdd_add (ν : Measure (Path ℝ)) (p q : Path ℝ) :
    (ν.map (· + p)).map (· + q) = ν.map (· + (p + q)) := by
  rw [Measure.map_map (measurable_bridgeAdd q) (measurable_bridgeAdd p)]
  congr 1
  ext x t
  simp [add_assoc]

/-- A translation in the direction of the bridge's normalized covariance
with a single interior evaluation is absolutely continuous with respect to
the original bridge law. -/
theorem brownianBridgeResidual_map_tentShift_ac {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B)
    {T m : Time} (hm : 0 < m) (hmT : m < T) (c : ℝ) :
    let ν := P.map (brownianBridgeResidualPath T B)
    ν.map (fun q => q + c • bridgeMidpointTent T m) ≪ ν := by
  dsimp only
  let Y := brownianBridgeResidual T B m
  let R := bridgeWithoutMidpoint T m B
  let e := bridgeMidpointTent T m
  let S : Path ℝ × ℝ → Path ℝ := fun z => z.1 + z.2 • e
  have hRm : Measurable R := measurable_bridgeWithoutMidpoint T m hBm
  have hYm : Measurable Y := (ContinuousMap.measurable_eval m).comp
    (measurable_brownianBridgeResidualPath T hBm)
  have hS : Measurable S := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((ContinuousMap.measurable_eval t).comp measurable_fst).add
      (measurable_snd.mul measurable_const)
  have hunshift : S ∘ (fun ω => (R ω, Y ω)) = brownianBridgeResidualPath T B := by
    funext ω
    change brownianBridgeResidualPath T B ω - Y ω • e + Y ω • e = _
    exact sub_add_cancel _ _
  have hshift : S ∘ (fun ω => (R ω, Y ω + c)) =
      (fun q : Path ℝ => q + c • e) ∘ brownianBridgeResidualPath T B := by
    funext ω
    change (brownianBridgeResidualPath T B ω - Y ω • e) + (Y ω + c) • e =
      brownianBridgeResidualPath T B ω + c • e
    rw [add_smul, ← add_assoc, sub_add_cancel]
  have hyG : HasGaussianLaw Y P :=
    (brownianBridgeResidual_endpoint_isGaussianProcess hB T).hasGaussianLaw_eval (Sum.inl m)
  have hv : (Var[Y; P]).toNNReal ≠ 0 := by
    apply (Real.toNNReal_pos.mpr ?_).ne'
    have hTc : 0 < (T : ℝ) := (hm.trans hmT : _)
    have hmc : 0 < (m : ℝ) := hm
    have hmTc : (m : ℝ) < (T : ℝ) := hmT
    rw [← covariance_self hyG.aemeasurable]
    change 0 < cov[brownianBridgeResidual T B m, brownianBridgeResidual T B m; P]
    rw [brownianBridgeResidual_covariance hB (hm.trans hmT).ne' m m hmT.le hmT.le]
    simp only [min_self, sub_pos]
    exact (div_lt_iff₀ hTc).mpr (mul_lt_mul_of_pos_left hmTc hmc)
  have hyAC : P.map (fun ω => Y ω + c) ≪ P.map Y := by
    change P.map ((· + c) ∘ Y) ≪ P.map Y
    rw [← Measure.map_map (measurable_add_const c) hYm, hyG.map_eq_gaussianReal,
      gaussianReal_map_add_const]
    exact (gaussianReal_absolutelyContinuous _ hv).trans (gaussianReal_absolutelyContinuous' _ hv)
  have hInd := (bridgeWithoutMidpoint_indep_and_diffuse hB hm hmT).1
  have hycm : Measurable (fun ω => Y ω + c) := hYm.add measurable_const
  have hJ := hInd.map_prod_eq_prod_map_map hRm.aemeasurable hYm.aemeasurable
  have hJc := (hInd.comp measurable_id (measurable_add_const c)).map_prod_eq_prod_map_map
    hRm.aemeasurable hycm.aemeasurable
  have hAC : P.map (fun ω => (R ω, Y ω + c)) ≪ P.map (fun ω => (R ω, Y ω)) := by
    rw [hJc, hJ]
    exact (Measure.AbsolutelyContinuous.refl _).prod hyAC
  have hmapped := hAC.map hS
  rw [Measure.map_map hS (hRm.prodMk hycm), Measure.map_map hS (hRm.prodMk hYm),
    hunshift, hshift, ← Measure.map_map (measurable_bridgeAdd _)
      (measurable_brownianBridgeResidualPath T hBm)] at hmapped
  exact hmapped

/-- Each scalar covariance path may be used as a deterministic shift,
including the two zero modes at the endpoints. -/
theorem brownianBridgeResidual_map_covarianceShift_ac {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B)
    {T m : Time} (hT : 0 < T) (hmT : m ≤ T) (c : ℝ) :
    let ν := P.map (brownianBridgeResidualPath T B)
    ν.map (fun q => q + c • bridgeCovariancePath T m) ≪ ν := by
  by_cases hm : m = 0
  · have he : bridgeCovariancePath T 0 = 0 := by
      ext t
      change bridgeCov T (min t T) 0 = 0
      simp [bridgeCov]
    simp [hm, he, Measure.AbsolutelyContinuous.rfl]
  by_cases hmT' : m = T
  · have hTc : (T : ℝ) ≠ 0 := (show 0 < (T : ℝ) from hT).ne'
    have he : bridgeCovariancePath T T = 0 := by
      ext t
      change bridgeCov T (min t T) T = 0
      simp [bridgeCov, hTc]
    simp [hmT', he, Measure.AbsolutelyContinuous.rfl]
  · rw [bridgeCovariancePath_eq_smul_tent (bot_lt_iff_ne_bot.mpr hm) (lt_of_le_of_ne hmT hmT'),
      smul_smul]
    exact brownianBridgeResidual_map_tentShift_ac hB hBm
      (bot_lt_iff_ne_bot.mpr hm) (lt_of_le_of_ne hmT hmT') _

/-- A finite sum of covariance paths gives the same absolute continuity. -/
theorem brownianBridgeResidual_map_sumCovarianceShift_ac {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B)
    {T : Time} (hT : 0 < T) {ι : Type} (s : Finset ι)
    (m : ι → Time) (c : ι → ℝ) (hm : ∀ i ∈ s, m i ≤ T) :
    let ν := P.map (brownianBridgeResidualPath T B)
    ν.map (fun q => q + ∑ i ∈ s, c i • bridgeCovariancePath T (m i)) ≪ ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.AbsolutelyContinuous.rfl]
  | @insert i s hi ih =>
    have h1 := brownianBridgeResidual_map_covarianceShift_ac hB hBm hT
      (hm i (Finset.mem_insert_self _ _)) (c i)
    have h2 := ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))
    dsimp only at h1 h2 ⊢
    rw [Finset.sum_insert hi, ← map_bridgeAdd_add]
    exact (h1.map (measurable_bridgeAdd _)).trans h2

end GLNSpde
