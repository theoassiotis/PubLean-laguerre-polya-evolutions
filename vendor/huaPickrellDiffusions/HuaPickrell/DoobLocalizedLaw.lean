module

public import HuaPickrell.EulerGaugeHistoryLaw
public import HuaPickrell.VectorGaugeChainComparison
public import HuaPickrell.DoobCutoffExhaustion
public import HuaPickrell.KilledDoobLaw
public import HuaPickrell.ScalarGaugeVectorBaseline
import Mathlib.Tactic

/-! Localized history law of the interacting SDE from the common Brownian gauge. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace HuaPickrell.DoobLocalizedLaw

open LaguerreGeneral.Internal EulerPathTests EulerGaugeHistoryLaw VectorEulerGaugeLimit
open DoobCutoffExhaustion DoobGaugePathRatio DoobGaugeCutoff VectorGaugeChainComparison
open ScalarGauge.VectorBaseline

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Apply the genuine vector gauge limit to the exact recorded history law. -/
theorem terminal_history_gradient (D : BrownianBasis n Ω μ) (F : (Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 F) {C₁ C₂ : ℝ} (h₁ : ∀ z, ‖fderiv ℝ F z‖ ≤ C₁)
    (h₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ C₂)
    {L : ℝ≥0} (hL : LipschitzWith L (gradientDrift F)) (x : Fin n → ℝ)
    (X : Time → Ω → Fin n → ℝ)
    (hX : IsAmbientAdditiveSolution D (fun i z => gradientDrift F z i) x X)
    (T : Time) (hT : 0 < T) (ε R a : ℝ) (f : (Fin n → ℝ) →ᵇ ℝ) :
    Integrable (pathPayoff ε R a f X T) μ ∧
      Integrable (fun ω => gaugeWeight F x (fun t => reference D x t ω) T *
        pathPayoff ε R a f (reference D x) T ω) μ ∧
      (∫ ω, pathPayoff ε R a f X T ω ∂μ) =
        ∫ ω, gaugeWeight F x (fun t => reference D x t ω) T *
          pathPayoff ε R a f (reference D x) T ω ∂μ := by
  let A₁ : ℝ≥0 := ⟨max C₁ 0, le_max_right _ _⟩
  let A₂ : ℝ≥0 := ⟨max C₂ 0, le_max_right _ _⟩
  have hA₁ (z : Fin n → ℝ) (i : Fin n) : ‖vectorPartial F i z‖ ≤ (A₁ : ℝ) :=
    (norm_vectorPartial_le F z i).trans ((h₁ z).trans (le_max_left _ _))
  have hA₂ (z : Fin n → ℝ) (i j : Fin n) : ‖vectorSecondPartial F i j z‖ ≤ (A₂ : ℝ) :=
    (norm_vectorSecondPartial_le F z i j).trans ((h₂ z).trans (le_max_left _ _))
  have hB (z : Fin n → ℝ) (i : Fin n) : |gradientDrift F z i| ≤ 2 * C₁ :=
    (abs_gradientDrift_le F z i).trans (mul_le_mul_of_nonneg_left (h₁ z) (by norm_num))
  exact terminal_history_gauge_expectation D _ hL hB x (reference D x) X (reference_solution D x)
    hX T hT ε R a f _ (chainLikelihood_tendsto_gaugeWeight D F x T hF A₁ A₂ hA₁ hA₂)

private noncomputable def physicalTest (f : (Fin n → ℝ) →ᵇ ℝ) : (Fin n → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => f (fun i => Real.sinh (y i)))
    (f.continuous.comp (continuous_pi fun i => Real.continuous_sinh.comp (continuous_apply i)))
    ‖f‖ (fun _ => f.norm_coe_le_norm _)

private theorem physicalTest_arsinh (f : (Fin n → ℝ) →ᵇ ℝ) (z : Fin n → ℝ) :
    physicalTest f (fun i => Real.arsinh (z i)) = f z := by
  change f (fun i => Real.sinh (Real.arsinh (z i))) = f z
  congr 1
  funext i
  exact Real.sinh_arsinh _

private theorem terminalFactor_arsinh (s : ℂ) (x y : Fin n → ℝ) (T : Time) :
    terminalFactor s (fun i => Real.arsinh (x i)) T (fun i => Real.arsinh (y i)) =
      KilledDoobLaw.terminalFactor s x T y := by
  unfold terminalFactor KilledDoobLaw.terminalFactor DoobGenerator.sinhVandermonde
  simp only [Real.sinh_arsinh]
  ring

/-- A bounded terminal multiplier equal to the Vandermonde weight where the
chosen history cutoff is supported. -/
private theorem exists_bounded_terminal_test (s : ℂ) (u : Fin n → ℝ) (T : Time)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (f : (Fin n → ℝ) →ᵇ ℝ) :
    ∃ g : (Fin n → ℝ) →ᵇ ℝ, EqOn g (fun y => terminalFactor s u T y * f y) K := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_terminalFactor s u T).continuousOn
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  let H := fun y => max (-M) (min M (terminalFactor s u T y))
  have hHi (y : Fin n → ℝ) : |H y| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le ((neg_nonpos.mpr hM).trans hM) (min_le_left _ _)⟩
  have hH : Continuous H :=
    continuous_const.max (continuous_const.min (continuous_terminalFactor s u T))
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun y => H y * f y)
    (hH.mul f.continuous) (M * ‖f‖) (fun y => ?_), fun y hy => ?_⟩
  · rw [norm_mul, Real.norm_eq_abs (H y)]
    exact mul_le_mul (hHi y) (f.norm_coe_le_norm y) (norm_nonneg _) hM
  · have hBound : |terminalFactor s u T y| ≤ M :=
      (show |terminalFactor s u T y| ≤ C by
        simpa only [Real.norm_eq_abs] using hC y hy).trans (le_max_left C 0)
    have h := abs_le.mp hBound
    change H y * f y = _
    unfold H
    rw [min_eq_right h.2, max_eq_right h.1]

private theorem gradient_coordinate_lipschitz (F : (Fin n → ℝ) → ℝ) {L : ℝ≥0}
    (hL : LipschitzWith L (gradientDrift F)) (i : Fin n) :
    ∃ C : ℝ≥0, LipschitzWith C (fun y => gradientDrift F y i) :=
  ⟨_, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).lipschitzWith.comp hL⟩

set_option maxHeartbeats 800000 in
/-- On each compact strict history cutoff, the original interacting diffusion
and the Vandermonde-reweighted product diffusion give equal physical endpoint tests. -/
theorem localized_physical_tests
    (s : ℂ) (D : BrownianBasis n Ω μ) (x : Chamber n)
    (X : Time → Ω → Chamber n) (hX : IsStrongHPPath s D x X) (hx : Strict x)
    (Z : Time → Ω → Fin n → ℝ)
    (hZ : ProductScalar.IsProductSolution D (ScalarGauge.primalSlope s n) (ScalarGauge.primalIntercept s) x.val Z)
    (T : Time) (hT : 0 < T) (k : ℕ) (f : (Fin n → ℝ) →ᵇ ℝ) :
    Integrable (fun ω => cutoff k (fun t i => Real.arsinh ((X t ω).val i)) T * f (X T ω).val) μ ∧
      Integrable (fun ω => cutoff k (fun t i => Real.arsinh (Z t ω i)) T * f (Z T ω)) μ ∧
      (∫ ω, cutoff k (fun t i => Real.arsinh ((X t ω).val i)) T * f (X T ω).val ∂μ) =
        ∫ ω, cutoff k (fun t i => Real.arsinh (Z t ω i)) T *
          KilledDoobLaw.terminalFactor s x.val T (Z T ω) * f (Z T ω) ∂μ := by
  let ε := cutoffGap k
  let R := cutoffRadius k
  let K : Set (Fin n → ℝ) := {z | rowRegion ε R z}
  let uCh := arsinhChamber x
  let u := uCh.val
  let Y := fun t ω => arsinhChamber (X t ω)
  let A := fun t ω i => Real.arsinh (Z t ω i)
  let W := reference D u
  let fA := physicalTest f
  have hε : 0 < ε := cutoffGap_pos k
  have hK : IsCompact K := isCompact_rowRegion ε R
  obtain ⟨G, V, C₁, C₂, L, hG, _, hVo, hKV, hVs, hEq, hC₁, hC₂, hL⟩ :=
    exists_cutoff s K hK (fun _ hz => rowRegion_strict hε hz)
  have hGC : ContDiff ℝ 2 G := (contDiff_infty.mp hG) 2
  have hFL : ContDiff ℝ 2 (F0 s : (Fin n → ℝ) → ℝ) := (contDiff_infty.mp (contDiff_F0 s)) 2
  have hY : IsAdditiveHPSolution s D uCh Y := isAdditiveHPSolution_arsinh D hX.1
  have hYs : ∀ᵐ ω ∂μ, ∀ t, Strict (Y t ω) := by
    filter_upwards [hX.1.1.initial, hX.2.1] with ω hi hs
    intro t
    by_cases ht : t = 0
    · subst t
      exact Real.arsinh_strictMono.comp (hi.symm ▸ hx)
    · exact Real.arsinh_strictMono.comp (hs t (pos_of_ne_zero ht))
  have hbG (i : Fin n) : ∃ C : ℝ≥0, ∀ z, ‖gradientDrift G z i‖ ≤ (C : ℝ) := by
    refine ⟨⟨max (2 * C₁) 0, le_max_right _ _⟩, fun z => ?_⟩
    rw [Real.norm_eq_abs]
    exact (abs_gradientDrift_le G z i).trans
      ((mul_le_mul_of_nonneg_left (hC₁ z) (by norm_num)).trans (le_max_left _ _))
  obtain ⟨Y', hY'⟩ := exists_ambientAdditiveSolution D (fun i z => gradientDrift G z i) u
    (gradient_coordinate_lipschitz G hL) hbG
  have hLoc := DoobPathLocalization.localized_history_test_ae_eq s D uCh Y hY hYs
    (fun i z => gradientDrift G z i) (gradient_coordinate_lipschitz G hL) Y' hY' hε hε
    (fun z hz i => localized_drift_eq s hVo hVs hEq (hKV hz) i) fA T
  have hBase : gradientDrift (F0 s : (Fin n → ℝ) → ℝ) = baselineDrift s := by
    funext z i
    exact (baselineDrift_eq_two_gradient s z i).symm
  have hAL : LipschitzWith ⟨coefficientBound s n, coefficientBound_nonneg s n⟩
      (gradientDrift (F0 s : (Fin n → ℝ) → ℝ)) := hBase ▸ lipschitz_baselineDrift s
  have hA : IsAmbientAdditiveSolution D (fun i z => gradientDrift (F0 s) z i) u A := by
    rw [hBase]
    exact ambient_product_arsinh D _ _ x.val Z hZ
  obtain ⟨g, hg⟩ := exists_bounded_terminal_test s u T hK fA
  have hyLaw := terminal_history_gradient D G hGC hC₁ hC₂ hL u Y' hY' T hT ε R ε fA
  have haLaw := terminal_history_gradient D (F0 s) hFL (norm_fderiv_F0_le s)
    (norm_fderiv_fderiv_F0_le s) hAL u A hA T hT ε R ε g
  have hAintegrable := (terminal_history_gradient D (F0 s) hFL (norm_fderiv_F0_le s)
    (norm_fderiv_fderiv_F0_le s) hAL u A hA T hT ε R ε fA).1
  have hLoc' : (fun ω => cutoff k (fun t i => Real.arsinh ((X t ω).val i)) T * f (X T ω).val)
      =ᵐ[μ] pathPayoff ε R ε fA Y' T := by
    filter_upwards [hLoc] with ω hω
    change cutoff k (fun t => (Y t ω).val) T * f (X T ω).val = _
    rw [← physicalTest_arsinh f (X T ω).val]
    exact hω
  have hBaseTest : (fun ω => cutoff k (fun t i => Real.arsinh (Z t ω i)) T * f (Z T ω))
      =ᵐ[μ] pathPayoff ε R ε fA A T := by
    exact Eventually.of_forall fun ω => by
      change _ = cutoff k (fun t => A t ω) T * physicalTest f (fun i => Real.arsinh (Z T ω i))
      rw [physicalTest_arsinh]
  refine ⟨hyLaw.1.congr hLoc'.symm, hAintegrable.congr hBaseTest.symm, ?_⟩
  calc
    _ = ∫ ω, pathPayoff ε R ε fA Y' T ω ∂μ := integral_congr_ae hLoc'
    _ = ∫ ω, gaugeWeight G u (fun t => W t ω) T * pathPayoff ε R ε fA W T ω ∂μ :=
      hyLaw.2.2
    _ = ∫ ω, gaugeWeight (F0 s) u (fun t => W t ω) T * pathPayoff ε R ε g W T ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [(reference_solution D u).continuous, (reference_solution D u).initial]
        with ω hc h0
      let χ := cutoff k (fun t => W t ω) T
      change gaugeWeight G u (fun t => W t ω) T * (χ * fA (W T ω)) =
        gaugeWeight (F0 s) u (fun t => W t ω) T * (χ * g (W T ω))
      by_cases hχ : χ = 0
      · simp [hχ]
      have hIn := DoobPathLocalization.contained_of_cutoff_ne_zero hε (fun t => W t ω) hc T hχ
      rw [gaugeWeight_eq_mul_terminalFactor s hVo hVs hEq u (fun t => W t ω) hc h0 T
        (fun t ht => hKV (hIn t ht)), hg (hIn T le_rfl)]
      ring
    _ = ∫ ω, pathPayoff ε R ε g A T ω ∂μ := haLaw.2.2.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hA.continuous] with ω hc
      let χ := cutoff k (fun t => A t ω) T
      change χ * g (A T ω) = χ * KilledDoobLaw.terminalFactor s x.val T (Z T ω) * f (Z T ω)
      by_cases hχ : χ = 0
      · simp [hχ]
      have hIn := DoobPathLocalization.contained_of_cutoff_ne_zero hε (fun t => A t ω) hc T hχ
      rw [hg (hIn T le_rfl)]
      change χ * (terminalFactor s (fun i => Real.arsinh (x.val i)) T
        (fun i => Real.arsinh (Z T ω i)) * physicalTest f (fun i => Real.arsinh (Z T ω i))) = _
      rw [terminalFactor_arsinh, physicalTest_arsinh]
      ring

end HuaPickrell.DoobLocalizedLaw
