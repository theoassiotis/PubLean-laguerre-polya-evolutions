module

public import HuaPickrell.AffineProductComparison
public import HuaPickrell.ClosedGapExhaustion
public import HuaPickrell.DyadicKilling
public import HuaPickrell.GridWeightComparison
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Tactic

/-! Strict total positivity by Brownian comparison on closed gap margins. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology

namespace HuaPickrell.ScalarGauge

open ClosedGapExhaustion KilledProductLaw

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem measurable_productSolution (D : BrownianBasis n Ω μ) (c d : ℝ)
    {x : Fin n → ℝ} {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D c d x Z) (t : Time) : Measurable (Z t) :=
  ((ProductScalar.productSolution_adapted D c d hZ t).mono (D.filtration.le t)).measurable

omit [IsProbabilityMeasure μ] in
private theorem setLIntegral_indicator_terminal
    {Z : Ω → Fin n → ℝ} (hZ : Measurable Z) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    {A : Set Ω} (hA : MeasurableSet A) :
    (∫⁻ ω in A, (S.indicator (fun _ => (1 : ℝ≥0∞))) (Z ω) ∂μ) =
      (μ.restrict (Z ⁻¹' S)) A := by
  have he : (fun ω => (S.indicator (fun _ => (1 : ℝ≥0∞))) (Z ω)) =
      (Z ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    by_cases h : Z ω ∈ S <;> simp [h]
  rw [he, lintegral_indicator_const (hZ hS), one_mul,
    Measure.restrict_apply (hZ hS), Measure.restrict_apply hA, inter_comm]

omit [IsProbabilityMeasure μ] in
private theorem setLIntegral_weighted_indicator
    {Z : Ω → Fin n → ℝ} (hZ : Measurable Z)
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) (A : Set Ω) :
    (∫⁻ ω in A, F (Z ω) * (S.indicator (fun _ => (1 : ℝ≥0∞))) (Z ω) ∂μ) =
      (((μ.restrict A).map Z).withDensity F) S := by
  rw [withDensity_apply _ hS, ← lintegral_indicator hS,
    lintegral_map (hF.indicator hS) hZ]
  apply lintegral_congr
  intro ω
  by_cases h : Z ω ∈ S <;> simp [h]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem weighted_closed_survival_le (D : BrownianBasis n Ω μ) (c d : ℝ)
    (x : Fin n → ℝ) (Z G : Time → Ω → Fin n → ℝ)
    (hZ : ProductScalar.IsProductSolution D c d x Z)
    (hG : ProductScalar.IsProductSolution D 1 0 x G)
    (T : Time) (m : ℕ) (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
    (∫⁻ ω in closedSurvival G T (margin n m),
      (comparisonRate n c d T * comparisonWeight c d (G T ω) / comparisonWeight c d x) *
        (S.indicator (fun _ => (1 : ℝ≥0∞))) (G T ω) ∂μ) ≤
      (killedTerminalLaw (μ := μ) Z T) S := by
  let U := margin n m
  let Q := ProductScalar.semigroup n 1 0
  let P := ProductScalar.semigroup n c d
  let r := comparisonRate n c d
  let w := comparisonWeight (n := n) c d
  let f := S.indicator (fun _ : Fin n → ℝ => (1 : ℝ≥0∞))
  let F := fun y => (r T * w y / w x) * f y
  let ν := μ.restrict (Z T ⁻¹' S)
  have hU : IsClosed U := isClosed_margin n m
  have hZ0 := ProductScalar.productSolution_initial D c d hZ
  have hG0 := ProductScalar.productSolution_initial D 1 0 hG
  have hZm := measurable_productSolution D c d hZ
  have hGm := measurable_productSolution D 1 0 hG
  have hZa (t : Time) : Measurable[D.filtration t] (Z t) :=
    (ProductScalar.productSolution_adapted D c d hZ t).measurable
  have hGa (t : Time) : Measurable[D.filtration t] (G t) :=
    (ProductScalar.productSolution_adapted D 1 0 hG t).measurable
  have hZc := ProductScalar.productSolution_continuous D c d hZ
  have hGc := ProductScalar.productSolution_continuous D 1 0 hG
  have hw : Measurable w := comparisonWeight_measurable c d
  have hf : Measurable f := measurable_const.indicator hS
  have hF : Measurable F := ((measurable_const.mul hw).div_const _).mul hf
  by_cases hxU : x ∈ U
  · have hGclose : (⋂ k : ℕ, DyadicKilling.event G U T k) =ᵐ[μ] closedSurvival G T U :=
      DyadicKilling.iInter_event_ae_eq μ G hU T hGc (hG0.mono fun ω he => he.symm ▸ hxU)
    have hlim : Tendsto (fun k => ν (DyadicKilling.event Z U T k)) atTop
        (𝓝 (ν (closedSurvival Z T U))) :=
      DyadicKilling.tendsto_measure_closed_survival ν Z hZm hU T
        (ae_mono Measure.restrict_le_self hZc)
        (ae_mono Measure.restrict_le_self (hZ0.mono fun ω he => he.symm ▸ hxU))
    have hgrid (k : ℕ) :
        (∫⁻ ω in closedSurvival G T U, F (G T ω) ∂μ) ≤ ν (DyadicKilling.event Z U T k) := by
      let l := DyadicKilling.schedule T k
      let : ∀ h, IsSFiniteKernel (Q.kernel h) := fun h =>
        let : IsMarkovKernel (Q.kernel h) := Q.isMarkov h
        inferInstance
      have hq := GridKilling.setLIntegral_grid_initial D Q G hGa
        (ProductScalar.hasTransitionLaw D 1 0 hG) x hG0 hU.measurableSet F hF l
      have hp := GridKilling.setLIntegral_grid_initial D P Z hZa
        (ProductScalar.hasTransitionLaw D c d hZ) x hZ0 hU.measurableSet f hf l
      have hl : l.sum = T := DyadicKilling.sum_schedule T k
      have hQ := GridWeightComparison.lintegral_weighted_grid_le Q.kernel P.kernel
        r (comparisonRate_zero c d) (fun u v => by
          change comparisonRate n c d (u + v) = comparisonRate n c d u * comparisonRate n c d v
          rw [comparisonRate_add, mul_comm]) w hw (comparisonWeight_ne_zero c d) (comparisonWeight_ne_top c d)
        (weighted_productKernel_le c d) hU.measurableSet l x f hf
      rw [hl, measure_univ, one_mul] at hq hp
      change (∫⁻ y, (r l.sum * w y / w x) * f y ∂GridKilling.kernel Q.kernel hU.measurableSet l x) ≤ _ at hQ
      simp only [hl] at hQ
      calc
        _ = ∫⁻ ω in (⋂ k : ℕ, DyadicKilling.event G U T k), F (G T ω) ∂μ := by
          rw [Measure.restrict_congr_set hGclose]
        _ ≤ ∫⁻ ω in DyadicKilling.event G U T k, F (G T ω) ∂μ :=
          lintegral_mono' (Measure.restrict_mono (iInter_subset _ k) le_rfl) le_rfl
        _ = _ := hq
        _ ≤ _ := hQ
        _ = ∫⁻ ω in DyadicKilling.event Z U T k, f (Z T ω) ∂μ := hp.symm
        _ = _ := setLIntegral_indicator_terminal (hZm T) hS
          (DyadicKilling.measurableSet_event Z hZm hU.measurableSet T k)
    calc
      _ ≤ ν (closedSurvival Z T U) := ge_of_tendsto' hlim hgrid
      _ ≤ ν (KilledAlternating.collisionBy n Z T)ᶜ :=
        measure_mono (closedSurvival_subset_survival Z T m)
      _ = _ := by
        unfold ν killedTerminalLaw
        rw [Measure.map_apply (hZm T) hS, Measure.restrict_apply₀' (hZm T hS).nullMeasurableSet,
          Measure.restrict_apply (hZm T hS), inter_comm]
  · have hn : μ (closedSurvival G T U) = 0 := by
      apply measure_mono_null (t := G 0 ⁻¹' U)
      · intro ω hw
        exact hw 0 bot_le
      · have hAE : ∀ᵐ ω ∂μ, G 0 ω ∉ U := by
          filter_upwards [hG0] with ω he
          exact fun h => hxU (he ▸ h)
        change μ {ω | G 0 ω ∈ U} = 0
        simpa only [not_not] using ae_iff.mp hAE
    rw [Measure.restrict_eq_zero.mpr hn, lintegral_zero_measure]
    exact bot_le

/-- The killed affine law dominates the killed Brownian law with the endpoint
gauge. Taking closed dyadic tests with a positive gap keeps terminal contact excluded. -/
theorem weighted_killed_law_le (D : BrownianBasis n Ω μ) (c d : ℝ)
    (x : Fin n → ℝ) (Z G : Time → Ω → Fin n → ℝ)
    (hZ : ProductScalar.IsProductSolution D c d x Z)
    (hG : ProductScalar.IsProductSolution D 1 0 x G) (T : Time) :
    (killedTerminalLaw (μ := μ) G T).withDensity
      (fun y => comparisonRate n c d T * comparisonWeight c d y / comparisonWeight c d x)
      ≤ killedTerminalLaw (μ := μ) Z T := by
  apply Measure.le_iff.mpr
  intro S hS
  let W := fun y : Fin n → ℝ => comparisonRate n c d T * comparisonWeight c d y / comparisonWeight c d x
  have hW : Measurable W := ((measurable_const.mul (comparisonWeight_measurable c d)).div_const _)
  have hGm := measurable_productSolution D 1 0 hG T
  have hGcont := ProductScalar.productSolution_continuous D 1 0 hG
  let η := μ.withDensity (fun ω => W (G T ω) * (S.indicator (fun _ => (1 : ℝ≥0∞))) (G T ω))
  have hE := ae_survival_eq_iUnion G T hGcont
  change (((μ.restrict (KilledAlternating.collisionBy n G T)ᶜ).map (G T)).withDensity W) S ≤ _
  rw [← setLIntegral_weighted_indicator hGm hW hS (KilledAlternating.collisionBy n G T)ᶜ]
  change (∫⁻ ω in (KilledAlternating.collisionBy n G T)ᶜ,
    W (G T ω) * (S.indicator (fun _ => (1 : ℝ≥0∞))) (G T ω) ∂μ) ≤ _
  rw [Measure.restrict_congr_set hE, ← withDensity_apply']
  change η (⋃ m, closedSurvival G T (margin n m)) ≤ _
  rw [(monotone_closedSurvival G T).measure_iUnion]
  apply iSup_le
  intro m
  change η (closedSurvival G T (margin n m)) ≤ _
  unfold η
  rw [withDensity_apply']
  exact weighted_closed_survival_le D c d x Z G hZ hG T m S hS

private theorem continuous_product_determinant (c d : ℝ) (T : Time) (x : Fin n → ℝ) :
    Continuous (fun y => InterlacingDiffusions.determinantKernel (density c d T) x y) := by
  unfold InterlacingDiffusions.determinantKernel
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous ((fun q : ℝ × ℝ => density c d T q.1 q.2) ∘ (fun y : Fin n → ℝ => (x i, y j)))
  exact (continuous_density c d T).comp (continuous_const.prodMk (continuous_apply j))

private theorem continuous_withDensity_order_on_open {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {p q : (Fin n → ℝ) → ℝ≥0∞} (hp : Continuous p) (hq : Continuous q)
    (h : (volume.restrict U).withDensity p ≤ (volume.restrict U).withDensity q)
    {y : Fin n → ℝ} (hy : y ∈ U) : p y ≤ q y := by
  have hAE : p ≤ᵐ[volume.restrict U] q := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hp.measurable
    intro A hA _
    have ht := Measure.le_iff.mp h A hA
    rwa [withDensity_apply _ hA, withDensity_apply _ hA] at ht
  by_contra! hneg
  let V := {z | q z < p z} ∩ U
  have hV : IsOpen V := (isOpen_lt hq hp).inter hU
  have hZ : (volume : Measure (Fin n → ℝ)) V = 0 := by
    have h := ae_iff.mp hAE
    have e : {z | ¬ p z ≤ q z} = {z | q z < p z} := by ext z; exact not_le
    rw [e, Measure.restrict_apply (isOpen_lt hq hp).measurableSet] at h
    exact h
  exact (hV.measure_pos (volume : Measure (Fin n → ℝ)) ⟨y, hneg, hy⟩).ne' hZ

/-- Strict total positivity of the actual affine transition density on the
strict ordered chamber. The positive Gaussian determinant provides the lower bound. -/
theorem affine_karlinMcGregor_pos (c d : ℝ) {t : Time} (ht : 0 < t)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    0 < InterlacingDiffusions.determinantKernel (density c d t) x y := by
  let D := EndpointSemigroup.referenceBasis n
  obtain ⟨Z, hZ⟩ := ProductScalar.exists_productSolution D c d x
  obtain ⟨G, hG⟩ := ProductScalar.exists_productSolution D 1 0 x
  have hcmp := weighted_killed_law_le D c d x Z G hZ hG t
  rw [(killed_affine_terminalLaw D 1 0 x hx G hG ht).2,
    (killed_affine_terminalLaw D c d x hx Z hZ ht).2] at hcmp
  let W := fun y : Fin n → ℝ => comparisonRate n c d t * comparisonWeight c d y / comparisonWeight c d x
  let J := fun y : Fin n → ℝ => (∑ i, primitive c d (Real.arsinh (y i))) -
    (∑ i, primitive c d (Real.arsinh (x i))) - (n : ℝ) * (t : ℝ) * potentialBound c d
  have hJ : Continuous J := by
    have hS : Continuous (fun y : Fin n → ℝ => ∑ i, primitive c d (Real.arsinh (y i))) :=
      continuous_finsetSum _ fun i _ =>
        (continuous_primitive c d).comp (Real.continuous_arsinh.comp (continuous_apply i))
    have hE : J = fun y => (∑ i, primitive c d (Real.arsinh (y i))) -
      (∑ i, primitive c d (Real.arsinh (x i))) - ((n : ℝ) * (t : ℝ) * potentialBound c d) := rfl
    rw [hE]
    exact (hS.sub continuous_const).sub continuous_const
  have hE : W = fun y => ENNReal.ofReal (Real.exp (J y)) := funext (comparisonFactor_eq c d t x)
  have hW : Measurable W := hE.symm ▸ (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hJ)).measurable
  have hGB := continuous_product_determinant 1 0 t x
  have hG : Continuous (fun y => ENNReal.ofReal (InterlacingDiffusions.determinantKernel (density 1 0 t) x y)) :=
    ENNReal.continuous_ofReal.comp hGB
  have hZ : Continuous (fun y => ENNReal.ofReal (InterlacingDiffusions.determinantKernel (density c d t) x y)) :=
    ENNReal.continuous_ofReal.comp (continuous_product_determinant c d t x)
  change (((volume.restrict {y | StrictMono y}).withDensity (fun y => ENNReal.ofReal
    (InterlacingDiffusions.determinantKernel (density 1 0 t) x y))).withDensity W) ≤ _ at hcmp
  rw [← withDensity_mul _ hG.measurable hW] at hcmp
  have hleft : Continuous (fun y => ENNReal.ofReal
      (InterlacingDiffusions.determinantKernel (density 1 0 t) x y) * W y) := by
    have he : (fun y => ENNReal.ofReal (InterlacingDiffusions.determinantKernel (density 1 0 t) x y) * W y) =
      (fun y => ENNReal.ofReal (Real.exp (J y) * InterlacingDiffusions.determinantKernel (density 1 0 t) x y)) := by
      funext y
      rw [congrFun hE y, mul_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [he]
    exact ENNReal.continuous_ofReal.comp ((Real.continuous_exp.comp hJ).mul hGB)
  have hle := continuous_withDensity_order_on_open (isOpen_strictRows n) hleft hZ hcmp hy
  have hp : 0 < ENNReal.ofReal (InterlacingDiffusions.determinantKernel (density 1 0 t) x y) :=
    ENNReal.ofReal_pos.mpr (baseline_determinant_pos ht x y hx hy)
  have hw : 0 < W y := by
    change 0 < comparisonRate n c d t * comparisonWeight c d y / comparisonWeight c d x
    rw [comparisonFactor_eq]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  exact ENNReal.ofReal_pos.mp ((ENNReal.mul_pos hp.ne' hw.ne').trans_le hle)

end HuaPickrell.ScalarGauge
