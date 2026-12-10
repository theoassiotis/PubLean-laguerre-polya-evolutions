module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianSchauderWindow
public import InterlacingDiffusions.Analysis.ScalarDiffusionStopped
public import LaguerreEvolution.Internal.CountableStoppingApproximation

/-! Reverse absolute continuity of the actual compact-killed Brownian terminal law. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

attribute [local instance] gaussianSequenceMeasure_probability

private theorem gaussianSchauder_endpoint_map (T : ℝ≥0) (x : ℝ) :
    Measure.map (fun ω => x + Real.sqrt T * gaussianCoordinate 0 ω) gaussianSequenceMeasure =
      gaussianReal x T := by
  have hm (c : ℝ) : Measurable (fun y : ℝ => c * y) := measurable_const.mul measurable_id
  have ha : Measurable (fun y : ℝ => y + x) := measurable_id.add measurable_const
  have h : (fun ω => x + Real.sqrt T * gaussianCoordinate 0 ω) =
      (fun y => y + x) ∘ ((fun y => Real.sqrt T * y) ∘ gaussianCoordinate 0) := by
    funext ω
    exact add_comm _ _
  rw [h, ← Measure.map_map ha ((hm _).comp (measurable_gaussianCoordinate 0)),
    ← Measure.map_map (hm _) (measurable_gaussianCoordinate 0),
    (gaussianCoordinate_hasLaw 0).map_eq, gaussianReal_map_const_mul, gaussianReal_map_add_const]
  congr 1
  · ring
  · rw [mul_one]
    apply NNReal.coe_injective
    exact Real.sq_sqrt T.coe_nonneg

private def windowEvent (l u x δ : ℝ) (T : ℝ≥0) (D : Set ℝ) : Set (ℝ≥0 → ℝ) :=
  {w | x + w T ∈ D ∧ ∀ n j : ℕ, x + w ((j : ℝ≥0) / ((n : ℝ≥0) + 1)) ∈
    Icc (l + δ / 2) (u - δ / 2)}

private theorem windowEvent_measurable (l u x δ : ℝ) (T : ℝ≥0) {D : Set ℝ}
    (hD : MeasurableSet D) : MeasurableSet (windowEvent l u x δ T D) := by
  have hm (r : ℝ≥0) : Measurable (fun w : ℝ≥0 → ℝ => x + w r) :=
    measurable_const.add (measurable_pi_apply r)
  simp only [windowEvent, ofPred_and, ofPred_forall]
  exact (hm T hD).inter (MeasurableSet.iInter fun _ => .iInter fun _ => hm _ measurableSet_Icc)

private theorem windowEvent_gaussian_pos {l u x δ : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Icc (l + δ) (u - δ)) {T : ℝ≥0} (hT : 0 < T)
    {D : Set ℝ} (hD : MeasurableSet D) (hsub : D ⊆ Icc (l + δ) (u - δ)) (hDpos : 0 < volume D) :
    0 < Measure.map (fun ω r => scaledGaussianSchauder T (min r T) ω)
      gaussianSequenceMeasure (windowEvent l u x δ T D) := by
  have hTR : 0 < (T : ℝ) := hT
  let c := Real.sqrt T
  have hc : 0 < c := Real.sqrt_pos.mpr hTR
  let ε := (δ / 2) / c
  have hε : 0 < ε := div_pos (by positivity) hc
  obtain ⟨S,hSm,hS,hSmall,hIndep⟩ := exists_gaussianSchauderBridge_small_event ε hε
  let A := (fun z => x + c * z) ⁻¹' D
  have hA : MeasurableSet A := (measurable_const.add (measurable_const.mul measurable_id)) hD
  have hEnd (ω : GaussianSequenceSample) :
      scaledGaussianSchauder T T ω = c * gaussianCoordinate 0 ω := by
    change Real.sqrt T * gaussianSchauderSeries ((T : ℝ) / T) ω = _
    rw [div_self hTR.ne', gaussianSchauderSeries_one]
  have hCoord : 0 < gaussianSequenceMeasure (gaussianCoordinate 0 ⁻¹' A) := by
    apply pos_iff_ne_zero.mpr
    intro hz
    have hm : Measurable (fun ω => x + c * gaussianCoordinate 0 ω) :=
      measurable_const.add ((measurable_gaussianCoordinate 0).const_mul _)
    have hz' := gaussianSchauder_endpoint_map T x
    change gaussianSequenceMeasure ((fun ω => x + c * gaussianCoordinate 0 ω) ⁻¹' D) = 0 at hz
    rw [← Measure.map_apply hm hD] at hz
    rw [hz'] at hz
    exact hDpos.ne' ((gaussianReal_absolutelyContinuous' x hT.ne') hz)
  have hAB : 0 < gaussianSequenceMeasure (gaussianCoordinate 0 ⁻¹' A ∩ S) := by
    rw [hIndep A hA]
    exact ENNReal.mul_pos hCoord.ne' hS.ne'
  rw [Measure.map_apply (Measurable.of_eval fun r => measurable_scaledGaussianSchauder T (min r T))
    (windowEvent_measurable l u x δ T hD)]
  refine hAB.trans_le (measure_mono ?_)
  intro ω hω
  have hEndD : x + c * gaussianCoordinate 0 ω ∈ D := hω.1
  have hy := hsub hEndD
  refine ⟨?_, fun n j => ?_⟩
  · simpa only [min_self, hEnd] using hEndD
  · let q := min ((j : ℝ≥0) / ((n : ℝ≥0) + 1)) T
    let v := (q : ℝ) / T
    have hv₁ : 0 ≤ v := div_nonneg q.coe_nonneg hTR.le
    have hv₂ : v ≤ 1 := (div_le_one hTR).mpr (min_le_right _ _)
    let g := gaussianCoordinate 0 ω
    let y := (1 - v) * x + v * (x + c * g)
    have hY₁ : l + δ ≤ y := by
      dsimp [y]
      nlinarith [mul_nonneg (sub_nonneg.mpr hv₂) (sub_nonneg.mpr hx.1),
        mul_nonneg hv₁ (sub_nonneg.mpr hy.1)]
    have hY₂ : y ≤ u - δ := by
      dsimp [y]
      nlinarith [mul_nonneg (sub_nonneg.mpr hv₂) (sub_nonneg.mpr hx.2),
        mul_nonneg hv₁ (sub_nonneg.mpr hy.2)]
    let e := c * (gaussianSchauderSeries v ω - v * g)
    have hE : |e| < δ/2 := by
      have hs := hSmall ω hω.2 v
      rw [Real.norm_eq_abs] at hs
      change |c * (gaussianSchauderSeries v ω - v * g)| < δ / 2
      rw [abs_mul,abs_of_pos hc]
      exact (mul_lt_mul_of_pos_left hs hc).trans_le (by
        rw [show c * ε = δ / 2 by dsimp [ε]; field_simp])
    have heq : x + scaledGaussianSchauder T q ω = y + e := by
      change x + c * gaussianSchauderSeries v ω =
        (1 - v) * x + v * (x + c * g) + c * (gaussianSchauderSeries v ω - v * g)
      ring
    change x + scaledGaussianSchauder T q ω ∈ Icc (l + δ / 2) (u - δ / 2)
    rw [heq]
    exact ⟨by linarith [(abs_lt.mp hE).1], by linarith [(abs_lt.mp hE).2]⟩

private theorem windowEvent_brownian_survives {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (hc : Continuous (fun r => B r ω)) {l u x δ : ℝ} (hδ : 0 < δ)
    {V T : ℝ≥0} (hTV : T < V) {D : Set ℝ}
    (hω : (fun r => B (min r T) ω) ∈ windowEvent l u x δ T D) :
    x + B T ω ∈ D ∧ T < scalarInteriorExit (fun r ω => x + B r ω) l u V ω := by
  constructor
  · simpa only [min_self] using hω.1
  · have hTrace (r : ℝ≥0) (hr : r ≤ T) :
        x + B r ω ∈ Icc (l + δ / 2) (u - δ / 2) := by
      have hCont : Continuous (fun q : ℝ≥0 => x + B (min q T) ω) :=
        continuous_const.add (hc.comp (continuous_id.min continuous_const))
      have ht := (hCont.tendsto r).comp (upwardTimeGrid_tendsto r)
      rw [min_eq_left hr] at ht
      apply isClosed_Icc.mem_of_tendsto ht
      exact Eventually.of_forall fun n => hω.2 n (Nat.ceil (((n : ℝ≥0) + 1) * r))
    by_contra! hn
    let X := fun r ω => x + B r ω
    let τ := scalarInteriorExit X l u V ω
    have hhit := boundedClosedExitTime_touch (scalarInteriorSensor X l u) V ω
      (scalarInteriorSensor_continuous X l u ω (continuous_const.add hc)) (hn.trans_lt hTV)
    have hz := hTrace τ hn
    change min ((x + B τ ω) - l) (u - (x + B τ ω)) ≤ 0 at hhit
    exact (lt_min (by linarith [hz.1]) (by linarith [hz.2])).not_ge hhit

/-- The actual terminal law of a standard Brownian motion started at `x`,
observed strictly before the compact exit and the deterministic cap. -/
def brownianCompactKilledLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (l u x : ℝ) (V T : ℝ≥0) : Measure ℝ :=
  Measure.map (fun ω => x + B T ω)
    (P.restrict {ω | T < scalarInteriorExit (fun r ω => x + B r ω) l u V ω})

private theorem brownianCompactKilledLaw_pos_strip
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    {l u x δ : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc (l + δ) (u - δ))
    {V T : ℝ≥0} (hT : 0 < T) (hTV : T < V) {D : Set ℝ} (hD : MeasurableSet D)
    (hsub : D ⊆ Icc (l + δ) (u - δ)) (hDpos : 0 < volume D) :
    0 < brownianCompactKilledLaw P B l u x V T D := by
  let G := windowEvent l u x δ T D
  have hG := windowEvent_measurable l u x δ T hD
  have hp := windowEvent_gaussian_pos hδ hx hT hD hsub hDpos
  have he := brownianWindow_eq_scaledGaussianSchauder hB.toIsPreBrownianReal hBm T hT
  rw [← he, Measure.map_apply (Measurable.of_eval fun r => hBm (min r T)) hG] at hp
  have hm : Measurable (fun ω => x + B T ω) := (hBm T).const_add x
  rw [brownianCompactKilledLaw, Measure.map_apply hm hD, Measure.restrict_apply (hm hD)]
  refine hp.trans_le (measure_mono_ae ?_)
  filter_upwards [hB.cont] with ω hc hω
  exact windowEvent_brownian_survives B ω hc hδ hTV hω

/-- Every positive-Lebesgue-measure part of the interior has positive mass
in the actual standard Brownian law killed on the compact interval. -/
theorem volume_restrict_absolutelyContinuous_brownianCompactKilledLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    {l u x : ℝ} (hx : x ∈ Ioo l u) {V T : ℝ≥0} (hT : 0 < T) (hTV : T < V) :
    volume.restrict (Ioo l u) ≪ brownianCompactKilledLaw P B l u x V T := by
  apply Measure.AbsolutelyContinuous.mk
  intro D hD hNull
  let c := min (x - l) (u - x)
  have hc : 0 < c := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  let δ (n : ℕ) := c / ((n : ℝ) + 1)
  let J (n : ℕ) := Icc (l + δ n) (u - δ n)
  have hδ (n : ℕ) : 0 < δ n := div_pos hc (by positivity)
  have hδc (n : ℕ) : δ n ≤ c := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact div_le_self hc.le hn
  have hxJ (n : ℕ) : x ∈ J n :=
    ⟨by linarith [(hδc n).trans (min_le_left (x-l) (u-x))],
      by linarith [(hδc n).trans (min_le_right (x-l) (u-x))]⟩
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).const_mul c
    simpa only [mul_zero, mul_one_div, δ] using h
  have hUnion : (⋃ n, J n) = Ioo l u := by
    ext y
    constructor
    · intro hy
      obtain ⟨n,hy⟩ := mem_iUnion.mp hy
      exact ⟨by linarith [hδ n,hy.1], by linarith [hδ n,hy.2]⟩
    · intro hy
      obtain ⟨n,hn⟩ := (hδlim.eventually (gt_mem_nhds
        (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)))).exists
      change δ n < min (y-l) (u-y) at hn
      exact mem_iUnion.mpr ⟨n,by linarith [hn.trans_le (min_le_left _ _)],
        by linarith [hn.trans_le (min_le_right _ _)]⟩
  rw [Measure.restrict_apply hD, ← hUnion, inter_iUnion, measure_iUnion_null_iff]
  intro n
  by_contra hν
  have hp := brownianCompactKilledLaw_pos_strip hB hBm (hδ n) (hxJ n) hT hTV
    (hD.inter measurableSet_Icc) inter_subset_right (pos_iff_ne_zero.mpr hν)
  exact hp.ne' (measure_mono_null inter_subset_left hNull)

end InterlacingDiffusions.Stochastic
