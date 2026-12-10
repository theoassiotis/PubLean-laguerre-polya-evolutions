module

public import InterlacingDiffusions.Stochastic.BrownianDriftDensity
public import InterlacingDiffusions.Stochastic.CompactPrefixLamperti
public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeLaw
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Tactic

/-! Actual fixed positive-time Lebesgue densities of the compact and exhausted
strict-survival killed scalar laws under (R). -/

@[expose] public section
noncomputable section
open Set MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.DriftTilt

open Filter
open scoped Topology MeasureTheory
open LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ}

/-- The actual scalar strict-survival compact killed law has a Lebesgue
density at each positive time under exact scalar regularity (R). -/
theorem compactKilledLaw_absolutelyContinuous_of_regular
    {l u x : ℝ} {T : ℝ≥0}
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)
    {t : ℝ≥0} (ht : 0 < t) : S.killedLaw t ≪ volume := by
  have hx : x ∈ I := hI ⟨hlx.le,hxu.le⟩
  let φ := scalarLampertiPrimitive a x
  let D := scalarDiffusionGenerator a b φ
  obtain ⟨⟨K,hK⟩,hRep⟩ := S.lamperti_prefix_of_regular C hC hT hlx hxu R hI x hx
  let clip : ℝ → ℝ := fun z => max l (min u z)
  have hClip (z : ℝ) : clip z ∈ Icc l u :=
    ⟨le_max_left _ _,max_le (hlx.trans hxu).le (min_le_left _ _)⟩
  have hClipEq (z : ℝ) (hz : z ∈ Icc l u) : clip z = z := by
    simp only [clip,min_eq_right hz.2,max_eq_right hz.1]
  have hDc : Continuous (D ∘ clip) := by
    apply continuousOn_univ.mp
    exact (R.lamperti_generator_continuousOn hx).comp
      (continuous_const.max (continuous_const.min continuous_id)).continuousOn
      (fun z _ => hI (hClip z))
  let H : ℝ≥0 → Ω → ℝ := fun s ω => D (clip (S.path s ω))
  have hH : Adapted ℱ H := fun s => hDc.measurable.comp (S.adapted s).measurable
  have hHc (ω : Ω) : Continuous (fun s => H s ω) := hDc.comp (S.continuous_path ω)
  obtain ⟨hYm,hYac⟩ := brownian_endpoint_with_bounded_adapted_drift_ac
    hB hBa.adapted hind hH hHc K.coe_nonneg (fun s ω => hK _ (hClip _)) ht
  let Y ω := B t ω-B 0 ω+∫ r in Ioc (0 : ℝ) (t : ℝ), H r.toNNReal ω
  obtain ⟨g,hg,_,⟨K₁,_,hK₁,_⟩,hgφ⟩ := exists_scalar_C2_segment_extension R.isOpen
    (R.lampertiPrimitive_contDiffOn hx) (hlx.trans hxu).le hI
  let f : ℝ → ℝ := fun z => g z-g x
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hLip : LipschitzWith K₁ f := by
    apply lipschitzWith_of_nnnorm_deriv_le (hgd.sub (differentiable_const _))
    intro z
    change ‖deriv (fun z => g z - g x) z‖₊ ≤ K₁
    rw [deriv_sub_const]
    exact_mod_cast hK₁ z
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hAz
  have hfAz : volume (f '' A) = 0 := by
    have hle : volume (f '' A) ≤ (0 : ℝ≥0∞) := by
      simpa only [hausdorffMeasure_real,hAz,mul_zero] using hLip.hausdorffMeasure_image_le
        (d := 1) (by norm_num) A
    exact le_antisymm hle zero_le
  have hNull : P (Y ⁻¹' (f '' A)) = 0 :=
    Measure.preimage_null_of_map_null hYm.aemeasurable (hYac hfAz)
  have hP := ((S.adapted t).mono (ℱ.le t)).measurable
  rw [ScalarStoppedPrefixSDE.killedLaw, Measure.map_apply hP hA, Measure.restrict_apply (hP hA)]
  refine le_antisymm ((measure_mono_ae ?_).trans_eq hNull) bot_le
  filter_upwards [hRep] with ω hω hs
  have hAlive : t ≤ scalarInteriorExit S.path l u T ω := hs.2.le
  refine ⟨S.path t ω,hs.1,?_⟩
  have hgt := (hgφ _ (S.prefix_bounds hT hlx hxu ω hAlive)).self_of_nhds
  have hgx := (hgφ _ ⟨hlx.le,hxu.le⟩).self_of_nhds
  have hInt : (∫ r in Ioc (0 : ℝ) (t : ℝ), H r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), D (S.path r.toNNReal ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact congrArg D (hClipEq _ (S.prefix_bounds hT hlx hxu ω
      ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hAlive)))
  change g (S.path t ω)-g x = Y ω
  rw [hgt,hgx]
  change φ (S.path t ω)-φ x = B t ω-B 0 ω+∫ r in Ioc (0 : ℝ) (t : ℝ), H r.toNNReal ω
  rw [hInt]
  exact hω t hAlive

/-- The actual uncapped interior-lifetime killed marginal is absolutely
continuous at each positive time under exact (R). -/
theorem lifetimeKilledLaw_absolutelyContinuous_of_regular
    {x : ℝ} {E : ScalarInteriorExhaustion I x}
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (R : ScalarDiffusionRegularOn a b I) {t : ℝ≥0} (ht : 0 < t) :
    F.killedLaw t ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hAz
  rw [F.killedLaw_apply_eq_iSup t hA]
  have h0 (n : ℕ) := compactKilledLaw_absolutelyContinuous_of_regular (F.prefix_data n)
    (F.noise_cap n) (F.noise_bound n) (scalarInteriorHorizon_pos n)
    (E.lower_initial n) (E.upper_initial n) R (E.inside n) ht hAz
  simp only [h0,iSup_const]

/-- The true fixed positive-time killed marginal has a measurable,
nonnegative integrable Lebesgue density. Neither dependence on the start
and time nor any regularity of the selected density is asserted here. -/
theorem exists_lifetimeKilledDensity_of_regular
    {x : ℝ} {E : ScalarInteriorExhaustion I x}
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (R : ScalarDiffusionRegularOn a b I) {t : ℝ≥0} (ht : 0 < t) :
    ∃ d : ℝ → ℝ, Measurable d ∧ Integrable d volume ∧ (∀ y, 0 ≤ d y) ∧
      F.killedLaw t = volume.withDensity (fun y => ENNReal.ofReal (d y)) := by
  let μ := F.killedLaw t
  let : IsFiniteMeasure μ := by
    unfold μ ScalarInteriorFamily.killedLaw
    infer_instance
  let d := fun y => (μ.rnDeriv volume y).toReal
  have hAC := lifetimeKilledLaw_absolutelyContinuous_of_regular F R ht
  refine ⟨d,(Measure.measurable_rnDeriv _ _).ennreal_toReal,
    Measure.integrable_toReal_rnDeriv,fun _ => ENNReal.toReal_nonneg,?_⟩
  change μ = volume.withDensity (fun y => ENNReal.ofReal (d y))
  calc
    μ = volume.withDensity (μ.rnDeriv volume) := (Measure.withDensity_rnDeriv_eq μ volume hAC).symm
    _ = _ := by
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_lt_top μ volume] with y hy
      exact (ENNReal.ofReal_toReal hy.ne).symm

end InterlacingDiffusions.Stochastic.DriftTilt
