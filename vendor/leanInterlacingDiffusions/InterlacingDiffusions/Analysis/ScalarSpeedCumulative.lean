module

public import InterlacingDiffusions.Analysis.SiegmundResolventThreshold
public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

/-! The left speed primitive used in the Appendix, including an improper
left endpoint. Local calculus is reduced to finite interior intervals. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology Interval

namespace InterlacingDiffusions

/-- Differences of actual left speed primitives are precisely oriented
integrals over finite interior segments. -/
theorem speedCumulative_sub_eq_intervalIntegral {I : Set ℝ} (hI : MeasurableSet I)
    (hIC : OrdConnected I) (m f : ℝ → ℝ)
    (hi : ∀ z ∈ I, IntegrableOn (fun v => m v * f v) (I ∩ Iic z))
    {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) :
    speedCumulative I m f x - speedCumulative I m f c = ∫ z in c..x, m z * f z := by
  let g : ℝ → ℝ := fun z => m z * f z
  have hle (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) (huv : u ≤ v) :
      speedCumulative I m f v - speedCumulative I m f u = ∫ z in u..v, g z := by
    have hsub : I ∩ Iic u ⊆ I ∩ Iic v :=
      inter_subset_inter_right I (Iic_subset_Iic.mpr huv)
    have hdiff : (I ∩ Iic v) \ (I ∩ Iic u) = Ioc u v := by
      ext z
      constructor
      · rintro ⟨⟨hzI,hzv⟩,hn⟩
        exact ⟨lt_of_not_ge (fun h => hn ⟨hzI,h⟩),hzv⟩
      · rintro ⟨hzu,hzv⟩
        exact ⟨⟨hIC.out hu hv ⟨hzu.le,hzv⟩,hzv⟩,fun hz => (not_le_of_gt hzu) hz.2⟩
    change (∫ z in I ∩ Iic v, g z) - (∫ z in I ∩ Iic u, g z) = _
    rw [← setIntegral_sdiff (hI.inter measurableSet_Iic) (hi v hv) hsub, hdiff,
      intervalIntegral.integral_of_le huv]
  rcases le_total c x with h | h
  · exact hle c x hc hx h
  · have he := hle x c hx hc h
    rw [intervalIntegral.integral_symm] at he
    linarith

/-- The derivative of the actual left speed primitive does not need any
global time or endpoint extension of the local data. -/
theorem hasDerivAt_speedCumulative {I : Set ℝ} (hI : IsOpen I)
    (hIC : OrdConnected I) (m f : ℝ → ℝ) (hC : ContinuousOn (fun z => m z * f z) I)
    (hi : ∀ z ∈ I, IntegrableOn (fun v => m v * f v) (I ∩ Iic z))
    {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (speedCumulative I m f) (m x * f x) x := by
  have hd := intervalIntegral.integral_hasDerivAt_right (a := x) (b := x) IntervalIntegrable.refl
    (hC.stronglyMeasurableAtFilter hI x hx) (hC.continuousAt (hI.mem_nhds hx))
  apply (hd.add_const (speedCumulative I m f x)).congr_of_eventuallyEq
  filter_upwards [hI.mem_nhds hx] with z hz
  rw [← speedCumulative_sub_eq_intervalIntegral hI.measurableSet hIC m f hi hx hz]
  ring

/-- The actual primitive tends to zero at the left endpoint whenever one
left portion is absolutely integrable. The endpoint may be infinite. -/
theorem speedCumulative_tendsto_zero_left {I : Set ℝ} (hI : MeasurableSet I)
    (m f : ℝ → ℝ) {c : ℝ} (hc : c ∈ I)
    (hi : IntegrableOn (fun z => m z * f z) (I ∩ Iic c))
    {l : EReal} (hl : ∀ z ∈ I, l < (z : EReal))
    {F : Filter ℝ} [F.IsCountablyGenerated]
    (hlim : Tendsto Real.toEReal F (𝓝 l)) :
    Tendsto (speedCumulative I m f) F (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (I ∩ Iic c)
  let g : ℝ → ℝ := fun z => m z * f z
  let G : ℝ → ℝ → ℝ := fun x => (Iic x).indicator g
  have hconv : Tendsto (fun x => ∫ z, G x z ∂μ) F (𝓝 (∫ z, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖)
    · exact Eventually.of_forall fun x => hi.aestronglyMeasurable.indicator measurableSet_Iic
    · exact Eventually.of_forall fun x => Eventually.of_forall fun z => by
        by_cases hz : z ∈ Iic x <;> simp [G,hz]
    · exact hi.norm
    · filter_upwards [ae_restrict_mem (hI.inter measurableSet_Iic)] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [hlim.eventually (gt_mem_nhds (hl z hz.1))] with x hx
      have hzx : x < z := EReal.coe_lt_coe_iff.mp hx
      exact (indicator_of_notMem (show z ∉ Iic x from not_le_of_gt hzx) g).symm
  rw [integral_zero] at hconv
  apply hconv.congr'
  filter_upwards [hlim.eventually (gt_mem_nhds (hl c hc))] with x hx
  have hxc : x < c := EReal.coe_lt_coe_iff.mp hx
  change (∫ z, (Iic x).indicator g z ∂μ) = ∫ z in I ∩ Iic x, g z
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  congr 1
  exact congrArg volume.restrict ((inter_left_comm _ _ _).trans
    (congrArg (I ∩ ·) (inter_eq_left.mpr (Iic_subset_Iic.mpr hxc.le))))

namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

/-- The dual generator of the actual left speed primitive equals the
primal scale flux. -/
theorem dualGenerator_speedCumulative {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hi : ∀ z ∈ I, IntegrableOn (fun v => scalarSpeedDensity a b c k v * u v) (I ∩ Iic z))
    {x : ℝ} (hx : x ∈ I) :
    scalarDiffusionGenerator a (fun y => deriv a y - b y)
      (speedCumulative I (scalarSpeedDensity a b c k) u) x = scalarScaleFlux a b c k u x := by
  let m := scalarSpeedDensity a b c k
  have hder (z : ℝ) (hz : z ∈ I) :
      HasDerivAt (speedCumulative I m u) (m z * u z) z :=
    hasDerivAt_speedCumulative R.isOpen R.ordConnected m u
      ((R.speedDensity_continuousOn hc hk).mul hu.continuousOn) hi hz
  have hv : deriv (speedCumulative I m u) =ᶠ[𝓝 x] (fun y => m y * u y) := by
    filter_upwards [R.isOpen.mem_nhds hx] with z hz using (hder z hz).deriv
  have hd := (R.hasDerivAt_speedDensity hc hx hk).mul
    (((hu.contDiffAt (R.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt)
  have hdd : deriv (fun y => m y * u y) x =
      (-((deriv a x - b x) / a x) * m x) * u x + m x * deriv u x := hd.deriv
  have hdx : deriv (speedCumulative I (scalarSpeedDensity a b c k) u) x = m x * u x :=
    (hder x hx).deriv
  rw [scalarDiffusionGenerator, hv.deriv_eq, hdd, hdx]
  simp only [scalarSpeedDensity, scalarScaleFlux, m]
  field_simp [(R.positive x hx).ne', (scalarScaleDensity_pos a b c hk x).ne']
  ring

/-- The scale derivative in the compatible dual normalization recovers the
primal function. -/
theorem dualScaleFlux_speedCumulative {u : ℝ → ℝ} (hu : ContinuousOn u I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hi : ∀ z ∈ I, IntegrableOn (fun v => scalarSpeedDensity a b c k v * u v) (I ∩ Iic z))
    {x : ℝ} (hx : x ∈ I) :
    scalarScaleFlux a (fun y => deriv a y - b y) c (1 / (a c * k))
      (speedCumulative I (scalarSpeedDensity a b c k) u) x = u x := by
  have hd := hasDerivAt_speedCumulative R.isOpen R.ordConnected
    (scalarSpeedDensity a b c k) u ((R.speedDensity_continuousOn hc hk).mul hu) hi hx
  rw [scalarScaleFlux, hd.deriv, R.dual_scaleDensity hc hx hk]
  field_simp [(R.speedDensity_pos hk hx).ne']

/-- The reflecting left flux trace removes the constant in the actual
left-primitive transformation of the primal Poisson equation. The
endpoint can be finite or infinite. -/
theorem dualPoisson_speedCumulative_of_leftFlux_zero
    {u f : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u I) (hf : ContinuousOn f I)
    {c k rate : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hiU : ∀ z ∈ I, IntegrableOn (fun v => scalarSpeedDensity a b c k v * u v) (I ∩ Iic z))
    (hiF : ∀ z ∈ I, IntegrableOn (fun v => scalarSpeedDensity a b c k v * f v) (I ∩ Iic z))
    (hPoisson : ∀ z ∈ I, scalarDiffusionGenerator a b u z - rate * u z = -f z)
    {l : EReal} (hl : ∀ z ∈ I, l < (z : EReal))
    {F : Filter ℝ} [F.IsCountablyGenerated] [F.NeBot] (hFI : ∀ᶠ z in F, z ∈ I)
    (hFe : Tendsto Real.toEReal F (𝓝 l))
    (hFlux : Tendsto (scalarScaleFlux a b c k u) F (𝓝 0))
    {x : ℝ} (hx : x ∈ I) :
    scalarDiffusionGenerator a (fun y => deriv a y - b y)
      (speedCumulative I (scalarSpeedDensity a b c k) u) x -
        rate * speedCumulative I (scalarSpeedDensity a b c k) u x =
      -speedCumulative I (scalarSpeedDensity a b c k) f x := by
  let m := scalarSpeedDensity a b c k
  let v := speedCumulative I m u
  let g := speedCumulative I m f
  let flux := scalarScaleFlux a b c k u
  let D := fun z => flux z - rate * v z + g z
  have hconst (z : ℝ) (hz : z ∈ I) : D z = D c := by
    have hL := R.scaleFlux_sub_eq_speedIntegral hu hf hc hk hc hz
      (fun s hs => hPoisson s (R.ordConnected.uIcc_subset hc hz hs))
    have hU := speedCumulative_sub_eq_intervalIntegral R.isOpen.measurableSet
      R.ordConnected m u hiU hc hz
    have hF := speedCumulative_sub_eq_intervalIntegral R.isOpen.measurableSet
      R.ordConnected m f hiF hc hz
    change flux z - flux c = rate * (∫ s in c..z, m s * u s) - (∫ s in c..z, m s * f s) at hL
    rw [← hU, ← hF] at hL
    change flux z - rate * v z + g z = flux c - rate * v c + g c
    change flux z - flux c = rate * (v z - v c) - (g z - g c) at hL
    linarith only [hL]
  have hv0 := speedCumulative_tendsto_zero_left R.isOpen.measurableSet m u hc (hiU c hc) hl hFe
  have hg0 := speedCumulative_tendsto_zero_left R.isOpen.measurableSet m f hc (hiF c hc) hl hFe
  have hZero : Tendsto D F (𝓝 0) := by
    simpa only [mul_zero, sub_zero, add_zero] using (hFlux.sub (hv0.const_mul rate)).add hg0
  have hK : D c = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hFI.mono fun z hz => (hconst z hz).symm)) hZero
  rw [R.dualGenerator_speedCumulative (hu.of_le (by norm_num)) hc hk hiU hx]
  have hz := (hconst x hx).trans hK
  change flux x - rate * v x + g x = 0 at hz
  change flux x - rate * v x = -g x
  linarith only [hz]

end ScalarDiffusionRegularOn

end InterlacingDiffusions
