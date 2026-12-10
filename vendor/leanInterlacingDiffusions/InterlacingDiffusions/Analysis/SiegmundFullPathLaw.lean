module

public import InterlacingDiffusions.Analysis.ScalarPathResolvent
public import InterlacingDiffusions.Analysis.SiegmundResolventSymmetry
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

/-! The Appendix resolvent-to-Siegmund argument on a state space that keeps
both finite and infinite absorbed endpoints. Analytic resolvent production
and endpoint boundary conditions remain the named inputs. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ENNReal

namespace InterlacingDiffusions

/-- The interior Lebesgue density as a measure on the endpoint state space. -/
def erealInteriorDensity (I : Set ℝ) (r : ℝ → ℝ) : Measure EReal :=
  Measure.map Real.toEReal ((volume.restrict I).withDensity fun z => ENNReal.ofReal (r z))

/-- Extend an interior test by zero on the physical endpoints, including
infinite endpoints. -/
def erealInteriorTest (I : Set ℝ) (f : ℝ → ℝ) : EReal → ℝ :=
  (Real.toEReal '' I).indicator (fun w => f w.toReal)

private theorem measurableSet_erealInterior {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (Real.toEReal '' I) :=
  EReal.measurableEmbedding_coe.measurableSet_image.mpr hI

private theorem measurable_of_interior_compact_test {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) (hK : tsupport f ⊆ I) : Measurable f := by
  classical
  have heq : I.piecewise f (fun _ => 0) = f := by
    ext z
    by_cases hz : z ∈ I
    · simp [hz]
    · simp [hz, image_eq_zero_of_notMem_tsupport (fun h => hz (hK h))]
  exact heq ▸ hf.measurable_piecewise continuousOn_const hI.measurableSet

private theorem integrableOn_erealInteriorDensity {I : Set ℝ} (hI : MeasurableSet I)
    {r : ℝ → ℝ} (hrm : Measurable r) (hr0 : ∀ z ∈ I, 0 ≤ r z)
    {μ : Measure EReal} [IsFiniteMeasure μ]
    (hD : μ.restrict (Real.toEReal '' I) = erealInteriorDensity I r) :
    IntegrableOn r I := by
  have hlt : erealInteriorDensity I r univ < ∞ := hD ▸ measure_lt_top _ _
  rw [erealInteriorDensity, Measure.map_apply EReal.measurableEmbedding_coe.measurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hlt
  refine ⟨hrm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).mpr hlt⟩
  exact (ae_restrict_mem hI).mono hr0

private theorem measureReal_erealInteriorDensity_apply {I : Set ℝ} (hI : MeasurableSet I)
    {r : ℝ → ℝ} (_hrm : Measurable r) (hr0 : ∀ z ∈ I, 0 ≤ r z)
    (hir : IntegrableOn r I) {A : Set EReal} (hA : MeasurableSet A) :
    (erealInteriorDensity I r).real A = ∫ z in I ∩ (Real.toEReal ⁻¹' A), r z := by
  let A' := Real.toEReal ⁻¹' A
  have hA' : MeasurableSet A' := hA.preimage EReal.measurableEmbedding_coe.measurable
  have hF : Integrable r (volume.restrict (I ∩ A')) := hir.mono_set inter_subset_left
  have hN : 0 ≤ᵐ[volume.restrict (I ∩ A')] r :=
    (ae_restrict_mem (hI.inter hA')).mono fun z hz => hr0 z hz.1
  rw [measureReal_def, erealInteriorDensity, Measure.map_apply EReal.measurableEmbedding_coe.measurable hA,
    withDensity_apply _ hA', Measure.restrict_restrict hA', inter_comm A' I,
    ← ofReal_integral_eq_lintegral_ofReal hF hN]
  exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hN)

private theorem integral_erealInteriorTest_eq_density {I : Set ℝ} (hI : IsOpen I)
    {r f : ℝ → ℝ} (hrm : Measurable r) (hr0 : ∀ z ∈ I, 0 ≤ r z)
    (hf : ContinuousOn f I) (hK : tsupport f ⊆ I)
    {μ : Measure EReal}
    (hD : μ.restrict (Real.toEReal '' I) = erealInteriorDensity I r) :
    (∫ w, erealInteriorTest I f w ∂μ) = ∫ z in I, r z * f z := by
  have hfm := measurable_of_interior_compact_test hI hf hK
  rw [erealInteriorTest, integral_indicator (measurableSet_erealInterior hI.measurableSet), hD,
    erealInteriorDensity]
  change (∫ w, (f ∘ EReal.toReal) w ∂Measure.map Real.toEReal
    ((volume.restrict I).withDensity fun z => ENNReal.ofReal (r z))) = _
  rw [integral_map EReal.measurableEmbedding_coe.measurable.aemeasurable
      (hfm.comp measurable_ereal_toReal).aestronglyMeasurable]
  simp only [Function.comp_apply, EReal.toReal_coe]
  rw [integral_withDensity_eq_integral_toReal_smul (hrm.ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hI.measurableSet] with z hz
  change (ENNReal.ofReal (r z)).toReal • f z = r z * f z
  rw [ENNReal.toReal_ofReal (hr0 z hz), smul_eq_mul]

/-- Under the actual endpoint law, an interior Lebesgue resolvent density
gives the full left cumulative if the exterior part of that left event is
null. No endpoint atom is omitted by the statement. -/
theorem measureReal_left_ereal_eq_density {I : Set ℝ} (hI : IsOpen I)
    {r : ℝ → ℝ} (hrm : Measurable r) (hr0 : ∀ z ∈ I, 0 ≤ r z)
    {μ : Measure EReal} [IsFiniteMeasure μ]
    (hD : μ.restrict (Real.toEReal '' I) = erealInteriorDensity I r) (y : ℝ)
    (hNoLeft : μ (Iic (y : EReal) \ (Real.toEReal '' I)) = 0) :
    μ.real (Iic (y : EReal)) = ∫ z in I ∩ Iic y, r z := by
  have hir := integrableOn_erealInteriorDensity hI.measurableSet hrm hr0 hD
  have hM := measureReal_erealInteriorDensity_apply hI.measurableSet hrm hr0 hir
    (A := Iic (y : EReal)) measurableSet_Iic
  have hE : Real.toEReal ⁻¹' Iic (y : EReal) = Iic y := by ext z; simp
  rw [hE, ← hD, measureReal_restrict_apply measurableSet_Iic] at hM
  have hsum := measureReal_inter_add_sdiff (μ := μ)
    (s := Iic (y : EReal)) (t := Real.toEReal '' I) (measurableSet_erealInterior hI.measurableSet)
  have hzero : μ.real (Iic (y : EReal) \ (Real.toEReal '' I)) = 0 := by
    rw [measureReal_def, hNoLeft, ENNReal.toReal_zero]
  rw [hzero, add_zero] at hsum
  exact hsum.symm.trans hM

set_option maxHeartbeats 600000 in
/-- The full positive-time Siegmund identity follows from the actual
discounted path laws and their compact-test Poisson intertwining. The
density condition is restricted to the interior. Endpoint states remain
in both full laws. -/
theorem siegmund_cumulative_of_ereal_resolvent_intertwining
    {Ω Ωhat : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωhat]
    {P : Measure Ω} [IsProbabilityMeasure P] {Phat : Measure Ωhat} [IsProbabilityMeasure Phat]
    {I : Set ℝ} (hI : IsOpen I) {x y : ℝ} (hx : x ∈ I)
    (X : ℝ → ℝ → Ω → EReal) (Xhat : ℝ → Ωhat → EReal)
    (hX : ∀ u, Measurable (uncurry (X u))) (hXhat : Measurable (uncurry Xhat))
    (m : ℝ → ℝ) (hm : ContinuousOn m I) (hm0 : ∀ z ∈ I, 0 < m z)
    (r : ℕ → ℝ → ℝ → ℝ) (hrm : ∀ n, Measurable (uncurry (r n)))
    (hr0 : ∀ n u, u ∈ I → ∀ v ∈ I, 0 ≤ r n u v)
    (hD : ∀ (n : ℕ) u, u ∈ I → (scalarPathResolvent P (X u) ((n : ℝ) + 1)).restrict
        (Real.toEReal '' I) = erealInteriorDensity I (r n u))
    (hSymm : ∀ n u, u ∈ I → ∀ v ∈ I, m u * r n u v = m v * r n v u)
    (hNoLeft : ∀ n : ℕ, ∀ u ∈ I,
      (scalarPathResolvent P (X u) ((n : ℝ) + 1)) (Iic (y : EReal) \ (Real.toEReal '' I)) = 0)
    (hLeftContinuous : ∀ n : ℕ, ContinuousOn
      (fun u => (scalarPathResolvent P (X u) ((n : ℝ) + 1)).real (Iic (y : EReal))) I)
    (hTest : ∀ (n : ℕ) (f : ℝ → ℝ), ContinuousOn f I → HasCompactSupport f → tsupport f ⊆ I →
      speedCumulative I m (fun u => ∫ w, erealInteriorTest I f w ∂
          (scalarPathResolvent P (X u) ((n : ℝ) + 1))) y =
        ∫ w, speedCumulativeAlong Real.toEReal I m f w ∂
          (scalarPathResolvent Phat Xhat ((n : ℝ) + 1)))
    {t : ℝ} (ht : 0 < t)
    (hXc : ∀ᵐ ω ∂P, ContinuousAt (fun s => X x s ω) t)
    (hXhatc : ∀ᵐ ω ∂Phat, ContinuousAt (fun s => Xhat s ω) t)
    (hNoAtom : Measure.map (X x t) P {(y : EReal)} = 0)
    (hNoAtomHat : Measure.map (Xhat t) Phat {(x : EReal)} = 0) :
    Measure.map (X x t) P (Iic (y : EReal)) = Measure.map (Xhat t) Phat (Ici (x : EReal)) := by
  refine event_eq_of_path_resolvents (X x) Xhat (hX x) hXhat measurableSet_Iic measurableSet_Ici
    ?_ ht hXc hXhatc ?_ ?_
  · intro n
    let rate : ℝ := (n : ℝ) + 1
    have hrate : 0 < rate := by dsimp [rate]; positivity
    let R := fun u => scalarPathResolvent P (X u) rate
    let Rhat := scalarPathResolvent Phat Xhat rate
    let : IsFiniteMeasure Rhat := scalarPathResolvent_isFinite Phat Xhat hrate
    let A := fun u => (R u).real (Iic (y : EReal))
    have hrMeas (u : ℝ) : Measurable (r n u) := (hrm n).comp measurable_prodMk_left
    have hrInt (u : ℝ) (hu : u ∈ I) : IntegrableOn (r n u) I := by
      let : IsFiniteMeasure (R u) := scalarPathResolvent_isFinite P (X u) hrate
      exact integrableOn_erealInteriorDensity hI.measurableSet (hrMeas u) (hr0 n u hu) (hD n u hu)
    have hrMass (u : ℝ) (hu : u ∈ I) : (∫ v in I, r n u v) ≤ 1 / rate := by
      let : IsFiniteMeasure (R u) := scalarPathResolvent_isFinite P (X u) hrate
      have hM := measureReal_erealInteriorDensity_apply hI.measurableSet (hrMeas u)
        (hr0 n u hu) (hrInt u hu) MeasurableSet.univ
      simp only [preimage_univ, inter_univ] at hM
      rw [← hD n u hu, measureReal_restrict_apply_univ] at hM
      rw [← hM, ← measureReal_scalarPathResolvent_univ (P := P) (X u) (hX u) hrate]
      exact measureReal_mono (subset_univ _)
    have hA (u : ℝ) (hu : u ∈ I) : A u = ∫ v in I ∩ Iic y, r n u v := by
      let : IsFiniteMeasure (R u) := scalarPathResolvent_isFinite P (X u) hrate
      exact measureReal_left_ereal_eq_density hI (hrMeas u) (hr0 n u hu) (hD n u hu) y (hNoLeft n u hu)
    apply cumulative_eq_of_speed_primitive_order_tests Real.toEReal continuous_coe_real_ereal
      EReal.coe_strictMono hI hx m A hm hm0 (hLeftContinuous n) Rhat
    intro f hf hfK hK
    calc
      (∫ u in I, m u * f u * A u) = ∫ u in I, m u * f u * (∫ v in I ∩ Iic y, r n u v) := by
        exact setIntegral_congr_fun hI.measurableSet fun u hu => by rw [hA u hu]
      _ = speedCumulative I m (fun u => ∫ v in I, r n u v * f v) y :=
        speed_primitive_resolvent_density_swap hI m f hm hf hfK hK (r n) (hrm n)
          (hr0 n) hrInt hrMass (hSymm n) y
      _ = speedCumulative I m (fun u => ∫ w, erealInteriorTest I f w ∂R u) y := by
        apply setIntegral_congr_fun (hI.measurableSet.inter measurableSet_Iic)
        intro u hu
        change m u * (∫ v in I, r n u v * f v) = m u * (∫ w, erealInteriorTest I f w ∂R u)
        exact congrArg (m u * ·)
          (integral_erealInteriorTest_eq_density hI (hrMeas u) (hr0 n u hu.1) hf hK (hD n u hu.1)).symm
      _ = ∫ w, speedCumulativeAlong Real.toEReal I m f w ∂Rhat := hTest n f hf hfK hK
  · exact measure_mono_null (frontier_Iic_subset _) hNoAtom
  · exact measure_mono_null (frontier_Ici_subset _) hNoAtomHat

end InterlacingDiffusions
