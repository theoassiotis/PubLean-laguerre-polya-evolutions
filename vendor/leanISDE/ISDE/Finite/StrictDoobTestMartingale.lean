import ISDE.Finite.StrictDoobDynkin
import ISDE.Finite.StrictDoobDensityMartingale
import MatrixBougerol.ContinuousAdaptedPrimitive
import MatrixBougerol.MultiplicativeRestartShift
import LaguerreEvolution.Internal.ItoTimeShiftBase
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The compact strict test martingales of Proposition 3.7 under the
actual weighted path law, in the joint Brownian history. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal ISDE.Approximation

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem isProbabilityMeasure_strictDoobHorizonLaw_all (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) :
    IsProbabilityMeasure (strictDoobHorizonLaw D η x T) := by
  rcases eq_zero_or_pos T with rfl | hT
  · rw [strictDoobHorizonLaw_eq_withDensity,
      withDensity_congr_ae (ae_strictDoobDensityProcess_zero D η x)]
    change IsProbabilityMeasure ((Measure.pi fun _ : Fin N => P).withDensity 1)
    rw [withDensity_one]
    infer_instance
  · exact isProbabilityMeasure_strictDoobHorizonLaw D η x T hT

/-- Equality of earlier-history real tests under either of the two
transformed horizon laws. -/
theorem setIntegral_strictDoobHorizonLaw_consistent (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) {t T : ℝ≥0} (hT : t ≤ T)
    {A : Set (Fin N → Ω)} (hA : MeasurableSet[independentAffineDriverFiltration D N t] A)
    {f : (Fin N → Ω) → ℝ} (hf : StronglyMeasurable[independentAffineDriverFiltration D N t] f) :
    (∫ w in A, f w ∂strictDoobHorizonLaw D η x T) =
      ∫ w in A, f w ∂strictDoobHorizonLaw D η x t :=
  (setIntegral_strictDoobHorizonLaw_eq_density D η x hT hA hf).trans
    (setIntegral_strictDoobHorizonLaw_eq_density D η x le_rfl hA hf).symm

set_option maxHeartbeats 1400000 in
/-- The exact weighted-path Markov property tested against bounded real
functions, on the fixed horizon and in the original joint filtration. -/
theorem setIntegral_strictDoobHorizonLaw_markov (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) {s t T : ℝ≥0}
    (hst : s + t ≤ T) {A : Set (Fin N → Ω)}
    (hA : MeasurableSet[independentAffineDriverFiltration D N s] A)
    {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ z, ‖f z‖ ≤ C) :
    let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
    (∫ w in A, f (X (s+t) w) ∂strictDoobHorizonLaw D η x T) =
      ∫ w in A, (∫ y, f (y : Fin N → ℝ) ∂(strictDoobSemigroup D η N).kernel t
        (strictDoobPathRow x (X s w))) ∂strictDoobHorizonLaw D η x T := by
  dsimp only
  let b : ℝ := 1-η/2-(N:ℝ)
  let X := independentAffineProcess D b x.val
  let Q := strictDoobHorizonLaw D η x
  let ℱ := independentAffineDriverFiltration D N
  let K := strictDoobSemigroup D η N
  let S := strictPositiveFiniteChamber N
  let a (w : Fin N → Ω) : S := strictDoobPathRow x (X s w)
  have hXa (u : ℝ≥0) : Measurable[ℱ u] (X u) :=
    measurable_independentAffineProcess_natural D b x.val u
  have hXm (u : ℝ≥0) : Measurable (X u) := (hXa u).mono (ℱ.le u) le_rfl
  have hA' : MeasurableSet A := ℱ.le s _ hA
  rcases eq_zero_or_pos t with rfl | ht
  · have he (p : S) : (∫ y, f (y : Fin N → ℝ) ∂K.kernel 0 p) = f p.val := by
      rw [K.zero, Kernel.id_apply]
      exact integral_dirac' (fun y : S => f y.val) p
        (hf.comp (measurable_subtype_coe : Measurable (Subtype.val : S → Fin N → ℝ))).stronglyMeasurable
    change (∫ w in A, f (X (s+0) w) ∂Q T) =
      ∫ w in A, (∫ y, f (y : Fin N → ℝ) ∂K.kernel 0 (a w)) ∂Q T
    simp only [add_zero, he]
    apply setIntegral_congr_ae hA'
    filter_upwards [strictDoobHorizonLaw_ae_strict_paths D η x T] with w hw _
    have hs : s ≤ T := by simpa only [add_zero] using hst
    exact (congrArg (fun z : S => f z.val) (strictDoobPathRow_eq x (hw.2.2 s hs))).symm
  have ha : Measurable[ℱ s] a := (measurable_strictDoobPathRow x).comp (hXa s)
  have ham : Measurable a := ha.mono (ℱ.le s) le_rfl
  have hfav : Measurable (fun z : S => f z.val) := hf.comp measurable_subtype_coe
  let p := (K.kernel t).comap a ham
  let q := p.map (Subtype.val : S → Fin N → ℝ)
  let k := Kernel.const Unit ((Q s).restrict A)
  haveI : IsProbabilityMeasure (Q s) := isProbabilityMeasure_strictDoobHorizonLaw_all D η x s
  haveI : IsMarkovKernel (K.kernel t) := K.markov t
  haveI : IsMarkovKernel p := Kernel.IsMarkovKernel.comap _ _
  haveI : IsMarkovKernel q := Kernel.IsMarkovKernel.map _ measurable_subtype_coe
  haveI : IsFiniteMeasure (Q (s+t)) := by
    letI := isProbabilityMeasure_strictDoobHorizonLaw_all D η x (s+t)
    infer_instance
  haveI : IsFiniteKernel k := by dsimp [k]; infer_instance
  have hU : ((Q (s+t)).restrict A).map (X (s+t)) = (q ∘ₖ k) () := by
    ext B hB
    rw [Measure.map_apply (hXm (s+t)) hB, Measure.restrict_apply ((hXm (s+t)) hB),
      Set.inter_comm, Kernel.comp_apply' _ _ _ hB, Kernel.const_apply]
    have h := strictDoobHorizonLaw_markov D η x s t ht A hA B hB
    change (Q (s+t)) (A ∩ X (s+t) ⁻¹' B) = _ at h
    rw [h]
    apply lintegral_congr
    intro w
    change K.kernel t (a w) (Subtype.val ⁻¹' B) = q w B
    rw [show q = p.map (Subtype.val : S → Fin N → ℝ) from rfl,
      Kernel.map_apply' _ measurable_subtype_coe _ hB,
      show p = (K.kernel t).comap a ham from rfl, Kernel.comap_apply]
  have hIntegral : (∫ w in A, f (X (s+t) w) ∂Q (s+t)) =
      ∫ w in A, (∫ y, f (y : Fin N → ℝ) ∂K.kernel t (a w)) ∂Q s := by
    have hi : Integrable f ((q ∘ₖ k) ()) :=
      (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)
    rw [← integral_map (hXm (s+t)).aemeasurable hf.aestronglyMeasurable,
      hU, Kernel.integral_comp hi, Kernel.const_apply]
    apply integral_congr_ae
    filter_upwards with w
    rw [show q = p.map (Subtype.val : S → Fin N → ℝ) from rfl,
      Kernel.map_apply _ measurable_subtype_coe,
      show p = (K.kernel t).comap a ham from rfl, Kernel.comap_apply]
    exact integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable
  have hP : Measurable[ℱ s] (fun w => ∫ y, f (y : Fin N → ℝ) ∂K.kernel t (a w)) :=
    (hfav.stronglyMeasurable.integral_kernel (κ := K.kernel t)).measurable.comp ha
  have hmain := setIntegral_strictDoobHorizonLaw_consistent D η x hst
    (ℱ.mono le_self_add A hA) (hf.comp (hXa (s+t))).stronglyMeasurable
  have hv := setIntegral_strictDoobHorizonLaw_consistent D η x
    (le_self_add.trans hst) hA hP.stronglyMeasurable
  exact hmain.trans (hIntegral.trans hv.symm)

set_option maxHeartbeats 2200000 in
/-- Dynkin's equality under the actual horizon law, after testing any
event in the entire original Brownian history at the earlier time. -/
theorem setIntegral_strictDoobHorizonLaw_dynkin (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) {s t T : ℝ≥0}
    (hst : s+t ≤ T) {A : Set (Fin N → Ω)}
    (hA : MeasurableSet[independentAffineDriverFiltration D N s] A)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
    (hU : tsupport f ⊆ strictPositiveFiniteChamber N) :
    let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
    let Q := strictDoobHorizonLaw D η x T
    let L := unscaledInteractingGenerator η f
    (∫ w in A, f (X (s+t) w) ∂Q) = (∫ w in A, f (X s w) ∂Q) +
      ∫ w in A, (∫ r in Ioc (0:ℝ) (t:ℝ), L (X (s+r.toNNReal) w)) ∂Q := by
  dsimp only
  let b : ℝ := 1-η/2-(N:ℝ)
  let X := independentAffineProcess D b x.val
  let Q := strictDoobHorizonLaw D η x T
  let ℱ := independentAffineDriverFiltration D N
  let K := strictDoobSemigroup D η N
  let L := unscaledInteractingGenerator η f
  let a (w : Fin N → Ω) := strictDoobPathRow x (X s w)
  let B (r : ℝ) (w : Fin N → Ω) := ∫ y, L y.val ∂K.kernel r.toNNReal (a w)
  let Y (v : ℝ≥0) (w : Fin N → Ω) := L (X (s+v) w)
  let I := Ioc (0:ℝ) (t:ℝ)
  let ν := volume.restrict I
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_strictDoobHorizonLaw_all D η x T
  letI (u : ℝ≥0) : IsMarkovKernel (K.kernel u) := K.markov u
  haveI : IsFiniteMeasure ν := by
    dsimp only [ν, I]
    infer_instance
  have hXa (u : ℝ≥0) : Measurable[ℱ u] (X u) :=
    measurable_independentAffineProcess_natural D b x.val u
  have hXm (u : ℝ≥0) : Measurable (X u) := (hXa u).mono (ℱ.le u) le_rfl
  have ham : Measurable a := (measurable_strictDoobPathRow x).comp (hXm s)
  have hA' : MeasurableSet A := ℱ.le s _ hA
  have hf0 (y : Fin N → ℝ) (hy : y ∉ strictPositiveFiniteChamber N) : f y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hU h))
  have hLc : Continuous L := continuous_unscaledInteractingGenerator_of_tsupport_subset η
    (hf.of_le (by norm_num)) hU
  have hLK : HasCompactSupport L := hK.of_isClosed_subset (isClosed_tsupport L)
    (tsupport_unscaledInteractingGenerator_subset η f)
  have hL0 (y : Fin N → ℝ) (hy : y ∉ strictPositiveFiniteChamber N) : L y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hU (tsupport_unscaledInteractingGenerator_subset η f h)))
  obtain ⟨Cf,hCf⟩ := exists_nnreal_bound_of_compactSupport hf.continuous hK
  obtain ⟨CL,hCL⟩ := exists_nnreal_bound_of_compactSupport hLc hLK
  have hB (r : ℝ) (w : Fin N → Ω) : ‖B r w‖ ≤ (CL:ℝ) := by
    have h := norm_integral_le_of_norm_le_const (μ := K.kernel r.toNNReal (a w))
      (Eventually.of_forall fun y : strictPositiveFiniteChamber N => hCL y.val)
    simpa [B, probReal_univ] using h
  have hBmeas : Measurable (Function.uncurry B) := by
    have hF := continuous_strictDoob_expectation D η hLc hLK hL0
    have hp : Measurable (fun p : ℝ × (Fin N → Ω) => (p.1.toNNReal, a p.2)) :=
      (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk (ham.comp measurable_snd)
    exact hF.measurable.comp hp
  have hBi : Integrable (Function.uncurry B) (ν.prod (Q.restrict A)) :=
    (integrable_const (CL:ℝ)).mono' hBmeas.aestronglyMeasurable
      (Eventually.of_forall fun p => hB p.1 p.2)
  have hfXi : Integrable (fun w => f (X s w)) (Q.restrict A) :=
    (integrable_const (Cf:ℝ)).mono' (hf.continuous.measurable.comp (hXm s)).aestronglyMeasurable
      (Eventually.of_forall fun w => hCf (X s w))
  have hYa : StronglyAdapted (ItoTimeShift.shiftedFiltration ℱ s) Y := fun u =>
    hLc.comp_stronglyMeasurable ((hXa (s+u)).stronglyMeasurable)
  have hYc : ∀ᵐ w ∂Q, Continuous (fun v => Y v w) :=
    (strictDoobHorizonLaw_ae_strict_paths D η x T).mono fun w hw =>
      hLc.comp (hw.1.comp (continuous_const.add continuous_id))
  have hYi : Integrable (horizonIntegrand Y t) (volume.prod (Q.restrict A)) :=
    (integrable_horizonIntegrand_of_bound hYa hYc CL t (fun _ _ => hCL _)).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hBY (r : ℝ) (hr : r ∈ I) : (∫ w in A, B r w ∂Q) =
      ∫ w in A, Y r.toNNReal w ∂Q := by
    have hu : r.toNNReal ≤ t := by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ hr.1.le]
      exact hr.2
    exact (setIntegral_strictDoobHorizonLaw_markov D η x ((add_le_add (le_refl s) hu).trans hst)
      hA hLc.measurable (CL:ℝ) hCL).symm
  have hSwapY : (∫ r in I, (∫ w in A, Y r.toNNReal w ∂Q)) =
      ∫ w in A, (∫ r in I, Y r.toNNReal w) ∂Q := by
    have hs := integral_integral_swap (f := fun r w => horizonIntegrand Y t (r,w)) hYi
    simp_rw [horizonIntegrand_integral_left, horizonIntegrand_integral_right,
      integral_indicator measurableSet_Ioc] at hs
    exact hs
  change (∫ w in A, f (X (s+t) w) ∂Q) = (∫ w in A, f (X s w) ∂Q) +
    ∫ w in A, (∫ r in I, Y r.toNNReal w) ∂Q
  calc
    (∫ w in A, f (X (s+t) w) ∂Q) = ∫ w in A, (∫ y, f (y : Fin N → ℝ) ∂K.kernel t (a w)) ∂Q :=
      setIntegral_strictDoobHorizonLaw_markov D η x hst hA hf.continuous.measurable (Cf:ℝ) hCf
    _ = ∫ w in A, f (X s w) + (∫ r in I, B r w) ∂Q := by
      apply setIntegral_congr_ae hA'
      filter_upwards [strictDoobHorizonLaw_ae_strict_paths D η x T] with w hw _
      have hrow : (a w).val = X s w := congrArg Subtype.val
        (strictDoobPathRow_eq x (hw.2.2 s (le_self_add.trans hst)))
      have h := strictDoobSemigroup_dynkin D η (a w) t hf hK hU
      rw [hrow] at h
      exact h
    _ = (∫ w in A, f (X s w) ∂Q) + ∫ w in A, (∫ r in I, B r w) ∂Q :=
      integral_add hfXi hBi.swap.integral_prod_left
    _ = (∫ w in A, f (X s w) ∂Q) + ∫ r in I, (∫ w in A, B r w ∂Q) := by
      rw [integral_integral_swap hBi]
    _ = _ := by rw [setIntegral_congr_fun measurableSet_Ioc hBY, hSwapY]

/-- The original joint Brownian filtration stopped at the deterministic
horizon. -/
def strictDoobCappedFiltration (D : SourceBrownianBasis 1 Ω P) (N : ℕ) (T : ℝ≥0) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin N → Ω)) where
  seq t := independentAffineDriverFiltration D N (min t T)
  mono' _ _ h := (independentAffineDriverFiltration D N).mono (min_le_min_right T h)
  le' t := (independentAffineDriverFiltration D N).le (min t T)

/-- A test function minus its generator compensator, both stopped at the
deterministic horizon. The ordinary primitive retains pointwise adaptation. -/
noncomputable def strictDoobCompactTestProcess (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) (f : (Fin N → ℝ) → ℝ) :
    ℝ≥0 → (Fin N → Ω) → ℝ :=
  let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
  fun t w => f (X (min t T) w) -
    adaptedTimePrimitive (fun u w => unscaledInteractingGenerator η f (X u w)) (min t T) w

/-- One conull event gives a continuous compensated path and its literal
ordinary integral representation at every time. -/
theorem ae_strictDoobCompactTestProcess_spec (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hU : tsupport f ⊆ strictPositiveFiniteChamber N) :
    let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
    ∀ᵐ w ∂strictDoobHorizonLaw D η x T,
      Continuous (fun t => strictDoobCompactTestProcess D η x T f t w) ∧
        ∀ t, strictDoobCompactTestProcess D η x T f t w =
          f (X (min t T) w) -
            ∫ r in Ioc (0:ℝ) (min t T:ℝ≥0).toReal,
              unscaledInteractingGenerator η f (X r.toNNReal w) := by
  dsimp only
  let b : ℝ := 1-η/2-(N:ℝ)
  let X := independentAffineProcess D b x.val
  let Q := strictDoobHorizonLaw D η x T
  let H (u : ℝ≥0) (w : Fin N → Ω) := unscaledInteractingGenerator η f (X u w)
  let ℱ := independentAffineDriverFiltration D N
  have hL := continuous_unscaledInteractingGenerator_of_tsupport_subset η hf hU
  have hHa : StronglyAdapted ℱ H := fun u => hL.comp_stronglyMeasurable
      ((measurable_independentAffineProcess_natural D b x.val u).stronglyMeasurable)
  have hHc : ∀ᵐ w ∂Q, Continuous (fun t => H t w) :=
    (strictDoobHorizonLaw_ae_strict_paths D η x T).mono fun _ hw => hL.comp hw.1
  have hComp := MatrixBougerol.ContinuousAdaptedPrimitive.adaptedTimePrimitive_joint_spec Q ℱ H hHa hHc
  filter_upwards [hComp.2.2, strictDoobHorizonLaw_ae_strict_paths D η x T] with w hw hX
  have hc : Continuous (fun t : ℝ≥0 => min t T) := continuous_id.min continuous_const
  exact ⟨((hf.continuous.comp hX.1).comp hc).sub (hw.1.comp hc),
    fun t => congrArg (fun q => f (X (min t T) w) - q) (hw.2.1 (min t T))⟩

set_option maxHeartbeats 1800000 in
/-- The compact strict test martingales of the weighted diffusion, on the
literal finite horizon and the original joint Brownian history. -/
theorem strictDoob_compactTestMartingale (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
    (hU : tsupport f ⊆ strictPositiveFiniteChamber N) :
    Martingale (strictDoobCompactTestProcess D η x T f) (strictDoobCappedFiltration D N T)
      (strictDoobHorizonLaw D η x T) := by
  let b : ℝ := 1-η/2-(N:ℝ)
  let X := independentAffineProcess D b x.val
  let Q := strictDoobHorizonLaw D η x T
  let L := unscaledInteractingGenerator η f
  let H (u : ℝ≥0) (w : Fin N → Ω) := L (X u w)
  let ℱ := independentAffineDriverFiltration D N
  let 𝒢 := strictDoobCappedFiltration D N T
  let M := strictDoobCompactTestProcess D η x T f
  let Pm := adaptedTimePrimitive H
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_strictDoobHorizonLaw_all D η x T
  have hL := continuous_unscaledInteractingGenerator_of_tsupport_subset η
    (hf.of_le (by norm_num)) hU
  have hLK : HasCompactSupport L := hK.of_isClosed_subset (isClosed_tsupport L)
    (tsupport_unscaledInteractingGenerator_subset η f)
  have hXa (u : ℝ≥0) : StronglyMeasurable[ℱ u] (X u) :=
    (measurable_independentAffineProcess_natural D b x.val u).stronglyMeasurable
  have hXm (u : ℝ≥0) : Measurable (X u) := ((hXa u).mono (ℱ.le u)).measurable
  have hHa : StronglyAdapted ℱ H := fun u => hL.comp_stronglyMeasurable (hXa u)
  have hHc : ∀ᵐ w ∂Q, Continuous (fun t => H t w) :=
    (strictDoobHorizonLaw_ae_strict_paths D η x T).mono fun _ hw => hL.comp hw.1
  have hComp := MatrixBougerol.ContinuousAdaptedPrimitive.adaptedTimePrimitive_joint_spec Q ℱ H hHa hHc
  have hMa : StronglyAdapted 𝒢 M := fun t =>
    (hf.continuous.comp_stronglyMeasurable (hXa (min t T))).sub (hComp.1 (min t T))
  obtain ⟨Cf,hCf⟩ := exists_nnreal_bound_of_compactSupport hf.continuous hK
  obtain ⟨CL,hCL⟩ := exists_nnreal_bound_of_compactSupport hL hLK
  have hfi (u : ℝ≥0) : Integrable (fun w => f (X u w)) Q :=
    (integrable_const (Cf:ℝ)).mono' (hf.continuous.measurable.comp (hXm u)).aestronglyMeasurable
      (Eventually.of_forall fun w => hCf (X u w))
  have hPi (u : ℝ≥0) : Integrable (Pm u) Q := by
    have hi := (integrable_horizonIntegrand_of_bound hHa hHc CL u (fun _ _ => hCL _)).integral_prod_right
    apply hi.congr
    filter_upwards [hComp.2.2] with w hw
    exact (horizonIntegrand_integral_left H u w).trans (hw.2.1 u).symm
  have hMi (u : ℝ≥0) : Integrable (M u) Q := (hfi (min u T)).sub (hPi (min u T))
  refine ⟨hMa, fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le s) (hMi t)
    (fun A _ _ => (hMi s).integrableOn) (fun A hA _ => ?_) (hMa s).aestronglyMeasurable
  let u := min s T
  let v := min t T
  let δ := v-u
  have huv : u ≤ v := min_le_min_right _ hst
  have he : u + δ = v := add_tsub_cancel_of_le huv
  have hT : u+δ ≤ T := by rw [he]; exact min_le_right _ _
  have hA' : MeasurableSet[ℱ u] A := hA
  have hDyn := setIntegral_strictDoobHorizonLaw_dynkin D η x hT hA' hf hK hU
  change (∫ w in A, f (X (u+δ) w) ∂Q) = (∫ w in A, f (X u w) ∂Q) +
    ∫ w in A, (∫ r in Ioc (0:ℝ) (δ:ℝ), H (u+r.toNNReal) w) ∂Q at hDyn
  have hShift : (∫ w in A, Pm v w - Pm u w ∂Q) =
      ∫ w in A, (∫ r in Ioc (0:ℝ) (δ:ℝ), H (u+r.toNNReal) w) ∂Q := by
    apply setIntegral_congr_ae (ℱ.le u A hA')
    filter_upwards [hComp.2.2, hHc] with w hw hc _
    change adaptedTimePrimitive H v w - adaptedTimePrimitive H u w = _
    rw [hw.2.1 v, hw.2.1 u]
    exact he ▸ MatrixBougerol.MultiplicativeRestartShift.integral_timeShift (fun r => H r w) hc u δ
  rw [he, ← hShift, integral_sub (hPi v).integrableOn (hPi u).integrableOn] at hDyn
  change (∫ w in A, f (X u w) - Pm u w ∂Q) = ∫ w in A, f (X v w) - Pm v w ∂Q
  rw [integral_sub (hfi u).integrableOn (hPi u).integrableOn,
    integral_sub (hfi v).integrableOn (hPi v).integrableOn]
  linarith only [hDyn]

end ISDE.Finite
