import GLNSpde.Entire.HuaPickrellReciprocalGraph
import GLNSpde.Entire.HuaPickrellGammaEquation
import GLNSpde.Entire.HuaPickrellLogDerivative
import GLNSpde.Entire.HuaPickrellSquareMassIto

/-! Proposition 1.8 of arXiv:2605.06429v1 reduced to the pre-excess
reciprocal weak equation (70) on the canonical joint path law. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GLNSpde
open Draft

/-- The pre-excess drift (70) expressed in the joint path state of
Proposition 1.8. The fourth canonical coordinate is δ. -/
def hpJointPreExcessDrift (s : ℂ) (v : HpJointState (1 / 2)) (i : ZeroIndex) : ℝ :=
  hpJointDrift s v i +
    2 * (hpSquareMassExcess (signedCanonicalHomeomorph.symm v.1) / v.2 i)

/-- The one remaining stochastic input for Proposition 1.8. The
state is the exact joint pushforward, and the drift still includes
the excess term from (70). -/
def huaPickrellReciprocalPreExcessWeakEquation (s : ℂ) (μ : PathLaw (LP (1 / 2))) : Prop :=
  solvesSDE (μ.map huaPickrellReciprocalGraphPath) Prod.snd
    (fun v i => Real.sqrt 2 * v.2 i) (hpJointPreExcessDrift s)

private def hpJointFirstPath (q : Path (HpJointState (1 / 2))) : Path (LP (1 / 2)) :=
  (⟨Prod.fst, continuous_fst⟩ : C(HpJointState (1 / 2), LP (1 / 2))).comp q

private theorem continuous_hpJointFirstPath : Continuous hpJointFirstPath :=
  ContinuousMap.continuous_postcomp _

private theorem hpJointFirstPath_graph (p : Path (LP (1 / 2))) :
    hpJointFirstPath (huaPickrellReciprocalGraphPath p) = p := by
  ext t
  rfl

private def hpJointCanonicalState (v : HpJointState (1 / 2)) : Upsilon :=
  signedCanonicalHomeomorph.symm v.1

private theorem continuous_hpJointCanonicalState : Continuous hpJointCanonicalState :=
  signedCanonicalHomeomorph.symm.continuous.comp continuous_fst

private def hpJointCanonicalPath (q : Path (HpJointState (1 / 2))) : Path Upsilon :=
  (⟨hpJointCanonicalState, continuous_hpJointCanonicalState⟩ : C(HpJointState (1 / 2), Upsilon)).comp q

private theorem continuous_hpJointCanonicalPath : Continuous hpJointCanonicalPath :=
  ContinuousMap.continuous_postcomp _

private theorem strictPositive_hpCanonical_of_labels {f : LP (1 / 2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.1 roots) :
    strictPositive (signedCanonicalHomeomorph.symm f).val.1 := by
  constructor
  · intro i j hij
    change signedParticle (signedCanonicalHomeomorph.symm f) (Sum.inr j) <
      signedParticle (signedCanonicalHomeomorph.symm f) (Sum.inr i)
    rw [signedParticle_eq_inv_labelsSignedZeros h, signedParticle_eq_inv_labelsSignedZeros h]
    exact (inv_lt_inv₀ (h.2.2.2.1 j) (h.2.2.2.1 i)).mpr (h.2.2.1 hij)
  · intro i
    change 0 < signedParticle (signedCanonicalHomeomorph.symm f) (Sum.inr i)
    rw [signedParticle_eq_inv_labelsSignedZeros h]
    exact inv_pos.mpr (h.2.2.2.1 i)

private theorem ae_huaPickrell_joint_canonical_graph (μ : PathLaw (LP (1 / 2))) :
    ∀ᵐ q ∂((μ.map huaPickrellReciprocalGraphPath) : Measure (Path (HpJointState (1 / 2)))),
      q = huaPickrellReciprocalGraphPath (hpJointFirstPath q) := by
  have hs : MeasurableSet {q | q = huaPickrellReciprocalGraphPath (hpJointFirstPath q)} :=
    (isClosed_eq continuous_id
      (continuous_huaPickrellReciprocalGraphPath.comp continuous_hpJointFirstPath)).measurableSet
  rw [ProbabilityMeasure.toMeasure_map,
    ae_map_iff continuous_huaPickrellReciprocalGraphPath.measurable.aemeasurable hs]
  exact ae_of_all _ fun p => by rw [hpJointFirstPath_graph]

private theorem hpJointFirstPath_law {Ω : Type} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (μ : PathLaw (LP (1 / 2)))
    (X : Ω → Path (HpJointState (1 / 2))) (hXm : Measurable X)
    (hXlaw : (P : Measure Ω).map X =
      ((μ.map huaPickrellReciprocalGraphPath) : Measure (Path (HpJointState (1 / 2))))) :
    (P : Measure Ω).map (hpJointFirstPath ∘ X) = (μ : Measure (Path (LP (1 / 2)))) := by
  rw [← Measure.map_map continuous_hpJointFirstPath.measurable hXm, hXlaw,
    ProbabilityMeasure.toMeasure_map, Measure.map_map continuous_hpJointFirstPath.measurable
      continuous_huaPickrellReciprocalGraphPath.measurable]
  have he : hpJointFirstPath ∘ huaPickrellReciprocalGraphPath = id :=
    funext hpJointFirstPath_graph
  rw [he, Measure.map_id]

/-- Under Assumption 1.7 the enhanced equation (70) implies the
unpenalized reciprocal weak equation on the same joint law and with
the same drivers. -/
theorem huaPickrellReciprocalWeakEquation_of_preExcess
    (s : ℂ) (μ : PathLaw (LP (1 / 2))) (hAssumption : assumption17 μ)
    (hPre : huaPickrellReciprocalPreExcessWeakEquation s μ) :
    solvesSDE (μ.map huaPickrellReciprocalGraphPath) Prod.snd
      (fun v i => Real.sqrt 2 * v.2 i) (hpJointDrift s) := by
  obtain ⟨Ω, mΩ, P, F, X, B, hXm, hXlaw, hXa, hCoordAdapted, hB, hInt, hIt⟩ := hPre
  let Z := hpJointCanonicalPath ∘ X
  have hZm : Measurable Z := continuous_hpJointCanonicalPath.measurable.comp hXm
  have hZa : ∀ t, @Measurable Ω Upsilon (F t) (borel Upsilon) (fun ω => Z ω t) :=
    fun t => continuous_hpJointCanonicalState.borel_measurable.comp (hXa t)
  have hFirst := hpJointFirstPath_law P μ X hXm hXlaw
  have hΓ (ω : Ω) (t : Time) : gammaHP (X ω t).1.1 = (Z ω t).val.2.2.1 := by
    have h := gammaHP_signedCanonicalHomeomorph (Z ω t)
    change gammaHP (signedCanonicalHomeomorph
      (signedCanonicalHomeomorph.symm (X ω t).1)).1 = _ at h
    simpa only [Homeomorph.apply_symm_apply] using h
  have hGraph : ∀ᵐ ω ∂(P : Measure Ω), X ω = huaPickrellReciprocalGraphPath (hpJointFirstPath (X ω)) :=
    ae_of_ae_map hXm.aemeasurable (hXlaw.symm ▸ ae_huaPickrell_joint_canonical_graph μ)
  have hRanks : ∀ᵐ ω ∂(P : Measure Ω), ∀ t, (X ω t).2 = signedParticle (Z ω t) :=
    hGraph.mono fun ω h t => congrArg (fun q : Path (HpJointState (1 / 2)) => (q t).2) h
  have hStrictμ : ∀ᵐ p ∂(μ : Measure (Path (LP (1 / 2)))), ∀ t,
      strictPositive (signedCanonicalHomeomorph.symm (p t)).val.1 := by
    obtain ⟨roots, hRoots⟩ := hAssumption
    exact hRoots.mono fun _ h t => strictPositive_hpCanonical_of_labels (h.1 t)
  have hStrictZ : ∀ᵐ ω ∂(P : Measure Ω), ∀ t, strictPositive (Z ω t).val.1 :=
    ae_of_ae_map (continuous_hpJointFirstPath.measurable.comp hXm).aemeasurable
      (hFirst.symm ▸ hStrictμ)
  have hDrift : ∀ᵐ ω ∂(P : Measure Ω), ∀ i t,
      hpJointPreExcessDrift s (X ω t) i = hpEnhancedReciprocalDrift s (Z ω t) i := by
    filter_upwards [hRanks] with ω hω i t
    rw [hpJointPreExcessDrift, hpJointDrift, hω t, hΓ ω t]
    rfl
  have hZInt : ∀ᵐ ω ∂(P : Measure Ω), ∀ (i : ℕ) (T : Time), IntervalIntegrable
      (fun r : ℝ => hpEnhancedReciprocalDrift s (Z ω r.toNNReal) (.inr i)) volume 0 (T : ℝ) := by
    filter_upwards [hInt, hDrift] with ω hi he i T
    simpa only [he] using hi (.inr i) T
  have hZIt : hpPositiveEnhancedDyadicEquation (P : Measure Ω) B Z s := by
    intro i T
    apply (hIt (.inr i) T).congr
    · intro n
      filter_upwards [hRanks] with ω hω
      simp only [itoSum, hpReciprocalNoise, hω, signedParticle]
    · filter_upwards [hRanks, hDrift] with ω hω hd
      simp only [hω, signedParticle, hd]
  have hMass := ae_hpSquareMass_all_timeIntegrals_eq_zero_of_enhanced_dyadic hB Z hZm hZa s
    hStrictZ hZInt hZIt
  have hEqual (ω : Ω) (hω : ∀ T, timeIntegral (fun t => hpSquareMassExcess (Z ω t)) T = 0)
      (i : ZeroIndex) (T : Time) :
      (fun r : ℝ => hpJointPreExcessDrift s (X ω r.toNNReal) i) =ᵐ[volume.restrict (Ioc 0 (T : ℝ))]
        (fun r : ℝ => hpJointDrift s (X ω r.toNNReal) i) := by
    filter_upwards [hpSquareMass_ae_exact_of_timeIntegral_eq_zero (Z ω) T (hω T)] with r hr
    have hz : hpSquareMassExcess (Z ω r.toNNReal) = 0 := sub_eq_zero.mpr hr
    change hpJointDrift s (X ω r.toNNReal) i +
      2 * (hpSquareMassExcess (Z ω r.toNNReal) / (X ω r.toNNReal).2 i) = _
    simp only [hz, zero_div, mul_zero, add_zero]
  refine ⟨Ω, mΩ, P, F, X, B, hXm, hXlaw, hXa, hCoordAdapted, hB, ?_, ?_⟩
  · filter_upwards [hInt, hMass] with ω hi hm i T
    apply intervalIntegrable_timeExtension (g := fun t => hpJointDrift s (X ω t) i) _ 0 T
    intro t
    apply (hi i (t : ℝ)).congr_ae
    rw [uIoc_of_le t.coe_nonneg]
    exact hEqual ω hm i t
  · intro i T
    apply (hIt i T).congr_right
    filter_upwards [hMass] with ω hm
    unfold timeIntegral
    rw [intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le T.coe_nonneg,
      integral_congr_ae (hEqual ω hm i T)]

/-- Proposition 1.8 with its exact Assumption 1.7. The sole remaining
stochastic premise is the pre-excess weak equation (70) on the
canonical joint law. -/
theorem proposition18_of_huaPickrellReciprocalPreExcessWeakEquation
    (s : ℂ) (μ : PathLaw (LP (1 / 2)))
    (hPre : assumption17 μ → huaPickrellReciprocalPreExcessWeakEquation s μ) :
    proposition18 s (1 / 2) μ := by
  intro hAssumption M hM
  exact ⟨huaPickrell_gammaEquation_of_isSPDEMartingale s hM,
    μ.map huaPickrellReciprocalGraphPath, huaPickrellReciprocalGraphLaw μ hAssumption,
    huaPickrellReciprocalWeakEquation_of_preExcess s μ hAssumption (hPre hAssumption)⟩

end GLNSpde
