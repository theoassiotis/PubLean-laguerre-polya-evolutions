import GLNSpde.Entire.RiderValkoISDEExactNativeEquilibrium
import GLNSpde.Entire.RiderValkoISDEKernelScaleComparison

/-! Dilation evidence for the two inverse-Bessel kernel normalizations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace GLNSpde
open Draft

/-- The native common dilation in receiving coordinates. -/
def riderValkoEnhancedDilation (c : ℝ≥0) (v : UpsilonPlus) : UpsilonPlus :=
  positiveStateOfISDEOmega (ISDE.dilateEnhanced c (positiveISDEOmega v))

theorem continuous_riderValkoEnhancedDilation (c : ℝ≥0) :
    Continuous (riderValkoEnhancedDilation c) :=
  positiveISDEOmegaHomeomorph.symm.continuous.comp
    ((ISDE.continuous_dilateEnhanced c).comp positiveISDEOmegaHomeomorph.continuous)

theorem riderValkoEnhancedDilation_particles (c : ℝ≥0) (v : UpsilonPlus) (i : ℕ) :
    (riderValkoEnhancedDilation c v).1.1 i = (c : ℝ) * v.1.1 i := rfl

theorem riderValkoEnhancedDilation_trace (c : ℝ≥0) (v : UpsilonPlus) :
    (riderValkoEnhancedDilation c v).1.2 = (c : ℝ) * v.1.2 := rfl

private theorem dilateEnhanced_two_comp_half :
    ISDE.dilateEnhanced 2 ∘ ISDE.dilateEnhanced (1 / 2) = id := by
  funext w
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext i
    change (2 : ℝ) * ((1 / 2) * (ISDE.particles w).val i) = (ISDE.particles w).val i
    ring
  · apply NNReal.coe_injective
    change (2 : ℝ) * ((1 / 2) * (ISDE.gamma w : ℝ)) = (ISDE.gamma w : ℝ)
    ring

/-- The coherent factor-two inverse-Wishart law is exactly the doubled
physical half-Gram equilibrium, including the enhanced trace. -/
theorem riderValkoISDENativeHalfGramStateLaw_map_double_eq_native (ν : ℝ) (hν : -1 < ν) :
    (riderValkoISDENativeHalfGramStateLaw ν hν).map (riderValkoEnhancedDilation 2) =
      (ISDE.nativeInverseLaguerrePositiveBoundary (⟨ν,hν⟩ : OV.Ensembles.ILParameter)).map
        positiveISDEOmegaHomeomorph.symm := by
  let η : OV.Ensembles.ILParameter := ⟨ν,hν⟩
  let M := ISDE.inverseLaguerreBoundaryHalfGramEquilibrium ν hν
  let P := ISDE.nativeInverseLaguerrePositiveBoundary η
  let E := positiveISDEOmegaHomeomorph.symm
  have hM : M = P.map (ISDE.dilateEnhanced (1 / 2)) :=
    ISDE.inverseLaguerreBoundaryHalfGramEquilibrium_eq_native_halfDilation η
  have hD : riderValkoEnhancedDilation 2 ∘ E = E ∘ ISDE.dilateEnhanced 2 := by
    funext w
    change positiveStateOfISDEOmega (ISDE.dilateEnhanced 2
      (positiveISDEOmega (positiveStateOfISDEOmega w))) = _
    rw [positiveISDEOmega_inverse]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  change (M.toMeasure.map E).map (riderValkoEnhancedDilation 2) = P.toMeasure.map E
  rw [Measure.map_map (continuous_riderValkoEnhancedDilation 2).measurable E.measurable,
    hD, ← Measure.map_map E.measurable (ISDE.continuous_dilateEnhanced 2).measurable, hM]
  change ((P.toMeasure.map (ISDE.dilateEnhanced (1/2))).map (ISDE.dilateEnhanced 2)).map E =
    P.toMeasure.map E
  rw [Measure.map_map (ISDE.continuous_dilateEnhanced 2).measurable
    (ISDE.continuous_dilateEnhanced (1/2)).measurable, dilateEnhanced_two_comp_half, Measure.map_id]

/-- The doubled receiving state law has the scale-eight factorial moments
and its own exact trace. -/
theorem riderValkoISDEDoubledHalfGramStateLaw_specifies_scaleEight (ν : ℝ) (hν : -1 < ν) :
    inverseBesselStateLaw (inverseBesselKernelFromISDE ν)
      ((riderValkoISDENativeHalfGramStateLaw ν hν).map (riderValkoEnhancedDilation 2)) := by
  rw [riderValkoISDENativeHalfGramStateLaw_map_double_eq_native]
  let η : OV.Ensembles.ILParameter := ⟨ν,hν⟩
  exact inverseBesselStateLaw_of_isInverseBesselAt 8 ν _
    (ISDE.nativeInverseWishartBoundary_isInverseBesselAt_eight η)
    (ISDE.ae_exactMass_nativeInverseLaguerrePositiveBoundary η) _
    (fun _ _ hx hy => inverseBesselKernelFromISDE_eq_eight ν hx hy)

/-- The physical half-Gram equilibrium and the coherent law at the
doubled scale are distinct enhanced probabilities. -/
theorem riderValkoISDENativeHalfGramStateLaw_ne_double (ν : ℝ) (hν : -1 < ν) :
    riderValkoISDENativeHalfGramStateLaw ν hν ≠
      (riderValkoISDENativeHalfGramStateLaw ν hν).map (riderValkoEnhancedDilation 2) := by
  rw [riderValkoISDENativeHalfGramStateLaw_map_double_eq_native]
  let η : OV.Ensembles.ILParameter := ⟨ν,hν⟩
  let M := ISDE.inverseLaguerreBoundaryHalfGramEquilibrium ν hν
  let P := ISDE.nativeInverseLaguerrePositiveBoundary η
  let E := positiveISDEOmegaHomeomorph.symm
  have hW : ISDE.NativeInverseWishartBesselIdentification η :=
    ⟨ISDE.nativeInverseWishartBoundary_isInverseBesselAt_eight η,
      ISDE.ae_exactMass_nativeInverseLaguerrePositiveBoundary η⟩
  have hne : M ≠ P := ISDE.halfGramBoundary_ne_native_of_description (η := η)
    (fun n => ISDE.complexDufresneInverseLaguerreAt ν (n+1) (Nat.succ_pos n) hν) hW
  intro h
  have hMaps : M.toMeasure.map E = P.toMeasure.map E :=
    congrArg (fun p : ProbabilityMeasure UpsilonPlus => p.toMeasure) h
  exact hne (ProbabilityMeasure.toMeasure_injective (E.measurableEmbedding.map_injective hMaps))

private theorem isInverseBesselAt_of_receivingDPP (a ν : ℝ)
    (M : ProbabilityMeasure ISDE.OmegaPlus) (K : ℝ → ℝ → ℝ)
    (hK : ∀ x y : ℝ, 0 < x → 0 < y → K x y = ISDE.inverseBesselKernelAt a ν x y)
    (hSupport : ∀ᵐ x ∂(ISDE.particleLaw M).toMeasure,
      ISDE.IsStrict x ∧ Tendsto x.val atTop (𝓝 0))
    (hD : isDPP ((M.map positiveISDEOmegaHomeomorph.symm).toMeasure) (Ioi 0)
      (fun v => v.1.1) K) :
    ISDE.IsInverseBesselAt a ν (ISDE.particleLaw M) := by
  let E := positiveISDEOmegaHomeomorph.symm
  have hStrict : ∀ᵐ w ∂M.toMeasure, ISDE.IsStrict (ISDE.particles w) :=
    ae_of_ae_map ISDE.continuous_particles.measurable.aemeasurable
      (hSupport.mono fun _ hw => hw.1)
  refine ⟨hSupport, fun n => ?_⟩
  let A : Set (Fin (n+1) → ℝ) := {q | ∀ i, 0 < q i}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, {q : Fin (n+1) → ℝ | 0 < q i} from by ext q; simp [A]]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioi
  have hdet : correlationDeterminant K =ᵐ[(volume : Measure (Fin (n+1) → ℝ)).restrict A]
      ISDE.inverseBesselCorrelationAt a ν := by
    filter_upwards [ae_restrict_mem hA] with q hq
    unfold correlationDeterminant ISDE.inverseBesselCorrelationAt
    congr 1
    ext i j
    exact hK (q i) (q j) (hq i) (hq j)
  obtain ⟨hnonneg, hcorr⟩ := hD.2 (n+1) (Nat.succ_pos n)
  rw [← volume_pi] at hnonneg hcorr
  refine ⟨?_, ?_⟩
  · filter_upwards [hdet, hnonneg] with q hq hnon
    exact hq ▸ hnon
  intro f hf
  let : Countable (Fin (n+1) ↪ ℕ) := Function.Embedding.coe_injective.countable
  let F (x : ISDE.WPlus) := ∑' e : Fin (n+1) ↪ ℕ, f (fun i => x.val (e i))
  have hF : Measurable F :=
    Measurable.tsum fun e => hf.comp (Measurable.of_eval fun i =>
      (measurable_pi_apply (e i)).comp measurable_subtype_coe)
  let G (v : UpsilonPlus) := ∑' e : Fin (n+1) ↪ ℕ,
    if ∀ i, v.1.1 (e i) ∈ Ioi 0 then f (fun i => v.1.1 (e i)) else 0
  have hTest : (∫⁻ w, F (ISDE.particles w) ∂M.toMeasure) =
      ∫⁻ v, G v ∂M.toMeasure.map E := by
    rw [E.measurableEmbedding.lintegral_map]
    apply lintegral_congr_ae
    filter_upwards [hStrict] with w hw
    apply tsum_congr
    intro e
    exact (ite_eq_left (fun i => hw.2 (e i))).symm
  calc
    _ = ∫⁻ w, F (ISDE.particles w) ∂M.toMeasure :=
      lintegral_map hF ISDE.continuous_particles.measurable
    _ = _ := hTest
    _ = _ := (hcorr f hf).trans (lintegral_congr_ae (hdet.mono fun q h =>
      congrArg (fun c => f q * ENNReal.ofReal c) h))

/-- The alternate kernel specification would identify the physical
half-Gram limit with its distinct doubled law, by factorial-moment
uniqueness and the exact mass graph. -/
theorem riderValkoISDEEquilibriumKernelBridge_scaleEight_false (ν : ℝ) (hν : -1 < ν) :
    ¬ RiderValkoISDEEquilibriumKernelBridge ν hν (inverseBesselKernelFromISDE ν) := by
  intro h
  let η : OV.Ensembles.ILParameter := ⟨ν,hν⟩
  let M := ISDE.inverseLaguerreBoundaryHalfGramEquilibrium ν hν
  let P := ISDE.nativeInverseLaguerrePositiveBoundary η
  let E := positiveISDEOmegaHomeomorph.symm
  have hM₈ : ISDE.IsInverseBesselAt 8 ν (ISDE.particleLaw M) :=
    isInverseBesselAt_of_receivingDPP 8 ν M _ (fun _ _ hx hy =>
      inverseBesselKernelFromISDE_eq_eight ν hx hy)
      (ISDE.inverseLaguerreBoundaryHalfGramEquilibrium_isInverseBessel ν hν).1 h.1
  have hP₈ : ISDE.IsInverseBesselAt 8 ν (ISDE.particleLaw P) :=
    ISDE.nativeInverseWishartBoundary_isInverseBesselAt_eight η
  have hParticles : ISDE.particleLaw M = ISDE.particleLaw P :=
    ISDE.eq_of_isInverseBesselAt (by norm_num : (0 : ℝ) < 8) hν hM₈ hP₈
  have hMassM := ISDE.ae_exactMass_inverseLaguerreBoundaryHalfGramEquilibrium ν hν
  have hMassP := ISDE.ae_exactMass_nativeInverseLaguerrePositiveBoundary η
  have hMP : M = P := ISDE.isEquilibriumLift_unique ⟨hMassM,hParticles⟩ ⟨hMassP,rfl⟩
  apply riderValkoISDENativeHalfGramStateLaw_ne_double ν hν
  rw [riderValkoISDENativeHalfGramStateLaw_map_double_eq_native]
  exact congrArg (fun Q : ProbabilityMeasure ISDE.OmegaPlus => Q.map E) hMP

end GLNSpde
