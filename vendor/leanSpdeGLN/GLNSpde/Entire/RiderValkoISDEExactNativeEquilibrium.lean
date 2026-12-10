import GLNSpde.Entire.RiderValkoISDETheorem16
import ISDE.InverseBesselEquilibrium

/-! Exact static identification of the physical Rider–Valkó equilibrium at
the pinned half-Gram kernel scale. -/

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace GLNSpde
open Draft

/-- Transfer the native labelled factorial moment identities and exact trace
through the receiving enhanced-state homeomorphism. -/
theorem inverseBesselStateLaw_of_isInverseBesselAt (a ν : ℝ)
    (M : ProbabilityMeasure ISDE.OmegaPlus)
    (hD : ISDE.IsInverseBesselAt a ν (ISDE.particleLaw M))
    (hMass : ∀ᵐ w ∂M.toMeasure, ISDE.MassIsExact w) (K : ℝ → ℝ → ℝ)
    (hK : ∀ x y : ℝ, 0 < x → 0 < y → K x y = ISDE.inverseBesselKernelAt a ν x y) :
    inverseBesselStateLaw K (M.map positiveISDEOmegaHomeomorph.symm) := by
  let E := positiveISDEOmegaHomeomorph.symm
  have hStrict : ∀ᵐ w ∂M.toMeasure, ISDE.IsStrict (ISDE.particles w) := by
    apply ae_of_ae_map ISDE.continuous_particles.measurable.aemeasurable
    change ∀ᵐ x ∂(ISDE.particleLaw M).toMeasure, ISDE.IsStrict x
    exact hD.1.mono fun _ hx => hx.1
  constructor
  · change isDPP (M.toMeasure.map E) (Ioi 0) (fun v => v.1.1) K
    constructor
    · change ∀ᵐ v ∂M.toMeasure.map E, ∀ i j, v.1.1 i ∈ Ioi 0 → v.1.1 i = v.1.1 j → i = j
      rw [E.measurableEmbedding.ae_map_iff]
      exact hStrict.mono fun _ hw _ _ _ hij => hw.1.injective hij
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let A : Set (Fin (k+1) → ℝ) := {q | ∀ i, 0 < q i}
    have hA : MeasurableSet A := by
      rw [show A = ⋂ i, {q : Fin (k+1) → ℝ | 0 < q i} from by ext q; simp [A]]
      exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioi
    have hdet : correlationDeterminant K =ᵐ[(volume : Measure (Fin (k+1) → ℝ)).restrict A]
        ISDE.inverseBesselCorrelationAt a ν := by
      filter_upwards [ae_restrict_mem hA] with q hq
      unfold correlationDeterminant ISDE.inverseBesselCorrelationAt
      congr 1
      ext i j
      exact hK (q i) (q j) (hq i) (hq j)
    obtain ⟨hnonneg, hcorr⟩ := hD.2 k
    rw [← volume_pi]
    refine ⟨?_, ?_⟩
    · filter_upwards [hdet, hnonneg] with q hq hnq
      exact hq ▸ hnq
    intro f hf
    let : Countable (Fin (k+1) ↪ ℕ) := Function.Embedding.coe_injective.countable
    let F (x : ISDE.WPlus) := ∑' e : Fin (k+1) ↪ ℕ, f (fun i => x.val (e i))
    have hF : Measurable F :=
      Measurable.tsum fun e => hf.comp (Measurable.of_eval fun i =>
        (measurable_pi_apply (e i)).comp measurable_subtype_coe)
    have hmap :
        (∫⁻ w, F (ISDE.particles w) ∂M.toMeasure) = ∫⁻ x, F x ∂(ISDE.particleLaw M).toMeasure :=
      (lintegral_map hF ISDE.continuous_particles.measurable).symm
    rw [E.measurableEmbedding.lintegral_map]
    calc
      _ = ∫⁻ w, F (ISDE.particles w) ∂M.toMeasure := by
        apply lintegral_congr_ae
        filter_upwards [hStrict] with w hw
        apply tsum_congr
        intro e
        exact ite_eq_left (fun i => hw.2 (e i))
      _ = _ := hmap
      _ = _ := (hcorr f hf).trans (lintegral_congr_ae (hdet.symm.mono fun q h =>
        congrArg (fun c => f q * ENNReal.ofReal c) h))
  · change ∀ᵐ v ∂M.toMeasure.map E, v.1.2 = ∑' i, v.1.1 i
    rw [E.measurableEmbedding.ae_map_iff]
    exact hMass.mono fun _ hw => hw.symm

/-- The physical half-Gram equilibrium has exactly the pinned scale-four
factorial moments and exact trace in the receiving carrier. -/
theorem riderValkoISDEEquilibriumKernelBridge_native (ν : ℝ) (hν : -1 < ν) :
    RiderValkoISDEEquilibriumKernelBridge ν hν (ISDE.inverseBesselKernel ν) :=
  inverseBesselStateLaw_of_isInverseBesselAt 4 ν _ ((ISDE.isInverseBesselAt_four_iff _ _).2
    (ISDE.inverseLaguerreBoundaryHalfGramEquilibrium_isInverseBessel ν hν))
    (ISDE.ae_exactMass_inverseLaguerreBoundaryHalfGramEquilibrium ν hν) _ (fun _ _ _ _ => rfl)

/-- The complete Rider–Valkó branch at the actual physical kernel. -/
theorem theorem16RiderValko_nativeScaleFour (ν : ℝ) :
    theorem16RiderValko ν (ISDE.inverseBesselKernel ν) :=
  theorem16RiderValko_of_equilibriumKernelBridge ν _
    (riderValkoISDEEquilibriumKernelBridge_native ν)

end GLNSpde
