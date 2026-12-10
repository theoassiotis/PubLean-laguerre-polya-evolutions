module

public import InverseWishart.FactorialMeasure
public import InverseWishart.MassDefect
public import InverseWishart.LaguerreSmallArgument
public import InverseWishart.Statements
public import InverseWishart.InfiniteParticles
public import InverseWishart.BesselDiagonalMass

/-! Combining the source's support and determinantal identification with actual spectral mixing. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical

namespace InverseWishart

open Draft

private theorem measurable_alphaPlus (i : ℕ) : Measurable (fun ω : Omega => alphaPlus ω i) :=
  (measurable_pi_apply i).comp <| measurable_fst.comp <| measurable_fst.comp measurable_subtype_coe

theorem measurableSet_omegaPlusZero : MeasurableSet omegaPlusZero := by
  have hm (i : ℕ) : Measurable (fun ω : Omega => alphaMinus ω i) :=
    (measurable_pi_apply i).comp <| measurable_snd.comp <| measurable_fst.comp measurable_subtype_coe
  have hγ : Measurable gamma1 :=
    measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)
  have hδ : Measurable delta :=
    measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)
  have hγ₂ : Measurable gamma2 :=
    (hδ.sub (Measurable.tsum fun i => (measurable_alphaPlus i).pow_const 2)).sub
      (Measurable.tsum fun i => (hm i).pow_const 2)
  have hs : MeasurableSet {ω : Omega | Summable (alphaPlus ω)} := by
    have he : {ω : Omega | Summable (alphaPlus ω)} =
        ⋃ k : ℕ, ⋂ n : ℕ, {ω : Omega | ∑ i ∈ Finset.range n, alphaPlus ω i ≤ (k : ℝ)} := by
      ext ω
      have hp (i : ℕ) : 0 ≤ alphaPlus ω i := ω.property.2.2.1 i
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
      constructor
      · intro hs
        obtain ⟨k, hk⟩ := exists_nat_ge (∑' i, alphaPlus ω i)
        exact ⟨k, fun n => (hs.sum_le_tsum _ (fun i _ => hp i)).trans hk⟩
      · rintro ⟨k, hk⟩
        exact summable_of_sum_range_le hp hk
    rw [he]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
      measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_alphaPlus i) measurable_const
  have hn : MeasurableSet {ω : Omega | ∀ i, alphaMinus ω i = 0} := by
    rw [show {ω : Omega | ∀ i, alphaMinus ω i = 0} =
      ⋂ i, {ω : Omega | alphaMinus ω i = 0} from by ext; simp]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hm i) measurable_const
  have hp : MeasurableSet {ω : Omega | ∀ i, 0 < alphaPlus ω i} := by
    rw [show {ω : Omega | ∀ i, 0 < alphaPlus ω i} =
      ⋂ i, {ω : Omega | 0 < alphaPlus ω i} from by ext; simp]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_alphaPlus i)
  exact hn.inter (hp.inter ((measurableSet_eq_fun hγ₂ measurable_const).inter
    (hs.inter (measurableSet_eq_fun hγ (Measurable.tsum measurable_alphaPlus)))))

/-- The two conclusions of Theorem 1.6 for the actual pushforward of a matrix recovery map. -/
theorem inverseWishart_recovered_law (hW : FiniteWeylFormula) (hK : LaguerreHardEdgeLimit)
    (hS : LaguerreIntermediateWavefunctionBounds) {ν : ℝ} (hν : -1 < ν)
    {M : ProbabilityMeasure InfiniteHermitian} (hM : IsInverseWishart ν M)
    {r : InfiniteHermitian → Omega} (hr : Measurable r)
    (hrec : ∀ᵐ A ∂(M : Measure InfiniteHermitian), Recovers A (r A))
    {m : ProbabilityMeasure Omega} (hmap : (M : Measure InfiniteHermitian).map r = (m : Measure Omega)) :
    (m : Measure Omega) omegaPlusZero = 1 ∧ HasDeterminantalPositiveSpectrum m (inverseBesselKernel ν) := by
  have hD := hasDeterminantalPositiveSpectrum_of_hardEdge hW hK hν hM hr hrec hmap
  have hp := recovered_alphaPlus_pos_of_besselMass hW hK besselDiagonalMassDiverges hν hM hr hrec hmap
  have hsmall := uniformSmallParticles_of_wavefunctionBounds (laguerreWavefunctionBounds_of_intermediate hS)
  have hMass := recovered_massDefects_eq_zero hW hsmall hν hM hr hrec
  have hP : ∀ᵐ A ∂(M : Measure InfiniteHermitian), ∀ i, 0 < alphaPlus (r A) i :=
    (Measure.tendsto_ae_map hr.aemeasurable).eventually (hmap.symm ▸ hp)
  have hmem : ∀ᵐ A ∂(M : Measure InfiniteHermitian), r A ∈ omegaPlusZero := by
    filter_upwards [hMass, hP] with A hA hAp
    exact ⟨hA.1, hAp, hA.2⟩
  refine ⟨?_, hD⟩
  rw [← hmap, Measure.map_apply hr measurableSet_omegaPlusZero]
  exact ((ae_iff_measure_eq (measurableSet_omegaPlusZero.preimage hr).nullMeasurableSet).mp
    hmem).trans measure_univ

/-- Theorem 1.6 conditional on the remaining external inputs. The same mixing measure
supplied by the ergodic approximation satisfies both source conclusions. -/
theorem theorem1_6_of_inputs (hE : InverseWishartExistence)
    (hI : ∀ ν : ℝ, -1 < ν → ∀ M : ProbabilityMeasure InfiniteHermitian, IsInverseWishart ν M →
      UnitarilyInvariant (M : Measure InfiniteHermitian))
    (hC : OVClassification) (hR : OVErgodicApproximation)
    (hW : FiniteWeylFormula) (hK : LaguerreHardEdgeLimit)
    (hS : LaguerreIntermediateWavefunctionBounds) : Theorem1_6 := by
  intro ν hν
  obtain ⟨M, hM, _⟩ := hE ν hν
  obtain ⟨κ, hκ, _⟩ := hC.1
  obtain ⟨m, hm, hmu, r, hr, hrec, hmap⟩ := hR κ hκ M (hI ν hν M hM)
  exact ⟨M, hM, κ, hκ, m, hm, hmu, inverseWishart_recovered_law hW hK hS hν hM hr hrec hmap⟩

end InverseWishart
