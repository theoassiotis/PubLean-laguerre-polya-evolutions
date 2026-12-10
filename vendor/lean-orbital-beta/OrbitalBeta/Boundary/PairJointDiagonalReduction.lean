module

public import OrbitalBeta.Foundations.CoherentDiagonalExchangeability
public import OrbitalBeta.Foundations.ExchangeablePairLaws
public import OrbitalBeta.Boundary.JointDiagonalCharacteristic





@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace OrbitalBeta
open Draft Foundations

/-- The actual two-coordinate asymptotic obligation, with all real Fourier
vectors displayed. This definition does not supply the analytic limit. -/
def OrbitalPairFourierLimit (t : PositiveTheta) : Prop :=
  ∀ (a : Draft.Array) (ω : Omega), OVLimit a ω → ∀ z : Fin 2 → ℝ,
    Tendsto (fun N => orbitalPrefixJointFourier t a 1 N z) atTop
      (𝓝 (∏ i, characteristic ω (.finite t) (z i)))

theorem coherent_diagonalLaw_eq_iid_of_firstPair
    (t : PositiveTheta) (M : Draft.Law) (hM : Coherent (dixonAnderson (.finite t)) M)
    (ω : Omega)
    (hpair : (prefixJointDiagonalLaw M 1 : Measure (Fin 2 → ℝ)) =
      Measure.pi (fun _ : Fin 2 => finiteDiagonalLaw t ω)) :
    diagonalLaw M = iidDiagonalLaw t ω := by
  apply measure_eq_infinitePi_of_swap_invariant_first_pair_product
    (diagonalLaw M) (finiteDiagonalLaw t ω)
    (coherent_diagonalLaw_map_swap t M hM)
  have hi : Measure.map (initialCoordinates 1) (diagonalLaw M) =
      Measure.pi (fun _ : Fin 2 => finiteDiagonalLaw t ω) := by
    rw [map_initialCoordinates_diagonalLaw, ← prefixJointDiagonalLaw_eq_map]
    exact hpair
  have hm := congrArg (Measure.map (fun x : Fin 2 → ℝ => (x 0, x 1))) hi
  rw [Measure.map_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
    (measurable_initialCoordinates 1)] at hm
  change Measure.map (fun x : ℕ → ℝ => (x 0, x 1)) (diagonalLaw M) = _ at hm
  refine hm.trans ?_
  exact (measurePreserving_piFinTwo (fun _ : Fin 2 => finiteDiagonalLaw t ω)).map_eq

theorem orbitalJointDiagonalLimit_of_pairFourier
    (t : PositiveTheta) (hpair : OrbitalPairFourierLimit t) :
    OrbitalJointDiagonalLimit t := by
  intro a ω hω k
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ, _hρ, hnsρ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨M, hM, ψ, hψ, hlim⟩ :=
    exists_coherent_orbitalPrefix_subsubsequence t hω (ns ∘ ρ) hnsρ
  have hfirst : (prefixJointDiagonalLaw M 1 : Measure (Fin 2 → ℝ)) =
      Measure.pi (fun _ : Fin 2 => finiteDiagonalLaw t ω) := by
    have hd := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n => orbitalPrefixAt (.finite t) a 1 ((ns ∘ ρ) (ψ n)))
      (arrayPrefixLaw M 1) (hlim 1) (continuous_prefixDiagonalVector 1)
    apply Measure.ext_of_charFunDual
    funext L
    let z : Fin 2 → ℝ := fun i => L (Pi.single i 1)
    have hw := tendsto_jointDiagonalFourier_of_tendsto hd z
    have hp := (hpair a ω hω z).comp (hnsρ.comp hψ).tendsto_atTop
    have hu := tendsto_nhds_unique hw hp
    rw [← jointDiagonalLinearForm_coefficients L]
    exact hu.trans (jointDiagonalFourier_finiteDiagonalLaw_pi t ω z).symm
  have hiid := coherent_diagonalLaw_eq_iid_of_firstPair t M hM ω hfirst
  have heq : prefixJointDiagonalLaw M k =
      (Measure.pi (fun _ : Fin (k+1) => finiteDiagonalLaw t ω)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [prefixJointDiagonalLaw_eq_map, ← map_initialCoordinates_diagonalLaw, hiid,
      map_initialCoordinates_iidDiagonalLaw, Measure.coe_toProbabilityMeasure]
  have hd := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => orbitalPrefixAt (.finite t) a k ((ns ∘ ρ) (ψ n)))
    (arrayPrefixLaw M k) (hlim k) (continuous_prefixDiagonalVector k)
  change Tendsto _ atTop (𝓝 (prefixJointDiagonalLaw M k)) at hd
  rw [heq] at hd
  refine ⟨ρ ∘ ψ, ?_⟩
  simpa only [Function.comp_apply] using hd

theorem orbitalJointFourierLimit_of_pairFourier
    (t : PositiveTheta) (hpair : OrbitalPairFourierLimit t) :
    OrbitalJointFourierLimit t :=
  orbitalJointFourierLimit_of_diagonal t (orbitalJointDiagonalLimit_of_pairFourier t hpair)

theorem orbitalJointFourierLimit_iff_pairFourier (t : PositiveTheta) :
    OrbitalJointFourierLimit t ↔ OrbitalPairFourierLimit t :=
  ⟨fun h a ω hω z => h a ω hω 1 z, orbitalJointFourierLimit_of_pairFourier t⟩

end OrbitalBeta
