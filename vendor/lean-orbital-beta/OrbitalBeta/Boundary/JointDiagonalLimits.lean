module

public import OrbitalBeta.Foundations.JointDiagonalVector
public import OrbitalBeta.Foundations.InitialSegmentLaw
public import OrbitalBeta.Boundary.OrbitalSubsequenceDiagonals
public import OrbitalBeta.Boundary.InfinityClassification

/-! Exact remaining joint-limit input and its consequences. The input is a
proposition, not a supplied theorem: it is the joint finite-dimensional
convergence required from the paper's Bessel asymptotics. All scalar limits,
coherent subsequential constructions and prefix observables used below are
the actual checked ones. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta
open Draft Foundations

/-- The analytic joint-limit obligation, with every finite coordinate and
the actual product of scalar Gaussian/Gamma laws displayed. -/
def OrbitalJointDiagonalLimit (t : PositiveTheta) : Prop :=
  ∀ (a : Draft.Array) (ω : Omega), OVLimit a ω → ∀ k,
    Tendsto (fun N => (orbitalPrefixAt (.finite t) a k N).map (prefixDiagonalVector k))
      atTop (𝓝 ((Measure.pi (fun _ : Fin (k+1) => finiteDiagonalLaw t ω)).toProbabilityMeasure))

theorem jointDiagonalLaw_of_orbitalPrefixAt_convergence (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω)
    (M : Draft.Law) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : ∀ k, Tendsto (fun n => orbitalPrefixAt (.finite t) a k (φ n)) atTop
      (𝓝 (arrayPrefixLaw M k))) :
    diagonalLaw M = iidDiagonalLaw t ω := by
  apply measure_eq_of_initialCoordinates
  intro k
  rw [map_initialCoordinates_diagonalLaw, map_initialCoordinates_iidDiagonalLaw]
  have hactual := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => orbitalPrefixAt (.finite t) a k (φ n)) (arrayPrefixLaw M k) (hlim k)
    (continuous_prefixDiagonalVector k)
  have hproduct := (hjoint a ω hω k).comp hφ.tendsto_atTop
  have heq := congrArg (fun μ : ProbabilityMeasure (Fin (k+1) → ℝ) =>
    (μ : Measure (Fin (k+1) → ℝ))) (tendsto_nhds_unique hactual hproduct)
  change (prefixJointDiagonalLaw M k : Measure (Fin (k+1) → ℝ)) = _ at heq
  simpa only [prefixJointDiagonalLaw_eq_map, Measure.coe_toProbabilityMeasure] using heq

/-- The joint-limit input and the already proved extremal orbital
approximation supply the full iid-law assertion for each extremal law
having a specified almost-sure O-V parameter. -/
theorem extremal_jointDiagonalLaw_of_orbitalJointDiagonalLimit
    (t : PositiveTheta) (hjoint : OrbitalJointDiagonalLimit t)
    (M : Draft.Law) (hM : Extremal (dixonAnderson (.finite t)) M)
    (ω : Omega) (hω : ∀ᵐ a ∂(M : Measure Draft.Array), OVLimit a ω) :
    diagonalLaw M = iidDiagonalLaw t ω := by
  obtain ⟨a, ha, hlim⟩ :=
    (hω.and (extremal_orbitalPrefixLaw_ae_tendsto (.finite t) M hM)).exists
  apply jointDiagonalLaw_of_orbitalPrefixAt_convergence t hjoint ha M strictMono_id
  intro k
  apply (tendsto_add_atTop_iff_nat k).mp
  simpa only [id_eq, Nat.add_comm, orbitalPrefixAt_add] using hlim k

/-- Every parameter has an actual coherent array-law candidate with the
prescribed full iid diagonal law, conditional on the displayed joint-limit
input. This statement does not itself assert extremality or uniqueness. -/
theorem exists_coherent_iidDiagonalLaw_of_orbitalJointDiagonalLimit
    (t : PositiveTheta) (hjoint : OrbitalJointDiagonalLimit t) (ω : Omega) :
    ∃ M : Draft.Law, Coherent (dixonAnderson (.finite t)) M ∧
      diagonalLaw M = iidDiagonalLaw t ω := by
  obtain ⟨M, hM, φ, hφ, hlim⟩ :=
    exists_coherent_orbitalPrefix_subsequence t (infinityArray_ovLimit ω)
  exact ⟨M, hM, jointDiagonalLaw_of_orbitalPrefixAt_convergence t hjoint
    (infinityArray_ovLimit ω) M hφ hlim⟩

end OrbitalBeta
