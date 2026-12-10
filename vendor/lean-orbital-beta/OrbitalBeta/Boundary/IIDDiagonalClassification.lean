module

public import OrbitalBeta.Boundary.JointDiagonalLimits
public import OrbitalBeta.Boundary.JointDiagonalExtremality
public import OrbitalBeta.Boundary.FinitePureMeasurableLimit
public import OrbitalBeta.Boundary.OrbitalSubsubsequence
public import OrbitalBeta.Foundations.GammaSeries

/-! A narrower, acyclic boundary construction: only uniqueness among coherent
laws with the SAME specified iid diagonal law is needed. This module is
conditional; it supplies neither the joint limit nor restricted uniqueness. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta
open Draft Foundations

/-- Restricted uniqueness for coherent laws with a common specified iid
WHOLE diagonal law. This makes no claim about arbitrary diagonal laws. -/
def CoherentIIDDiagonalUnique (t : PositiveTheta) : Prop :=
  ∀ (ω : Omega) (P Q : Draft.Law), Coherent (dixonAnderson (.finite t)) P →
    Coherent (dixonAnderson (.finite t)) Q →
      diagonalLaw P = iidDiagonalLaw t ω → diagonalLaw Q = iidDiagonalLaw t ω → P = Q

theorem extremal_of_iid_diagonalLaw_of_restricted_unique
    (t : PositiveTheta) (hu : CoherentIIDDiagonalUnique t)
    (hiid : ∀ (P : Draft.Law), Extremal (dixonAnderson (.finite t)) P →
      ∀ η : Omega, (∀ᵐ b ∂(P : Measure Draft.Array), OVLimit b η) →
        diagonalLaw P = iidDiagonalLaw t η)
    (M : Draft.Law) (hM : Coherent (dixonAnderson (.finite t)) M)
    (ω : Omega) (hdiag : diagonalLaw M = iidDiagonalLaw t ω) :
    Extremal (dixonAnderson (.finite t)) M := by
  have hν := coherent_ovBoundaryLaw_eq_dirac_of_iid_diagonalLaw t hiid M hM ω hdiag
  have hω : ∀ᵐ a ∂(M : Measure Draft.Array), ovBoundary a = ω := by
    apply ae_of_ae_map (μ := (M : Measure Draft.Array))
      (p := fun η => η = ω) measurable_ovBoundary.aemeasurable
    rw [hν]
    simp
  obtain ⟨a, ha, hQa, hωa⟩ :=
    ((extremal_tailConditionalArrayLaw_ae (.finite t) M hM).and
      ((coherent_tailConditionalArrayLaw_jointDiagonalLaw_ae_of_extremal t hiid M hM).and hω)).exists
  have hMQ : M = tailConditionalArrayLaw M a :=
    hu ω _ _ hM ha.1 hdiag (by simpa only [hωa] using hQa)
  rwa [hMQ]

theorem existsUnique_coherent_iidDiagonalLaw_of_restricted_unique (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentIIDDiagonalUnique t)
    (ω : Omega) :
    ∃! M : Draft.Law, Coherent (dixonAnderson (.finite t)) M ∧
      diagonalLaw M = iidDiagonalLaw t ω := by
  obtain ⟨M, hM, hd⟩ := exists_coherent_iidDiagonalLaw_of_orbitalJointDiagonalLimit t hjoint ω
  exact ⟨M, ⟨hM, hd⟩, fun P hP => hinj ω P M hP.1 hM hP.2 hd⟩

def pureOfIIDDiagonalInputs (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentIIDDiagonalUnique t)
    (ω : Omega) : Draft.Law :=
  (existsUnique_coherent_iidDiagonalLaw_of_restricted_unique t hjoint hinj ω).choose

theorem pureOfIIDDiagonalInputs_spec (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentIIDDiagonalUnique t)
    (ω : Omega) :
    Coherent (dixonAnderson (.finite t)) (pureOfIIDDiagonalInputs t hjoint hinj ω) ∧
      diagonalLaw (pureOfIIDDiagonalInputs t hjoint hinj ω) = iidDiagonalLaw t ω :=
  (existsUnique_coherent_iidDiagonalLaw_of_restricted_unique t hjoint hinj ω).choose_spec.1

theorem classification_of_iidDiagonalInputs (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentIIDDiagonalUnique t) :
    Classification (.finite t) (dixonAnderson (.finite t))
      (pureOfIIDDiagonalInputs t hjoint hinj) := by
  let pure := pureOfIIDDiagonalInputs t hjoint hinj
  have hs := pureOfIIDDiagonalInputs_spec t hjoint hinj
  have hext (ω : Omega) : Extremal (dixonAnderson (.finite t)) (pure ω) :=
    extremal_of_iid_diagonalLaw_of_restricted_unique t hinj
      (extremal_jointDiagonalLaw_of_orbitalJointDiagonalLimit t hjoint)
      (pure ω) (hs ω).1 ω (hs ω).2
  refine ⟨hext, ?_, ?_, ?_, ?_⟩
  · intro ω η h
    apply finiteDiagonalLaw_injective t
    exact (map_diagonal_eq_finiteDiagonalLaw_of_diagonalLaw_eq t ω (pure ω) (hs ω).2 0).symm.trans
      ((congrArg (fun M : Draft.Law =>
        Measure.map (fun a : Draft.Array => diagonal a 0) (M : Measure Draft.Array)) h).trans
        (map_diagonal_eq_finiteDiagonalLaw_of_diagonalLaw_eq t η (pure η) (hs η).2 0))
  · intro M hM
    obtain ⟨ω, hω, _⟩ := extremal_finite_unique_ov_parameter t M hM
    exact ⟨ω, hinj ω _ _ (hs ω).1 hM.1 (hs ω).2
      (extremal_jointDiagonalLaw_of_orbitalJointDiagonalLimit t hjoint M hM ω hω)⟩
  · intro ω
    exact iidDiagonal_of_diagonalLaw_eq t ω (pure ω) (hs ω).2
  · intro ω
    exact ⟨characteristicProductsConverge t ω, gammaSeriesConverge t ω,
      map_diagonal_eq_finiteDiagonalLaw_of_diagonalLaw_eq t ω (pure ω) (hs ω).2⟩

/-- All coherent subsubsequential limits are identified by their joint
diagonal laws. Tightness then gives full-sequence convergence at every
prefix; no separate measurability or convergence hypothesis is added. -/
theorem orbitalPrefixAt_tendsto_of_iidDiagonalInputs (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentIIDDiagonalUnique t)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) (k : ℕ) :
    Tendsto (fun N => orbitalPrefixAt (.finite t) a k N) atTop
      (𝓝 (arrayPrefixLaw (pureOfIIDDiagonalInputs t hjoint hinj ω) k)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ, hρ, hnsρ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨M, hM, ψ, hψ, hlim⟩ :=
    exists_coherent_orbitalPrefix_subsubsequence t hω (ns ∘ ρ) hnsρ
  have hd := jointDiagonalLaw_of_orbitalPrefixAt_convergence t hjoint hω M
    (hnsρ.comp hψ) hlim
  have heq : M = pureOfIIDDiagonalInputs t hjoint hinj ω :=
    hinj ω _ _ hM (pureOfIIDDiagonalInputs_spec t hjoint hinj ω).1
      hd (pureOfIIDDiagonalInputs_spec t hjoint hinj ω).2
  refine ⟨ρ ∘ ψ, ?_⟩
  simpa only [Function.comp_apply, heq] using hlim k

theorem orbitalPrefixLaw_tendsto_of_iidDiagonalInputs (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentIIDDiagonalUnique t)
    (a : Draft.Array) (ω : Omega) (hω : OVLimit a ω) (k : ℕ) :
    Tendsto (fun n => orbitalPrefixLaw (.finite t) k n a) atTop
      (𝓝 (arrayPrefixLaw (pureOfIIDDiagonalInputs t hjoint hinj ω) k)) := by
  apply (tendsto_add_atTop_iff_nat k).mpr
    (orbitalPrefixAt_tendsto_of_iidDiagonalInputs t hjoint hinj hω k) |>.congr'
  exact Filter.Eventually.of_forall fun n => by
    simpa only [Nat.add_comm n k] using orbitalPrefixAt_add (.finite t) a k n

def boundaryInterfaceOfIIDDiagonalInputs (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentIIDDiagonalUnique t) :
    BoundaryInterface t :=
  boundaryInterfaceOfClassificationOfOrbitalPrefixLimit t
    (pureOfIIDDiagonalInputs t hjoint hinj)
    (classification_of_iidDiagonalInputs t hjoint hinj)
    (orbitalPrefixLaw_tendsto_of_iidDiagonalInputs t hjoint hinj)

end OrbitalBeta
