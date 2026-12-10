module

public import OrbitalBeta.Boundary.JointDiagonalLimits
public import OrbitalBeta.Boundary.JointDiagonalExtremality
public import OrbitalBeta.Boundary.FinitePureMeasurableLimit
public import OrbitalBeta.Boundary.OrbitalSubsubsequence
public import OrbitalBeta.Foundations.GammaSeries

/-! Classification and mixtures reduced to TWO exact analytic inputs:
the actual joint orbital diagonal limit, and injectivity of the full diagonal
law on actual coherent laws. Neither input is supplied or assumed globally.
The candidate is chosen only after existence and uniqueness are proved. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta
open Draft Foundations

/-- The joint-transform injectivity obligation. Equality concerns the
WHOLE diagonal sequence law, not equality of its scalar marginals. -/
def CoherentJointDiagonalInjective (t : PositiveTheta) : Prop :=
  ∀ (P Q : Draft.Law), Coherent (dixonAnderson (.finite t)) P →
    Coherent (dixonAnderson (.finite t)) Q → diagonalLaw P = diagonalLaw Q → P = Q

theorem existsUnique_coherent_iidDiagonalLaw (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentJointDiagonalInjective t)
    (ω : Omega) :
    ∃! M : Draft.Law, Coherent (dixonAnderson (.finite t)) M ∧
      diagonalLaw M = iidDiagonalLaw t ω := by
  obtain ⟨M, hM, hd⟩ := exists_coherent_iidDiagonalLaw_of_orbitalJointDiagonalLimit t hjoint ω
  exact ⟨M, ⟨hM, hd⟩, fun P hP => hinj P M hP.1 hM (hP.2.trans hd.symm)⟩

def pureOfJointDiagonalInputs (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentJointDiagonalInjective t)
    (ω : Omega) : Draft.Law :=
  (existsUnique_coherent_iidDiagonalLaw t hjoint hinj ω).choose

theorem pureOfJointDiagonalInputs_spec (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentJointDiagonalInjective t)
    (ω : Omega) :
    Coherent (dixonAnderson (.finite t)) (pureOfJointDiagonalInputs t hjoint hinj ω) ∧
      diagonalLaw (pureOfJointDiagonalInputs t hjoint hinj ω) = iidDiagonalLaw t ω :=
  (existsUnique_coherent_iidDiagonalLaw t hjoint hinj ω).choose_spec.1

theorem classification_of_jointDiagonalInputs (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentJointDiagonalInjective t) :
    Classification (.finite t) (dixonAnderson (.finite t))
      (pureOfJointDiagonalInputs t hjoint hinj) := by
  let pure := pureOfJointDiagonalInputs t hjoint hinj
  have hs := pureOfJointDiagonalInputs_spec t hjoint hinj
  have hext (ω : Omega) : Extremal (dixonAnderson (.finite t)) (pure ω) :=
    extremal_of_iid_diagonalLaw t hinj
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
    refine ⟨ω, hinj _ _ (hs ω).1 hM.1 ?_⟩
    exact (hs ω).2.trans
      (extremal_jointDiagonalLaw_of_orbitalJointDiagonalLimit t hjoint M hM ω hω).symm
  · intro ω
    exact iidDiagonal_of_diagonalLaw_eq t ω (pure ω) (hs ω).2
  · intro ω
    exact ⟨characteristicProductsConverge t ω, gammaSeriesConverge t ω,
      map_diagonal_eq_finiteDiagonalLaw_of_diagonalLaw_eq t ω (pure ω) (hs ω).2⟩

/-- All coherent subsubsequential limits are identified by their joint
diagonal laws. Tightness then gives full-sequence convergence at every
prefix; no separate measurability or convergence hypothesis is added. -/
theorem orbitalPrefixAt_tendsto_of_jointDiagonalInputs (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentJointDiagonalInjective t)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) (k : ℕ) :
    Tendsto (fun N => orbitalPrefixAt (.finite t) a k N) atTop
      (𝓝 (arrayPrefixLaw (pureOfJointDiagonalInputs t hjoint hinj ω) k)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ, hρ, hnsρ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨M, hM, ψ, hψ, hlim⟩ :=
    exists_coherent_orbitalPrefix_subsubsequence t hω (ns ∘ ρ) hnsρ
  have hd := jointDiagonalLaw_of_orbitalPrefixAt_convergence t hjoint hω M
    (hnsρ.comp hψ) hlim
  have heq : M = pureOfJointDiagonalInputs t hjoint hinj ω :=
    hinj _ _ hM (pureOfJointDiagonalInputs_spec t hjoint hinj ω).1
      (hd.trans (pureOfJointDiagonalInputs_spec t hjoint hinj ω).2.symm)
  refine ⟨ρ ∘ ψ, ?_⟩
  simpa only [Function.comp_apply, heq] using hlim k

theorem orbitalPrefixLaw_tendsto_of_jointDiagonalInputs (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentJointDiagonalInjective t)
    (a : Draft.Array) (ω : Omega) (hω : OVLimit a ω) (k : ℕ) :
    Tendsto (fun n => orbitalPrefixLaw (.finite t) k n a) atTop
      (𝓝 (arrayPrefixLaw (pureOfJointDiagonalInputs t hjoint hinj ω) k)) := by
  apply (tendsto_add_atTop_iff_nat k).mpr
    (orbitalPrefixAt_tendsto_of_jointDiagonalInputs t hjoint hinj hω k) |>.congr'
  exact Filter.Eventually.of_forall fun n => by
    simpa only [Nat.add_comm n k] using orbitalPrefixAt_add (.finite t) a k n

def boundaryInterfaceOfJointDiagonalInputs (t : PositiveTheta)
    (hjoint : OrbitalJointDiagonalLimit t) (hinj : CoherentJointDiagonalInjective t) :
    BoundaryInterface t :=
  boundaryInterfaceOfClassificationOfOrbitalPrefixLimit t
    (pureOfJointDiagonalInputs t hjoint hinj)
    (classification_of_jointDiagonalInputs t hjoint hinj)
    (orbitalPrefixLaw_tendsto_of_jointDiagonalInputs t hjoint hinj)

end OrbitalBeta
