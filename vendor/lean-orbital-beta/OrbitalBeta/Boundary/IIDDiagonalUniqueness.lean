module

public import OrbitalBeta.Foundations.SymmetricMomentDeterminacy
public import OrbitalBeta.Foundations.CoherentPolynomialMomentRecovery
public import OrbitalBeta.Boundary.IIDDiagonalClassification

/-! Actual uniqueness among coherent laws having a specified whole iid
boundary diagonal law. Exponential row moments and polynomial recovery are
supplied before moment determinacy; no boundary classification is used. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace OrbitalBeta
open Draft Foundations

/-- Restricted coherent uniqueness, proved from the actual Dixon–Anderson
links and actual finite orbital polynomial identities. -/
theorem coherentIIDDiagonalUnique (t : PositiveTheta) : CoherentIIDDiagonalUnique t := by
  intro ω P Q hP hQ hdP hdQ
  apply coherent_law_ext (.finite t) P Q hP hQ
  intro k
  apply measure_eq_of_exponential_norm_symmetric_moments
  · exact exists_integrable_exp_row_norm_of_iid_diagonalLaw t P hP ω hdP k
  · exact exists_integrable_exp_row_norm_of_iid_diagonalLaw t Q hQ ω hdQ k
  · intro n p hp hps
    exact coherent_integral_eval_row_eq_of_iid_diagonalLaw t P Q hP hQ ω hdP hdQ k n p hp hps

end OrbitalBeta
