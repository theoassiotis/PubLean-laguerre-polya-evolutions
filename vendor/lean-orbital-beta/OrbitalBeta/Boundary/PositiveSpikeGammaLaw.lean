module

public import OrbitalBeta.Foundations.PositiveSpikeGamma
public import OrbitalBeta.Foundations.CoherentCorrespondence

/-! An actual coherent array law for the positive single-spike Gamma row
family. Joint iid, extremality and its Omega parameter require separate proofs. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace OrbitalBeta
open Draft Foundations

def positiveSpikeGammaLaw (t : PositiveTheta) (c : ℝ) (scale : ℝ≥0) : Draft.Law :=
  orbitalBetaExtension (.finite t) (positiveSpikeGammaRowLaw t c scale)

theorem positiveSpikeGammaLaw_coherent (t : PositiveTheta) (c : ℝ) (scale : ℝ≥0) :
    Coherent (dixonAnderson (.finite t)) (positiveSpikeGammaLaw t c scale) :=
  orbitalBetaExtension_coherent (.finite t) _ (positiveSpikeGammaRowLaw_backward t c scale)

theorem positiveSpikeGammaLaw_row (t : PositiveTheta) (c : ℝ) (scale : ℝ≥0) (n : ℕ) :
    Measure.map (fun a : Draft.Array => a n) (positiveSpikeGammaLaw t c scale : Measure Draft.Array) =
      (positiveSpikeGammaRowLaw t c scale n : Measure (Row (n+1))) :=
  orbitalBetaExtension_row (.finite t) _ (positiveSpikeGammaRowLaw_backward t c scale) n

theorem positiveSpikeGammaLaw_unique (t : PositiveTheta) (c : ℝ) (scale : ℝ≥0)
    (M : Draft.Law) (hM : Coherent (dixonAnderson (.finite t)) M)
    (hrows : ∀ n, Measure.map (fun a : Draft.Array => a n) (M : Measure Draft.Array) =
      (positiveSpikeGammaRowLaw t c scale n : Measure (Row (n+1)))) :
    M = positiveSpikeGammaLaw t c scale := by
  apply coherent_law_ext (.finite t) M _ hM (positiveSpikeGammaLaw_coherent t c scale)
  intro n
  exact (hrows n).trans (positiveSpikeGammaLaw_row t c scale n).symm

end OrbitalBeta
