module

public import OrbitalBeta.Foundations.ExtremalLawBorel
public import OrbitalBeta.Boundary.FiniteClassificationMeasurable

/-! The exact extremal-law locus is measurable unconditionally. The separate
classification-to-measurability wrapper displays its standard-Borel input. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace OrbitalBeta.Audit
open Draft Foundations

example (θ : Theta) :
    MeasurableSet {M : Law | Extremal (OrbitalBeta.dixonAnderson θ) M} :=
  measurableSet_extremalLaw θ

example (t : PositiveTheta) (pure : Omega → Law)
    (hc : Classification (.finite t) (OrbitalBeta.dixonAnderson (.finite t)) pure)
    [StandardBorelSpace (OrbitalBeta.AbstractBoundary (.finite t))] :
    OrbitalBeta.PureMeasurable pure :=
  OrbitalBeta.pureMeasurable_of_finite_classification_of_standardBorelBoundary t pure hc

#print axioms measurableSet_coherentLaw
#print axioms measurableSet_extremalLaw
#print axioms OrbitalBeta.pureMeasurable_of_finite_classification_of_standardBorelBoundary
#print axioms OrbitalBeta.boundaryInterfaceOfClassificationOfStandardBorelBoundary

end OrbitalBeta.Audit
