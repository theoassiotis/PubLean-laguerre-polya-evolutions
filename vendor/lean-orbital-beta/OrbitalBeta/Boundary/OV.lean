module

public import OrbitalBeta.Foundations.OVExtractor
public import OrbitalBeta.Foundations.OVLimits

/-! Checked deterministic boundary exports. These give no almost-sure
convergence claim for an arbitrary coherent orbital law. -/
@[expose] public section
noncomputable section
namespace OrbitalBeta

 
theorem measurableOVExtractor : Draft.MeasurableOVExtractor :=
  Foundations.measurableOVExtractor

 
theorem omegaBorelCompatibility : Draft.OmegaBorelCompatibility :=
  Foundations.omega_borelCompatibility

end OrbitalBeta
