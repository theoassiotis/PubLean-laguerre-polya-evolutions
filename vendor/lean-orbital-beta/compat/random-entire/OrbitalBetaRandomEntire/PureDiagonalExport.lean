module

public import OrbitalBetaRandomEntire.BoundaryTheorems
public import OV.PureBoundaryContract
public import OrbitalBetaRandomEntire.NativeDiagonalLaw

/-! Full native pure diagonal laws, transported through the SAME actual
boundary mixture, with exact Gaussian/Gamma scalar-law compatibility. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBetaRandomEntire
open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations



theorem native_arrayDiagonal_eq (a : OV.InterlacingArray) :
    OV.arrayDiagonal a = Draft.diagonal (forgetArray a) := by
  funext n
  cases n with
  | zero => simp [OV.arrayDiagonal, Draft.diagonal, forgetArray, ofTuple, rowSum, OV.Tuple.sum]
  | succ n => rfl

theorem map_native_arrayDiagonal (M : ProbabilityMeasure OV.InterlacingArray) :
    (M : Measure OV.InterlacingArray).map OV.arrayDiagonal = diagonalLaw (forgetLaw M) := by
  rw [diagonalLaw, forgetLaw_coe,
    Measure.map_map measurable_diagonalSequence measurable_forgetArray]
  congr 1
  exact funext native_arrayDiagonal_eq

 
theorem boundaryInterface_mix_dirac (t : PositiveTheta) (ω : Omega) :
    (boundaryInterface t).mix (diracProba ω) = (boundaryInterface t).pure ω := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro E hE
  rw [((boundaryInterface t).mixture.2.1 (diracProba ω)).2 E hE]
  exact lintegral_dirac' ω ((boundaryInterface t).mixture.1 E hE)

/-- The actual boundary classification supplies the FULL iid sequence law,
not just equality of scalar marginals. -/
theorem boundaryInterface_pure_diagonalLaw (t : PositiveTheta) (ω : Omega) :
    diagonalLaw ((boundaryInterface t).pure ω) = iidDiagonalLaw t ω := by
  have hi := ((boundaryInterface t).classification.2.2.2.1 ω).1
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_diagonal] at hi
  have hm := ((boundaryInterface t).classification.2.2.2.2 ω).2.2
  simpa only [hm, diagonalLaw, iidDiagonalLaw] using hi

@[simp] theorem parameterLawEquiv_dirac (p : OV.Parameters) :
    parameterLawEquiv (diracProba p) = diracProba (ofParameters p) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_dirac' measurable_ofParameters p

 
theorem nativeBoundaryTheorems_mixture_dirac (t : PositiveTheta) (p : OV.Parameters) :
    (nativeBoundaryTheorems t).mixtureLaw (diracProba p) =
      packLaw ((boundaryInterface t).pure (ofParameters p)) := by
  change packLaw ((boundaryInterface t).mix ((diracProba p).map ofParameters)) = _
  have he := parameterLawEquiv_dirac p
  change (diracProba p).map ofParameters = diracProba (ofParameters p) at he
  rw [he, boundaryInterface_mix_dirac]

/-- The native pure mixture already has its complete iid core diagonal law
for ALL positive finite theta and every native parameter. -/
theorem nativeBoundaryTheorems_pure_joint_diagonal (t : PositiveTheta) (p : OV.Parameters) :
    ((nativeBoundaryTheorems t).mixtureLaw (diracProba p) : Measure OV.InterlacingArray).map
      OV.arrayDiagonal =
        Measure.infinitePi (fun _ : ℕ => finiteDiagonalLaw t (ofParameters p)) := by
  rw [map_native_arrayDiagonal, nativeBoundaryTheorems_mixture_dirac,
    forgetLaw_packLaw _ (((boundaryInterface t).classification.1 (ofParameters p)).1).1,
    boundaryInterface_pure_diagonalLaw]
  rfl

/-- The native theta-one pure diagonal mixture has the FULL iid Gaussian/centered-Gamma sequence law. 
-/
theorem nativePureDiagonalTheorem :
    OV.Orbital.PureDiagonalTheorem (nativeBoundaryTheorems ⟨1, zero_lt_one⟩) := by
  constructor
  intro p
  rw [nativeBoundaryTheorems_pure_joint_diagonal]
  simp_rw [native_diagonalSeries_law]

end OrbitalBetaRandomEntire
