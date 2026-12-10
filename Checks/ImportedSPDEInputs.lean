import LaguerrePolyaEvolutions.MainTheorems

open LaguerrePolyaEvolutions GLNSpde GLNSpde.Draft MeasureTheory Filter
open scoped BigOperators ENNReal Topology

example : theorem1_2_positive := theorem1_2_positive_proved

example (hMixed : signedDualMixedExternalInput) : theorem1_2 :=
  theorem1_2_of_mixedSignedDual hMixed

example : signedDualMixedExternalInput := signedDualMixedExternalInput_proved

example : theorem1_2 := theorem1_2_proved

example : corollary1_4 := corollary1_4_proved

example : ahnEnsembleExists := ahnEnsembleExists_proved

example {n : ℕ} (a : ℝ) (ℓ : Fin (n + 1)) (x : Fin n → ℝ)
    (hx : x ∈ signedDualChamber ℓ) :
    solvesSDE (signedBaseGlobalDoobLaw a ℓ x hx).toProbabilityMeasure (fun y i => y i)
      (fun y i => Real.sqrt 2 * y i)
      (fun y i => -2 * a * y i + 2 * ∑ j ∈ Finset.univ.erase i, y i * y j / (y i - y j)) :=
  (signedBaseGlobalDoobLaw_specifies_dual a ℓ x hx).equation

example {n : ℕ} (a : ℝ) (ℓ : Fin (n + 1)) (x : Fin n → ℝ)
    (hx : x ∈ signedDualChamber ℓ) {T : Time} (hT : T ≠ 0) :
    (signedBaseGlobalDoobLaw a ℓ x hx).map (fun p => p T) =
      (volume.restrict (signedDualChamber ℓ)).withDensity
        (fun y => ENNReal.ofReal (signedDualDoobDensity a T x y)) :=
  signedBaseGlobalDoobLaw_terminal_density a ℓ x hx hT

example {n : ℕ} (a : ℝ) (ℓ : Fin (n + 1)) (x : Fin n → ℝ)
    (hx : x ∈ signedDualChamber ℓ) :
    ∀ᵐ p ∂signedBaseGlobalDoobLaw a ℓ x hx, Tendsto (signedDualExit ℓ p) atTop (𝓝 ⊤) :=
  (signedBaseGlobalDoobLaw_specifies_dual a ℓ x hx).signedDualExit_tendsto

#print axioms GLNSpde.glBoundaryPathFamily_spec
#print axioms GLNSpde.riderValkoISDEFiniteLaw_startsAt
#print axioms GLNSpde.riderValkoISDEFiniteLaw_solvesSDE
#print axioms GLNSpde.tendsto_riderValkoISDEEnhancedPointPaths
#print axioms GLNSpde.huaPickrellISDEFinitePointLaw_solvesSDE
#print axioms GLNSpde.tendsto_huaPickrellISDEEnhancedPointPaths
#print axioms GLNSpde.finiteGLMatrixIdentification_proved
#print axioms glEnhancedPathLimitInput_imported
#print axioms riderValkoEnhancedPathLimitInput_imported
#print axioms huaPickrellEnhancedPathLimitInput_imported
#print axioms ahnIdentityFiniteMatrixLink_imported
#print axioms theorem1_2_positive_proved
#print axioms theorem1_2_of_mixedSignedDual
#print axioms corollary1_4_proved
#print axioms glBoundaryPathFamily_expNegCoordinates_ae_all_coordinates_pos
#print axioms ahnEnsembleExists_proved
#print axioms signedDualMixedExternalInput_proved
#print axioms signedDualIndependentOperator_mul_vandermonde
#print axioms integral_signedDual_chamber_determinant_vandermonde
#print axioms signedBaseGeometric_killed_identification
#print axioms signedBaseGlobalDoobLaw_terminal_density
#print axioms signedBaseGlobalDoobLaw_specifies_dual
#print axioms SignedDualLawSpec.signedDualExit_tendsto
#print axioms theorem1_2_proved
