module

public import OrbitalBeta
public import OrbitalBetaRandomEntire.BoundaryTheorems
public import OrbitalBetaRandomEntire.NativeDiagonalLaw
public import OrbitalBetaRandomEntire.PureDiagonalExport
public import OrbitalBetaRandomEntire.Theorem43Export
public import OrbitalBetaRandomEntire.FunctionLawExport
public import OrbitalBetaRandomEntire.NativeRowExtension
public import OrbitalBetaRandomEntire.EnsembleApplicationAdapter
public import OrbitalBetaRandomEntire.EnsemblePointConfiguration
public import OV.BoundaryInputs
public import OV.RowCoordinates
public import OrbitalBetaRandomEntire.FiniteMatrixDiagonalUniqueness

/-! Exact receiving consumers, with every retained source module imported.
The original BoundaryTheorems type is supplied by the actual proved
classification; its theta-one PureDiagonalTheorem is supplied with the FULL
iid Gaussian/Gamma sequence law, using the SAME native mixture. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace OrbitalBetaRandomEntire.Audit
open OrbitalBeta.Draft
open OV.Ensembles

example (t : PositiveTheta) (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M) :
    Measurable nativeArrayBoundary ∧
      (∀ᵐ a ∂(M : Measure OV.InterlacingArray),
        OV.Conditions a.normalizedRows (nativeArrayBoundary a)) ∧
      (∀ᵐ a ∂(M : Measure OV.InterlacingArray),
        Tendsto (nativeScaledCharacteristicMap a) atTop (𝓝 (nativeEntireLimit a))) :=
  ⟨measurable_nativeArrayBoundary,native_coherent_ae_conditions t M hM,
    native_coherent_ae_tendsto_function t M hM⟩

example (M : ProbabilityMeasure OV.InterlacingArray) :
    (nativeEntireLimitLaw M : Measure C(ℂ,ℂ)) =
      Measure.map OV.EContinuous (nativeArrayRecoveredBoundaryLaw M : Measure OV.Parameters) :=
  nativeEntireLimitLaw_eq M

example {N : ℕ} (μ ν : Measure (OV.MatrixModel.Hermitian N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : OV.MatrixModel.UnitarilyInvariant μ) (hν : OV.MatrixModel.UnitarilyInvariant ν)
    (hd : μ.map FiniteMatrix.realDiagonal = ν.map FiniteMatrix.realDiagonal) : μ = ν :=
  FiniteMatrix.invariant_eq_of_realDiagonal_law_eq μ ν hμ hν hd

#print axioms conditions_normalizedTupleFamily_iff
#print axioms native_dixonAnderson_map_ofTuple
#print axioms coherent_forgetLaw
#print axioms native_coherent_ae_conditions
#print axioms native_coherent_ae_scaled_characteristic_on_compacts
#print axioms native_coherent_ae_tendsto_function
#print axioms measurable_nativeEntireLimit
#print axioms nativeEntireLimitLaw_eq
#print axioms nativeArrayRecoveredBoundaryLaw_eq_of_limitLaw_eq
#print axioms FiniteMatrix.invariant_eq_of_realDiagonal_law_eq

/-- Every coherent native row family has a unique actual native array law;
no boundary-classification record or extension is assumed. -/
example (t : PositiveTheta) (ν : ∀ N, ProbabilityMeasure (OV.Tuple N))
    (hν : OV.Orbital.CoherentRows t.val t.property ν) :
    ∃! M : ProbabilityMeasure OV.InterlacingArray,
      OV.Orbital.CoherentArrayLaw t.val t.property M ∧ ∀ N, OV.Orbital.rowLaw M N = ν N :=
  existsUnique_native_coherent_rowLaw t ν hν

example (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    ∃! M : ProbabilityMeasure OV.InterlacingArray,
      OV.Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧
        ∀ N, OV.Orbital.rowLaw M N = huaPickrellRow β hβ.le s N :=
  existsUnique_nativeHuaPickrellArrayLaw β hβ s
example (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    ∃! M : ProbabilityMeasure OV.InterlacingArray,
      OV.Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧
        ∀ N, OV.Orbital.rowLaw M N = inverseLaguerreRow β hβ.le η N :=
  existsUnique_nativeInverseLaguerreArrayLaw β hβ η
example (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    (∀ᵐ a ∂(nativeHuaPickrellArrayLaw β hβ s : Measure OV.InterlacingArray),
      OV.Conditions a.normalizedRows (nativeArrayBoundary a)) ∧
    (∀ᵐ a ∂(nativeHuaPickrellArrayLaw β hβ s : Measure OV.InterlacingArray),
      Tendsto (nativeScaledCharacteristicMap a) atTop (𝓝 (nativeEntireLimit a))) :=
  ⟨nativeHuaPickrell_ae_conditions β hβ s, nativeHuaPickrell_ae_tendsto_function β hβ s⟩
example (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    (∀ᵐ a ∂(nativeInverseLaguerreArrayLaw β hβ η : Measure OV.InterlacingArray),
      OV.Conditions a.normalizedRows (nativeArrayBoundary a)) ∧
    (∀ᵐ a ∂(nativeInverseLaguerreArrayLaw β hβ η : Measure OV.InterlacingArray),
      Tendsto (nativeScaledCharacteristicMap a) atTop (𝓝 (nativeEntireLimit a))) :=
  ⟨nativeInverseLaguerre_ae_conditions β hβ η, nativeInverseLaguerre_ae_tendsto_function β hβ η⟩
example (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    (nativeHuaPickrellEntireLaw β hβ s : Measure C(ℂ,ℂ)) =
      Measure.map OV.EContinuous
        (nativeArrayRecoveredBoundaryLaw (nativeHuaPickrellArrayLaw β hβ s) : Measure OV.Parameters) :=
  nativeHuaPickrellEntireLaw_eq β hβ s
example (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    (nativeInverseLaguerreEntireLaw β hβ η : Measure C(ℂ,ℂ)) =
      Measure.map OV.EContinuous
        (nativeArrayRecoveredBoundaryLaw (nativeInverseLaguerreArrayLaw β hβ η) : Measure OV.Parameters) :=
  nativeInverseLaguerreEntireLaw_eq β hβ η


#print axioms OrbitalBetaRandomEntire.nativeRowsToPrefix
#print axioms OrbitalBetaRandomEntire.prefixToNativeRows
#print axioms OrbitalBetaRandomEntire.prefixToNativeRows_nativeRowsToPrefix
#print axioms OrbitalBetaRandomEntire.nativeRowsToPrefix_prefixToNativeRows
#print axioms OrbitalBetaRandomEntire.measurable_nativeRowsToPrefix
#print axioms OrbitalBetaRandomEntire.measurable_prefixToNativeRows
#print axioms OrbitalBetaRandomEntire.nativeRowsPrefixEquiv
#print axioms OrbitalBetaRandomEntire.nativeRowsToPrefix_ofArray
#print axioms OrbitalBetaRandomEntire.native_orbitalKernel_map_prefix
#print axioms OrbitalBetaRandomEntire.native_finiteLaw_map_prefix
#print axioms OrbitalBetaRandomEntire.native_rowsLaw_map_prefix
#print axioms OrbitalBetaRandomEntire.nativeRowMarginals
#print axioms OrbitalBetaRandomEntire.nativeRowMarginals_backward
#print axioms OrbitalBetaRandomEntire.nativeRowExtension
#print axioms OrbitalBetaRandomEntire.forgetLaw_nativeRowExtension
#print axioms OrbitalBetaRandomEntire.nativeRowExtension_rowLaw
#print axioms OrbitalBetaRandomEntire.nativeRowExtension_coherent
#print axioms OrbitalBetaRandomEntire.packArray_forgetArray
#print axioms OrbitalBetaRandomEntire.forgetLaw_injective
#print axioms OrbitalBetaRandomEntire.nativeRowExtension_unique
#print axioms OrbitalBetaRandomEntire.existsUnique_native_coherent_rowLaw
#print axioms OrbitalBetaRandomEntire.ensembleTheta
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreArrayLaw
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw_coherent
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreArrayLaw_coherent
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw_rowLaw
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreArrayLaw_rowLaw
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw_unique
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreArrayLaw_unique
#print axioms OrbitalBetaRandomEntire.existsUnique_nativeHuaPickrellArrayLaw
#print axioms OrbitalBetaRandomEntire.existsUnique_nativeInverseLaguerreArrayLaw
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw_rowMeasure
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreArrayLaw_rowMeasure
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrell_ae_conditions
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerre_ae_conditions
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrell_ae_tendsto_function
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerre_ae_tendsto_function
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellEntireLaw
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreEntireLaw
#print axioms OrbitalBetaRandomEntire.nativeHuaPickrellEntireLaw_eq
#print axioms OrbitalBetaRandomEntire.nativeInverseLaguerreEntireLaw_eq
#print axioms OV.Ensembles.huaPickrell_consistent
#print axioms OV.Ensembles.canonicalHuaPickrellInput
#print axioms OV.Ensembles.hpAdjacentConstant_pos_finite
#print axioms OV.Ensembles.inverseLaguerre_consistent
#print axioms OV.Ensembles.canonicalInverseLaguerreInput
#print axioms OV.Ensembles.hpUnnormalized_mass
#print axioms OV.Ensembles.ilUnnormalized_mass
#print axioms OV.Ensembles.huaPickrell_raw_comp
#print axioms OV.Ensembles.inverseLaguerre_raw_comp

/-- Actual HuaPickrell ensemble: one event carries its original recovered
parameter and every continuous point test vanishing near zero. -/
example {E : Type*} [NormedAddCommGroup E] (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    ∀ᵐ a ∂(nativeHuaPickrellArrayLaw β hβ s : Measure OV.InterlacingArray),
      OV.Conditions a.normalizedRows (nativeArrayBoundary a) ∧
        ∀ f : ℝ → E, Continuous f → (∃ ε > 0, ∀ x, |x| < ε → f x = 0) →
          Tendsto (fun N => ∑ j : Fin N, f ((a.row N).x j / (N : ℝ))) atTop
            (𝓝 ((∑' k, f ((nativeArrayBoundary a).pos k)) +
              ∑' k, f (-(nativeArrayBoundary a).neg k))) := by
  filter_upwards [nativeHuaPickrell_ae_conditions β hβ s,
    nativeHuaPickrell_ae_normalized_point_tests (E := E) β hβ s] with a ha ht
  exact ⟨ha, ht⟩

/-- Actual InverseLaguerre ensemble: one event carries its original recovered
parameter and every continuous point test vanishing near zero. -/
example {E : Type*} [NormedAddCommGroup E] (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    ∀ᵐ a ∂(nativeInverseLaguerreArrayLaw β hβ η : Measure OV.InterlacingArray),
      OV.Conditions a.normalizedRows (nativeArrayBoundary a) ∧
        ∀ f : ℝ → E, Continuous f → (∃ ε > 0, ∀ x, |x| < ε → f x = 0) →
          Tendsto (fun N => ∑ j : Fin N, f ((a.row N).x j / (N : ℝ))) atTop
            (𝓝 ((∑' k, f ((nativeArrayBoundary a).pos k)) +
              ∑' k, f (-(nativeArrayBoundary a).neg k))) := by
  filter_upwards [nativeInverseLaguerre_ae_conditions β hβ η,
    nativeInverseLaguerre_ae_normalized_point_tests (E := E) β hβ η] with a ha ht
  exact ⟨ha, ht⟩

#print axioms tendsto_native_point_test_of_conditions
#print axioms native_coherent_ae_conditions_and_point_tests
#print axioms native_coherent_ae_normalized_point_tests
#print axioms nativeHuaPickrell_ae_normalized_point_tests
#print axioms nativeInverseLaguerre_ae_normalized_point_tests

end OrbitalBetaRandomEntire.Audit


section NativeBoundaryExports
set_option backward.isDefEq.respectTransparency false
open ProbabilityTheory OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations
open OrbitalBetaRandomEntire
open scoped BigOperators
example (θ : ℝ) (hθ : 0 < θ) : OV.Orbital.BoundaryTheorems θ hθ :=
  nativeBoundaryTheorems ⟨θ,hθ⟩

example (t : PositiveTheta) (ν : ProbabilityMeasure OV.Parameters) :
    (nativeBoundaryTheorems t).mixtureLaw ν =
      packLaw ((boundaryInterface t).mix (ν.map ofParameters)) := rfl

example (t : PositiveTheta) (ν : ProbabilityMeasure OV.Parameters) :
    ∃ b : OV.InterlacingArray → OV.Parameters, Measurable b ∧
      ((nativeBoundaryTheorems t).lawEquiv ν).val.map b = ν ∧
      ∀ᵐ a ∂(((nativeBoundaryTheorems t).lawEquiv ν).val : Measure OV.InterlacingArray),
        OV.Conditions a.normalizedRows (b a) :=
  (nativeBoundaryTheorems t).ae_boundary ν

example (t : PositiveTheta) (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : Coherent (dixonAnderson (.finite t)) (forgetLaw M)) :
    OV.Orbital.CoherentArrayLaw t.val t.property M :=
  native_coherent_of_coherent_forgetLaw t M hM

example (M : Draft.Law) (hM : ∀ᵐ a ∂(M : Measure Draft.Array), IsInterlacing a) :
    forgetLaw (M.map packArray) = M := forgetLaw_packLaw M hM

example (t : PositiveTheta) (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M) :
    (nativeBoundaryLawEquiv t) ((nativeBoundaryLawEquiv t).symm ⟨M,hM⟩) = ⟨M,hM⟩ :=
  (nativeBoundaryLawEquiv t).apply_symm_apply _

example (a : OV.InterlacingArray) (n : ℕ) :
    OV.arrayDiagonal a n = (a.row (n+1)).sum - (a.row n).sum := rfl

example : IsProbabilityMeasure OV.MatrixModel.diagonalInputLaw := inferInstance
example : IsProbabilityMeasure OV.MatrixModel.gammaSequenceLaw := inferInstance

example (a u : ℕ → ℝ) : OV.MatrixModel.centeredGammaSeries a u =
    ∑'[SummationFilter.conditional ℕ] k, a k*(u k-1) := rfl

example (ω : OV.Parameters) (s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ))) :
    OV.MatrixModel.diagonalSeries ω s = ω.gamma1 + Real.sqrt ω.gamma2*s.1 +
      OV.MatrixModel.centeredGammaSeries ω.pos s.2.1 -
      OV.MatrixModel.centeredGammaSeries ω.neg s.2.2 := rfl


example (f : ℕ → ℝ) : naturalSum f = ∑'[SummationFilter.conditional ℕ] k, f k :=
  naturalSum_eq_conditional_tsum f

example (p : OV.Parameters) :
    ((gaussianReal 0 1).prod
      ((Measure.infinitePi (fun _ : ℕ => gammaMeasure 1 1)).prod
        (Measure.infinitePi (fun _ : ℕ => gammaMeasure 1 1)))).map
      (fun s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => p.gamma1 + Real.sqrt p.gamma2*s.1 +
        (∑'[SummationFilter.conditional ℕ] k, p.pos k*(s.2.1 k-1)) -
        (∑'[SummationFilter.conditional ℕ] k, p.neg k*(s.2.2 k-1))) =
    finiteDiagonalLaw ⟨1,zero_lt_one⟩ (ofParameters p) := native_diagonalSeries_law p

example (p : OV.Parameters) (h0 : p.gamma2=0) :
    OV.MatrixModel.diagonalInputLaw.map
      (fun s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => p.gamma1 +
        OV.MatrixModel.centeredGammaSeries p.pos s.2.1 -
        OV.MatrixModel.centeredGammaSeries p.neg s.2.2) =
      finiteDiagonalLaw ⟨1,zero_lt_one⟩ (ofParameters p) := by
  have he : OV.MatrixModel.diagonalSeries p =
      (fun s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => p.gamma1 +
        OV.MatrixModel.centeredGammaSeries p.pos s.2.1 -
        OV.MatrixModel.centeredGammaSeries p.neg s.2.2) := by
    funext s
    change p.gamma1 + Real.sqrt p.gamma2 * s.1 +
      OV.MatrixModel.centeredGammaSeries p.pos s.2.1 -
      OV.MatrixModel.centeredGammaSeries p.neg s.2.2 = _
    rw [h0, Real.sqrt_zero, zero_mul, add_zero]
  rw [← he]
  exact native_diagonalSeries_law p

example (a : OV.InterlacingArray) :
    (fun n => (a.row (n+1)).sum-(a.row n).sum) = diagonal (forgetArray a) :=
  native_arrayDiagonal_eq a

example (M : ProbabilityMeasure OV.InterlacingArray) :
    (M : Measure OV.InterlacingArray).map OV.arrayDiagonal =
      Measure.map (fun a : Draft.Array => fun n => diagonal a n)
        (forgetLaw M : Measure Draft.Array) := map_native_arrayDiagonal M

example (t : PositiveTheta) (ω : Omega) :
    (boundaryInterface t).mix (diracProba ω) = (boundaryInterface t).pure ω :=
  boundaryInterface_mix_dirac t ω

example (t : PositiveTheta) (ω : Omega) :
    Measure.map (fun a : Draft.Array => fun n => diagonal a n)
      ((boundaryInterface t).pure ω : Measure Draft.Array) =
      Measure.infinitePi (fun _ : ℕ => finiteDiagonalLaw t ω) :=
  boundaryInterface_pure_diagonalLaw t ω

example (t : PositiveTheta) (p : OV.Parameters) :
    (nativeBoundaryTheorems t).mixtureLaw (diracProba p) =
      packLaw ((boundaryInterface t).pure (ofParameters p)) :=
  nativeBoundaryTheorems_mixture_dirac t p

example (t : PositiveTheta) (p : OV.Parameters) :
    (((nativeBoundaryTheorems t).lawEquiv (diracProba p)).val : Measure OV.InterlacingArray).map
      (fun a => fun n => (a.row (n+1)).sum-(a.row n).sum) =
      Measure.infinitePi (fun _ : ℕ => finiteDiagonalLaw t (ofParameters p)) :=
  nativeBoundaryTheorems_pure_joint_diagonal t p

example : OV.Orbital.PureDiagonalTheorem (nativeBoundaryTheorems ⟨1,zero_lt_one⟩) :=
  nativePureDiagonalTheorem

example (p : OV.Parameters) :
    (((nativeBoundaryTheorems ⟨1,zero_lt_one⟩).lawEquiv (diracProba p)).val :
      Measure OV.InterlacingArray).map
      (fun a => fun n => (a.row (n+1)).sum-(a.row n).sum) =
      Measure.infinitePi (fun _ : ℕ =>
        ((gaussianReal 0 1).prod
          ((Measure.infinitePi (fun _ : ℕ => gammaMeasure 1 1)).prod
            (Measure.infinitePi (fun _ : ℕ => gammaMeasure 1 1)))).map
          (fun s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => p.gamma1+Real.sqrt p.gamma2*s.1 +
            (∑'[SummationFilter.conditional ℕ] k, p.pos k*(s.2.1 k-1)) -
            (∑'[SummationFilter.conditional ℕ] k, p.neg k*(s.2.2 k-1)))) :=
  nativePureDiagonalTheorem.diagonal_law p

example (a : OV.InterlacingArray) : OV.arrayDiagonal a 0 = rowSum (forgetArray a 0) :=
  congrFun (native_arrayDiagonal_eq a) 0


end NativeBoundaryExports

#print axioms OrbitalBetaRandomEntire.packLaw
#print axioms OrbitalBetaRandomEntire.forgetLaw_packLaw
#print axioms OrbitalBetaRandomEntire.packLaw_forgetLaw
#print axioms OrbitalBetaRandomEntire.native_coherent_of_coherent_forgetLaw
#print axioms OrbitalBetaRandomEntire.native_coherent_packLaw
#print axioms OrbitalBetaRandomEntire.coherentLawEquiv
#print axioms OrbitalBetaRandomEntire.parameterLawEquiv
#print axioms OrbitalBetaRandomEntire.coreBoundaryLawEquiv
#print axioms OrbitalBetaRandomEntire.nativeBoundaryLawEquiv
#print axioms OrbitalBetaRandomEntire.nativeBoundaryLawEquiv_apply
#print axioms OrbitalBetaRandomEntire.nativeBoundaryTheorems
#print axioms OV.Tuple.continuous_sum
#print axioms OV.Tuple.measurable_sum
#print axioms OV.arrayDiagonal
#print axioms OV.measurable_arrayDiagonal
#print axioms OV.MatrixModel.gammaSequenceLaw
#print axioms OV.MatrixModel.gammaSequenceLaw_probability
#print axioms OV.MatrixModel.centeredGammaSeries
#print axioms OV.MatrixModel.measurable_centeredGammaSeries
#print axioms OV.MatrixModel.diagonalInputLaw
#print axioms OV.MatrixModel.diagonalInputLaw_probability
#print axioms OV.MatrixModel.diagonalSeries
#print axioms OV.MatrixModel.measurable_diagonalSeries
#print axioms OV.Orbital.PureDiagonalTheorem
#print axioms OrbitalBetaRandomEntire.naturalSum_eq_conditional_tsum
#print axioms OrbitalBetaRandomEntire.native_diagonalSeries_law
#print axioms OrbitalBetaRandomEntire.native_arrayDiagonal_eq
#print axioms OrbitalBetaRandomEntire.map_native_arrayDiagonal
#print axioms OrbitalBetaRandomEntire.boundaryInterface_mix_dirac
#print axioms OrbitalBetaRandomEntire.boundaryInterface_pure_diagonalLaw
#print axioms OrbitalBetaRandomEntire.parameterLawEquiv_dirac
#print axioms OrbitalBetaRandomEntire.nativeBoundaryTheorems_mixture_dirac
#print axioms OrbitalBetaRandomEntire.nativeBoundaryTheorems_pure_joint_diagonal
#print axioms OrbitalBetaRandomEntire.nativePureDiagonalTheorem


section NativeTheorem43Consumers
open OV OrbitalBetaRandomEntire MeasureTheory Filter Set
open scoped Topology
example (β : ℝ) (hβ : 0 < β) (M : ProbabilityMeasure InterlacingArray)
    (hM : Orbital.CoherentArrayLaw (β/2) (div_pos hβ (by norm_num)) M) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      M.map ω = (nativeBoundaryTheorems ⟨β/2, div_pos hβ (by norm_num)⟩).boundaryLaw M hM ∧
      ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn
          (fun N z => ∏ i : Fin N, (1-z*((a.row N).x i : ℂ)/(N : ℂ)))
          (E (ω a)) atTop K := native_theorem_4_3_convergence β hβ M hM
example (β : ℝ) (hβ : 0 < β) (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃ M : ProbabilityMeasure InterlacingArray,
      Orbital.CoherentArrayLaw (β/2) (div_pos hβ (by norm_num)) M ∧
      ∃ F : InterlacingArray → LaguerrePolya, Measurable F ∧ M.map F = ρ ∧
        ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1-z*((a.row N).x i : ℂ)/(N : ℂ)))
            ((F a).val : ℂ → ℂ) atTop K := native_theorem_4_3_realisation β hβ ρ
example : Function.Bijective parameterLawPushforward := proposition_5_6
example (β : ℝ) (hβ : 0 < β) (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃ M : ProbabilityMeasure InterlacingArray,
      Orbital.CoherentArrayLaw (β/2) (div_pos hβ (by norm_num)) M ∧
      ∃ F : InterlacingArray → LaguerrePolya, Measurable F ∧ M.map F = ρ ∧
        ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1-z*((a.row N).x i : ℂ)/(N : ℂ)))
            ((F a).val : ℂ → ℂ) atTop K := (native_theorem_4_3 β hβ).2 ρ

example (β : ℝ) (hβ : 0 < β) :
    (∀ (M : ProbabilityMeasure InterlacingArray)
      (hM : Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M),
      ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
        M.map ω = (nativeBoundaryTheorems ⟨β / 2, div_pos hβ (by norm_num)⟩).boundaryLaw M hM ∧
        ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            (E (ω a)) atTop K) ∧
    (∀ ρ : ProbabilityMeasure LaguerrePolya,
      ∃ M : ProbabilityMeasure InterlacingArray,
        Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧
        ∃ F : InterlacingArray → LaguerrePolya, Measurable F ∧ M.map F = ρ ∧
          ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
            TendstoUniformlyOn
              (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
              ((F a).val : ℂ → ℂ) atTop K) := native_theorem_4_3 β hβ

end NativeTheorem43Consumers

#print axioms OV.E_locallyUniform_moments
#print axioms OV.tendsto_parameters_of_EContinuous
#print axioms OV.tendsto_EContinuous_iff
#print axioms OV.LaguerrePolya
#print axioms OV.LaguerrePolya.entire
#print axioms OV.LaguerrePolya.value_zero
#print axioms OV.parameterHomeomorphLP
#print axioms OV.parameterHomeomorphLP_apply
#print axioms OV.LaguerrePolya.standardBorelSpace
#print axioms OV.measurableSet_range_EContinuous
#print axioms OV.parameterMeasurableEquivLP
#print axioms OV.parameterLawPushforward
#print axioms OV.functionLawPullback
#print axioms OV.functionLawPullback_parameterLawPushforward
#print axioms OV.parameterLawPushforward_functionLawPullback
#print axioms OV.parameterLawEquivLP
#print axioms OV.proposition_5_6
#print axioms OV.parameterLawPushforward_apply
#print axioms OV.existsUnique_parameterLaw
#print axioms OV.parameterLawHomeomorphLP
#print axioms OV.map_parameterFunctionLaw
#print axioms OV.theorem_4_3_convergence
#print axioms OV.theorem_4_3_limitLaw
#print axioms OV.theorem_4_3_randomArray
#print axioms OV.theorem_4_3_realisation
#print axioms OV.theorem_4_3
#print axioms OrbitalBetaRandomEntire.native_theorem_4_3
#print axioms OrbitalBetaRandomEntire.native_theorem_4_3_convergence
#print axioms OrbitalBetaRandomEntire.native_theorem_4_3_realisation
