module

public import OrbitalBetaRandomEntire.NativeRowExtension
public import OrbitalBetaRandomEntire.FunctionLawExport
public import OV.HuaPickrellConsistency
public import OV.InverseLaguerreConsistency

/-! Actual infinite ensembles and Borel random-entire limits for the native
Random-entire parameter conventions. HP has Re(s)>-1/2, IL has eta>-1, beta>0.
Finite positive masses and adjacent consistency are proved by the imported
canonical inputs. No boundary-classification input, consistency premise,
Section8 printed-domain equivalence, or identification of the limit law is used. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace OrbitalBetaRandomEntire
open OrbitalBeta.Draft OV.Ensembles

/-- Native positive theta is beta/2. -/
def ensembleTheta (β : ℝ) (hβ : 0 < β) : PositiveTheta :=
  ⟨β / 2, div_pos hβ (by norm_num)⟩

/-- The actual coherent Hua-Pickrell array law, in the pinned native convention. -/
def nativeHuaPickrellArrayLaw (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    ProbabilityMeasure OV.InterlacingArray :=
  nativeRowExtension (ensembleTheta β hβ) (canonicalHuaPickrellInput β hβ s).rows
    (canonicalHuaPickrellInput β hβ s).consistent

/-- The actual coherent inverse-Laguerre array law; exponential scale is exp(-2/x). -/
def nativeInverseLaguerreArrayLaw (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    ProbabilityMeasure OV.InterlacingArray :=
  nativeRowExtension (ensembleTheta β hβ) (canonicalInverseLaguerreInput β hβ η).rows
    (canonicalInverseLaguerreInput β hβ η).consistent

theorem nativeHuaPickrellArrayLaw_coherent (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    OV.Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num))
      (nativeHuaPickrellArrayLaw β hβ s) :=
  nativeRowExtension_coherent _ _ _

theorem nativeInverseLaguerreArrayLaw_coherent (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    OV.Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num))
      (nativeInverseLaguerreArrayLaw β hβ η) :=
  nativeRowExtension_coherent _ _ _

theorem nativeHuaPickrellArrayLaw_rowLaw (β : ℝ) (hβ : 0 < β) (s : HPParameter) (N : ℕ) :
    OV.Orbital.rowLaw (nativeHuaPickrellArrayLaw β hβ s) N = huaPickrellRow β hβ.le s N := by
  simpa only [nativeHuaPickrellArrayLaw, CoherentDensityFamily.rows, huaPickrellRow] using
    nativeRowExtension_rowLaw (ensembleTheta β hβ) (canonicalHuaPickrellInput β hβ s).rows
      (canonicalHuaPickrellInput β hβ s).consistent N

theorem nativeInverseLaguerreArrayLaw_rowLaw (β : ℝ) (hβ : 0 < β) (η : ILParameter) (N : ℕ) :
    OV.Orbital.rowLaw (nativeInverseLaguerreArrayLaw β hβ η) N = inverseLaguerreRow β hβ.le η N := by
  simpa only [nativeInverseLaguerreArrayLaw, CoherentDensityFamily.rows, inverseLaguerreRow] using
    nativeRowExtension_rowLaw (ensembleTheta β hβ) (canonicalInverseLaguerreInput β hβ η).rows
      (canonicalInverseLaguerreInput β hβ η).consistent N

/-- The native density family specifies one actual coherent array law. -/
theorem nativeHuaPickrellArrayLaw_unique (β : ℝ) (hβ : 0 < β) (s : HPParameter)
    (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M)
    (hrows : ∀ N, OV.Orbital.rowLaw M N = huaPickrellRow β hβ.le s N) :
    M = nativeHuaPickrellArrayLaw β hβ s := by
  apply nativeRowExtension_unique (ensembleTheta β hβ)
    (canonicalHuaPickrellInput β hβ s).rows (canonicalHuaPickrellInput β hβ s).consistent M hM
  intro N
  simpa only [CoherentDensityFamily.rows, huaPickrellRow] using hrows N

theorem nativeInverseLaguerreArrayLaw_unique (β : ℝ) (hβ : 0 < β) (η : ILParameter)
    (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M)
    (hrows : ∀ N, OV.Orbital.rowLaw M N = inverseLaguerreRow β hβ.le η N) :
    M = nativeInverseLaguerreArrayLaw β hβ η := by
  apply nativeRowExtension_unique (ensembleTheta β hβ)
    (canonicalInverseLaguerreInput β hβ η).rows (canonicalInverseLaguerreInput β hβ η).consistent M hM
  intro N
  simpa only [CoherentDensityFamily.rows, inverseLaguerreRow] using hrows N

theorem existsUnique_nativeHuaPickrellArrayLaw (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    ∃! M : ProbabilityMeasure OV.InterlacingArray,
      OV.Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧
        ∀ N, OV.Orbital.rowLaw M N = huaPickrellRow β hβ.le s N := by
  refine ⟨nativeHuaPickrellArrayLaw β hβ s,
    ⟨nativeHuaPickrellArrayLaw_coherent β hβ s, nativeHuaPickrellArrayLaw_rowLaw β hβ s⟩, ?_⟩
  intro M hM
  exact nativeHuaPickrellArrayLaw_unique β hβ s M hM.1 hM.2

theorem existsUnique_nativeInverseLaguerreArrayLaw (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    ∃! M : ProbabilityMeasure OV.InterlacingArray,
      OV.Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧
        ∀ N, OV.Orbital.rowLaw M N = inverseLaguerreRow β hβ.le η N := by
  refine ⟨nativeInverseLaguerreArrayLaw β hβ η,
    ⟨nativeInverseLaguerreArrayLaw_coherent β hβ η, nativeInverseLaguerreArrayLaw_rowLaw β hβ η⟩, ?_⟩
  intro M hM
  exact nativeInverseLaguerreArrayLaw_unique β hβ η M hM.1 hM.2

/-- Exact row density: normalized literal chamber measure, no unknown normalizer premise. -/
theorem nativeHuaPickrellArrayLaw_rowMeasure (β : ℝ) (hβ : 0 < β) (s : HPParameter) (N : ℕ) :
    (OV.Orbital.rowLaw (nativeHuaPickrellArrayLaw β hβ s) N : Measure (OV.Tuple N)) =
      (hpUnnormalized β s.value N Set.univ)⁻¹ • hpUnnormalized β s.value N := by
  rw [nativeHuaPickrellArrayLaw_rowLaw]
  rfl

theorem nativeInverseLaguerreArrayLaw_rowMeasure (β : ℝ) (hβ : 0 < β) (η : ILParameter) (N : ℕ) :
    (OV.Orbital.rowLaw (nativeInverseLaguerreArrayLaw β hβ η) N : Measure (OV.Tuple N)) =
      (ilUnnormalized β η.value N Set.univ)⁻¹ • ilUnnormalized β η.value N := by
  rw [nativeInverseLaguerreArrayLaw_rowLaw]
  rfl

theorem nativeHuaPickrell_ae_conditions (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    ∀ᵐ a ∂(nativeHuaPickrellArrayLaw β hβ s : Measure OV.InterlacingArray),
      OV.Conditions a.normalizedRows (nativeArrayBoundary a) :=
  native_coherent_ae_conditions (ensembleTheta β hβ) _
    (nativeHuaPickrellArrayLaw_coherent β hβ s)

theorem nativeInverseLaguerre_ae_conditions (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    ∀ᵐ a ∂(nativeInverseLaguerreArrayLaw β hβ η : Measure OV.InterlacingArray),
      OV.Conditions a.normalizedRows (nativeArrayBoundary a) :=
  native_coherent_ae_conditions (ensembleTheta β hβ) _
    (nativeInverseLaguerreArrayLaw_coherent β hβ η)

theorem nativeHuaPickrell_ae_tendsto_function (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    ∀ᵐ a ∂(nativeHuaPickrellArrayLaw β hβ s : Measure OV.InterlacingArray),
      Tendsto (nativeScaledCharacteristicMap a) atTop (𝓝 (nativeEntireLimit a)) :=
  native_coherent_ae_tendsto_function (ensembleTheta β hβ) _
    (nativeHuaPickrellArrayLaw_coherent β hβ s)

theorem nativeInverseLaguerre_ae_tendsto_function (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    ∀ᵐ a ∂(nativeInverseLaguerreArrayLaw β hβ η : Measure OV.InterlacingArray),
      Tendsto (nativeScaledCharacteristicMap a) atTop (𝓝 (nativeEntireLimit a)) :=
  native_coherent_ae_tendsto_function (ensembleTheta β hβ) _
    (nativeInverseLaguerreArrayLaw_coherent β hβ η)

/-- Actual Borel random-entire law of the native HP ensemble. -/
def nativeHuaPickrellEntireLaw (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    ProbabilityMeasure C(ℂ,ℂ) := nativeEntireLimitLaw (nativeHuaPickrellArrayLaw β hβ s)

def nativeInverseLaguerreEntireLaw (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    ProbabilityMeasure C(ℂ,ℂ) := nativeEntireLimitLaw (nativeInverseLaguerreArrayLaw β hβ η)

theorem nativeHuaPickrellEntireLaw_eq (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    (nativeHuaPickrellEntireLaw β hβ s : Measure C(ℂ,ℂ)) =
      Measure.map OV.EContinuous
        (nativeArrayRecoveredBoundaryLaw (nativeHuaPickrellArrayLaw β hβ s) : Measure OV.Parameters) :=
  nativeEntireLimitLaw_eq _

theorem nativeInverseLaguerreEntireLaw_eq (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    (nativeInverseLaguerreEntireLaw β hβ η : Measure C(ℂ,ℂ)) =
      Measure.map OV.EContinuous
        (nativeArrayRecoveredBoundaryLaw (nativeInverseLaguerreArrayLaw β hβ η) : Measure OV.Parameters) :=
  nativeEntireLimitLaw_eq _

end OrbitalBetaRandomEntire
