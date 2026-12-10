module

public import MatrixBougerol.BrownianRotationSubstitution
public import MatrixBougerol.GammaProcess
public import MatrixBougerol.SDECoefficients
public import MatrixBougerol.VariationRegularity
public import MatrixBougerol.MatrixProcessItoProduct

/-!
Actual canonical integral substitution for the matrix noise in equation (6).
The normalized Gamma coordinates must be supplied as genuine Brownian motions
relative to the same filtration. This conditional calculus theorem does not
assume or claim their Brownian characterization.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.GammaCoefficients MatrixBougerol.GammaProcess
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.VariationCoefficients
open MatrixBougerol.VariationRegularity MatrixBougerol.SDECoefficients
open MatrixBougerol.BrownianRotationSubstitution
open MatrixBougerol.ContinuousLocalItoLinearity MatrixBougerol.FiniteLinearItoAssembly
open MatrixBougerol.ContinuousLocalItoLocality

namespace MatrixBougerol.MatrixRotationSubstitution

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Literal real-coordinate direction of the square-root noise in equation (6). -/
noncomputable def equation6Coefficient (X : Matrix n n ℂ) (u : n × n × Bool) : Matrix n n ℂ :=
  diffusionDirection (NoiseAlgebra.direction u) X

lemma equation6Coefficient_eq_paper (X : Matrix n n ℂ) (hX : X.IsHermitian) (u : n × n × Bool) :
    equation6Coefficient X u =
      NoiseAlgebra.direction u * CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) +
      CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) * (NoiseAlgebra.direction u)ᴴ :=
  diffusionDirection_eq_paper _ X hX

/-- Literal reconstruction of an arbitrary complex matrix from the real noise basis. -/
lemma sum_real_directions (A : Matrix n n ℂ) :
    ∑ u : n × n × Bool, MultiplicativeCoordinates.coordinatesOfMatrix A u • NoiseAlgebra.direction u = A := by
  ext i j
  simp [Fintype.sum_prod_type, MultiplicativeCoordinates.coordinatesOfMatrix,
    NoiseAlgebra.direction, Matrix.sum_apply, Matrix.single, Complex.real_smul]
  simp_rw [Finset.sum_add_distrib, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero]
  simpa only [add_comm] using Complex.re_add_im (A i j)

lemma gamma_basis_reconstruction (X : Matrix n n ℂ) (a : Bool × (n × n × Bool)) :
    ∑ u, gammaRealCoefficient X u a • NoiseAlgebra.direction u = gammaCoefficient X a :=
  sum_real_directions (gammaCoefficient X a)

/-- Exact coefficient substitution; the Hermitian premise is used only to
identify the global continuous square-root extension with the paper's root. -/
lemma equation6_contraction (X : Matrix n n ℂ) (hX : X.IsHermitian)
    (a : Bool × (n × n × Bool)) :
    ∑ u, gammaRealCoefficient X u a • equation6Coefficient X u = sourceDiffusion X a := by
  calc
    _ = (∑ u, gammaRealCoefficient X u a • NoiseAlgebra.direction u) * gramDiffusionRoot X +
        gramDiffusionRoot X * (∑ u, gammaRealCoefficient X u a • NoiseAlgebra.direction u)ᴴ := by
      simp only [equation6Coefficient, diffusionDirection, smul_add, Finset.sum_add_distrib,
        Matrix.sum_mul, Matrix.mul_sum, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, star_trivial]
    _ = _ := by
      rw [gamma_basis_reconstruction, gramDiffusionRoot_eq_paper X hX]
      exact gamma_symmetrized_reconstruction_tagged X hX a

lemma continuous_equation6Coefficient (u : n × n × Bool) :
    Continuous (fun X : Matrix n n ℂ => equation6Coefficient X u) :=
  (locallyLipschitz_diffusionDirection (NoiseAlgebra.direction u)).continuous

lemma equation6_coordinate_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X)
    (u : n × n × Bool) (r : Bool) (i j : n) :
    StronglyAdapted ℱ (matrixEntryCoordinate (fun t ω => equation6Coefficient (X t ω) u) r i j) :=
  matrixEntryCoordinate_adapted ℱ _
    (fun t => (continuous_equation6Coefficient u).comp_stronglyMeasurable (hXa t)) r i j

lemma equation6_coordinate_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (u : n × n × Bool) (r : Bool) (i j : n) :
    ∀ᵐ ω ∂P, Continuous (fun t =>
      matrixEntryCoordinate (fun t ω => equation6Coefficient (X t ω) u) r i j t ω) :=
  matrixEntryCoordinate_continuous _ (hXc.mono fun _ hc => (continuous_equation6Coefficient u).comp hc) r i j

lemma source_coordinate_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X)
    (a : Bool × (n × n × Bool)) (r : Bool) (i j : n) :
    StronglyAdapted ℱ (matrixEntryCoordinate (fun t ω => sourceDiffusion (X t ω) a) r i j) :=
  matrixEntryCoordinate_adapted ℱ _
    (fun t => (continuous_sourceDiffusion a).comp_stronglyMeasurable (hXa t)) r i j

lemma source_coordinate_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (a : Bool × (n × n × Bool)) (r : Bool) (i j : n) :
    ∀ᵐ ω ∂P, Continuous (fun t =>
      matrixEntryCoordinate (fun t ω => sourceDiffusion (X t ω) a) r i j t ω) :=
  matrixEntryCoordinate_continuous _ (hXc.mono fun _ hc => (continuous_sourceDiffusion a).comp hc) r i j

lemma equation6_coordinate_contraction (X : Matrix n n ℂ) (hX : X.IsHermitian)
    (a : Bool × (n × n × Bool)) (r : Bool) (i j : n) :
    ∑ u, (if r then (equation6Coefficient X u i j).im else (equation6Coefficient X u i j).re) *
      gammaRealCoefficient X u a =
      if r then (sourceDiffusion X a i j).im else (sourceDiffusion X a i j).re := by
  have h := equation6_contraction X hX a
  cases r
  · simpa [Matrix.sum_apply, Complex.real_smul, mul_comm] using
      congrArg (fun A : Matrix n n ℂ => (A i j).re) h
  · simpa [Matrix.sum_apply, Complex.real_smul, mul_comm] using
      congrArg (fun A : Matrix n n ℂ => (A i j).im) h

section Integral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))

/-- The normalized coordinate's integral representation, including its actual
zero initial value. No Brownian characterization is used by this equation. -/
theorem gamma_coordinate_residual (u : n × n × Bool) (T : ℝ≥0) :
    (fun ω => gammaCoordinate hB ℱ hBa hind X hXa hXc u T ω -
      gammaCoordinate hB ℱ hBa hind X hXa hXc u 0 ω) =ᵐ[P] fun ω =>
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (gammaIntegrand X u a)
        (gammaIntegrand_adapted ℱ X hXa u a) (gammaIntegrand_continuous X hXc u a) T ω := by
  filter_upwards [gammaCoordinate_zero_time hB ℱ hBa hind X hXa hXc u] with ω hz
  change gammaCoordinate hB ℱ hBa hind X hXa hXc u 0 ω = 0 at hz
  rw [hz, sub_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Conditional equation-(6) matrix-noise substitution. The literal Gamma
coordinates must be genuine Brownian motions in the same full filtration. -/
theorem matrix_rotation_substitution
    (hΓ : ∀ u, IsBrownianReal (gammaCoordinate hB ℱ hBa hind X hXa hXc u) P)
    (hΓind : ∀ u s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω -
        gammaCoordinate hB ℱ hBa hind X hXa hXc u s ω) inferInstance) (ℱ s) P)
    (hXH : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian) :
    ∀ᵐ ω ∂P, ∀ T r i j,
      (∑ u, continuousLocalIto (hΓ u) ℱ
        (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).1 (hΓind u)
        (matrixEntryCoordinate (fun t ω => equation6Coefficient (X t ω) u) r i j)
        (equation6_coordinate_adapted ℱ X hXa u r i j)
        (equation6_coordinate_continuous X hXc u r i j) T ω) =
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (matrixEntryCoordinate (fun t ω => sourceDiffusion (X t ω) a) r i j)
        (source_coordinate_adapted ℱ X hXa a r i j)
        (source_coordinate_continuous X hXc a r i j) T ω := by
  let F := fun u r i j => matrixEntryCoordinate (fun t ω => equation6Coefficient (X t ω) u) r i j
  have hFa u r i j := equation6_coordinate_adapted ℱ X hXa u r i j
  have hFc u r i j := equation6_coordinate_continuous X hXc u r i j
  let L := fun r i j a u t ω => F u r i j t ω * gammaIntegrand X u a t ω
  have hLa r i j a u : StronglyAdapted ℱ (L r i j a u) :=
    fun t => (hFa u r i j t).mul (gammaIntegrand_adapted ℱ X hXa u a t)
  have hLc r i j a u : ∀ᵐ ω ∂P, Continuous (fun t => L r i j a u t ω) :=
    ((hFc u r i j).and (gammaIntegrand_continuous X hXc u a)).mono fun _ h => h.1.mul h.2
  have hsub u r i j := integral_substitution B hB ℱ hBa hind
    (gammaCoordinate hB ℱ hBa hind X hXa hXc u) (hΓ u)
    (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).1 (hΓind u)
    (gammaIntegrand X u) (gammaIntegrand_adapted ℱ X hXa u)
    (gammaIntegrand_continuous X hXc u) (fun _ => 1)
    (fun a => Eventually.of_forall fun ω t => gammaIntegrand_bound X u a t ω)
    (gamma_coordinate_residual hB ℱ hBa hind X hXa hXc u)
    (F u r i j) (hFa u r i j) (hFc u r i j)
  have hlin r i j a := continuousLocalIto_finite_linear (hB a) ℱ (hBa a) (hind a)
    (fun _ : n × n × Bool => (1 : ℝ)) (L r i j a) (hLa r i j a) (hLc r i j a)
  have heq r i j a : ∀ᵐ ω ∂P, ∀ t,
      finiteLinearProcess (fun _ : n × n × Bool => (1 : ℝ)) (L r i j a) t ω =
      matrixEntryCoordinate (fun t ω => sourceDiffusion (X t ω) a) r i j t ω := by
    filter_upwards [hXH] with ω hh
    intro t
    simpa only [finiteLinearProcess, one_mul, L, F, matrixEntryCoordinate,
      complexCoordinate, gammaIntegrand] using equation6_coordinate_contraction (X t ω) (hh t) a r i j
  have hsource r i j a := continuousLocalIto_indistinguishable (hB a) ℱ (hBa a) (hind a)
    (finiteLinearProcess (fun _ : n × n × Bool => (1 : ℝ)) (L r i j a))
    (matrixEntryCoordinate (fun t ω => sourceDiffusion (X t ω) a) r i j)
    (finiteLinearProcess_adapted ℱ _ _ (hLa r i j a)) (source_coordinate_adapted ℱ X hXa a r i j)
    (finiteLinearProcess_continuous _ _ (hLc r i j a)) (source_coordinate_continuous X hXc a r i j)
    (heq r i j a)
  filter_upwards [ae_all_iff.mpr (fun u => ae_all_iff.mpr (fun r => ae_all_iff.mpr
      (fun i => ae_all_iff.mpr (hsub u r i)))),
    ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun i => ae_all_iff.mpr
      (fun j => ae_all_iff.mpr (hlin r i j)))),
    ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun i => ae_all_iff.mpr
      (fun j => ae_all_iff.mpr (hsource r i j))))] with ω hs hl hsrc
  intro T r i j
  calc
    _ = ∑ u, ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (L r i j a u) (hLa r i j a u) (hLc r i j a u) T ω :=
      Finset.sum_congr rfl fun u _ => hs u r i j T
    _ = ∑ a, ∑ u, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (L r i j a u) (hLa r i j a u) (hLc r i j a u) T ω := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => by
      have h := (hl r i j a T).symm.trans (hsrc r i j a T)
      simpa only [one_mul] using h

end Integral

end MatrixBougerol.MatrixRotationSubstitution
