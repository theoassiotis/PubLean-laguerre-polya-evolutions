import HuaPickrell.EndpointSemigroup
import ISDE.Finite.MatrixInvariantTests
import MatrixBougerol.Equation6TransitionKernel
import MatrixBougerol.ForcingPolynomialMomentsConstruction
import MatrixBougerol.GeneralInitialBougerolLawFixed
import MatrixBougerol.HermitianAffineExpectationRegularity

/-! Smooth fixed-time orbits of the actual Hua–Pickrell matrix kernels and
their decay estimates for the signed chamber generator core. -/

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder ProbabilityTheory

namespace ISDE.Finite

open CauchyMoments
open LaguerreGeneral.Internal (vectorPartial)
open MatrixBougerol
open MatrixBougerol.Equation6L2Uniqueness (equation6ItoSum)
open MatrixBougerol.Equation6TransitionKernel
open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.ForcingPolynomialMoments
open MatrixBougerol.GeneralInitialBougerolLawFixed
open MatrixBougerol.HermitianAffineExpectation
open MatrixBougerol.HermitianForcingIntegral
open MatrixBougerol.JointSourceMatrices
open MatrixBougerol.MatrixItoProduct (matrixEntryCoordinate)
open MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.VariationSDEConstruction
open OrbitalBeta.Draft (Row)

variable {N : ℕ}

noncomputable local instance huaPickrellHermitianNormedGroup (N : ℕ) : NormedAddCommGroup (HermitianMatrix N) :=
  inferInstance
noncomputable local instance huaPickrellHermitianNormedSpace (N : ℕ) : NormedSpace ℝ (HermitianMatrix N) :=
  inferInstance
noncomputable local instance huaPickrellDualNormedGroup (N : ℕ) : NormedAddCommGroup (HermitianMatrix N →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance huaPickrellDualNormedSpace (N : ℕ) : NormedSpace ℝ (HermitianMatrix N →L[ℝ] ℝ) :=
  inferInstance
noncomputable local instance huaPickrellHessianNormedGroup (N : ℕ) :
    NormedAddCommGroup (HermitianMatrix N →L[ℝ] HermitianMatrix N →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The ordinary fixed-time expectation of a Hermitian test. -/
noncomputable def huaPickrellMatrixKernelOrbit
    (κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N)) (t : ℝ≥0)
    (f : HermitianMatrix N → ℝ) (H : HermitianMatrix N) : ℝ :=
  ∫ Y, f Y ∂κ t H

/-- The ambient diagonal extension of the finite eigenvalue orbit. -/
noncomputable def huaPickrellMatrixDiagonalOrbit
    (κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N)) (t : ℝ≥0)
    (f : HermitianMatrix N → ℝ) : (Fin N → ℝ) → ℝ :=
  huaPickrellMatrixKernelOrbit κ t f ∘ hermitianDiagonalCLM N

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (C : (Fin N × Fin N × Bool) → ℝ≥0 → Ω → ℝ)
  (hC : ∀ a, IsBrownianReal (C a) P) (mC : ∀ a t, Measurable (C a t))
  (hpathC : iIndepFun (fun a ω t => C a t ω) P)
  (s : ℂ) (X : HermitianMatrix N → ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ)
  (hXa : ∀ H, StronglyAdapted (naturalFiltration mC) (X H))
  (hXc : ∀ H, ∀ᵐ ω ∂P, Continuous (fun t => X H t ω))
  (hXH : ∀ H t ω, (X H t ω).IsHermitian)
  (hX0 : ∀ H, X H 0 =ᵐ[P] fun _ => (H : Matrix (Fin N) (Fin N) ℂ))
  (hXI : ∀ H r i j T, (fun ω => matrixEntryCoordinate (X H) r i j T ω -
      matrixEntryCoordinate (X H) r i j 0 ω - ∫ u in Set.Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X H t ω)) r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hC (naturalFiltration mC) (stronglyAdapted_coordinate mC)
        (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
          (fun a => (hC a).toIsPreBrownianReal) mC hpathC a huv)
        (X H) (hXa H) (hXc H) r i j T)
  (κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N))
  (hκmap : ∀ t H, κ t H = P.map (fun ω => hermitianProjectionState (X H t ω)))

set_option maxHeartbeats 1000000 in
include hXH hX0 hXI hκmap in
/-- From the actual affine law and its finite-horizon moments, the matrix
orbit of a compact C² test is C² with quadratic decay of its derivatives. -/
theorem huaPickrellMatrixKernelOrbit_regular (t : ℝ≥0) (f : HermitianMatrix N → ℝ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    let u := huaPickrellMatrixKernelOrbit κ t f
    ContDiff ℝ 2 u ∧ ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ H, ‖u H‖ ≤ C₀ ∧ (1 + ‖H‖)^2 * ‖fderiv ℝ u H‖ ≤ C₁ ∧
        (1 + ‖H‖)^2 * ‖fderiv ℝ (fderiv ℝ u) H‖ ≤ C₂ := by
  let e := Fintype.equivFin (Bool × (Fin N × Fin N × Bool))
  let d := Fintype.card (Bool × (Fin N × Fin N × Bool))
  let Q := HuaPickrell.EndpointSemigroup.referenceMeasure d
  let D := HuaPickrell.EndpointSemigroup.referenceBasis d
  let B := fun a => D.B (e a)
  have hB a : IsBrownianReal (B a) Q := D.brownian (e a)
  have mB a t : Measurable (B a t) :=
    ((D.adapted (e a) t).mono (D.filtration.le t)).measurable
  have hpathB : iIndepFun (fun a ω t => B a t ω) Q :=
    D.independentPaths.precomp e.injective
  let ν := s.re + (N : ℝ) / 2
  let μ := Real.sqrt 2 * s.im
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := driver_increment_indep_past B hB mB hpathB
  let mW := fun a t => mB (true, a) t
  obtain ⟨L, J, hLW, hJW, hLc, _, hinit, hinv, hLI, _, _, hLmom, hJmom, hFmom⟩ :=
    exists_source_matrices_forcing_all_polynomial_moments B hB mB hpathB (-ν) μ
  let hLa := stronglyAdapted_transfer mW ℱ (W_adapted mB) L hLW
  let F := sourceForcingIntegral (fun a => hB (false, a)) ℱ
    (fun a => hBa (false, a)) (fun a => hind (false, a)) L μ hLa hLc
  have hL0 : L 0 =ᵐ[Q] fun _ => 1 := hinit.mono fun _ h => h.1
  have hFspec := sourceForcingIntegral_spec (fun a => hB (false, a)) ℱ
    (fun a => hBa (false, a)) (fun a => hind (false, a)) L μ hLa hLc
  have hcross a b (hab : a ≠ b) u v (_ : u ≤ v) :=
    distinct_increment_indepFun hpathC a b hab u v
  have hjoint a b (_ : a ≠ b) u v (huv : u ≤ v) :=
    pair_increment_indep_past (fun a => (hC a).toIsPreBrownianReal) mC hpathC a b huv
  have hAff (H : HermitianMatrix N) :
      κ t H = Q.map (fun ω => affineValue N (L t ω) (F t ω) H) := by
    have hLaw := any_equation6_solution_identDistrib_fixed_affine B hB mB hpathB s L hLW hLc hL0
      (by simpa only [Fintype.card_fin] using hLI)
      (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian C hC (naturalFiltration mC)
      (stronglyAdapted_coordinate mC)
      (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
        (fun a => (hC a).toIsPreBrownianReal) mC hpathC a huv)
      hpathC hcross hjoint (X H) (hXa H) (hXc H)
      (Eventually.of_forall fun ω u => hXH H u ω) (hX0 H) (hXI H) t
    rw [hκmap]
    exact (hLaw.comp (continuous_hermitianProjectionState N).measurable).map_eq
  obtain ⟨_, hLp⟩ := hLmom 3 t
  obtain ⟨_, hJp⟩ := hJmom 3 t
  obtain ⟨_, hFp⟩ := hFmom 2 t
  have hL16 : Integrable (fun ω => ‖L t ω‖ ^ 16) Q := by simpa using (hLp t le_rfl).1
  have hJ16 : Integrable (fun ω => ‖J t ω‖ ^ 16) Q := by simpa using (hJp t le_rfl).1
  have hF8 : Integrable (fun ω => ‖F t ω‖ ^ 8) Q := by simpa using (hFp t le_rfl).1
  have hLm : StronglyMeasurable (L t) := (hLW t).mono ((naturalFiltration mW).le t)
  have hJm : StronglyMeasurable (J t) := (hJW t).mono ((naturalFiltration mW).le t)
  have hFm : StronglyMeasurable (F t) := (hFspec.1 t).mono (ℱ.le t)
  have hJL : ∀ᵐ ω ∂Q, J t ω * L t ω = 1 := hinv.mono fun _ h => (h t).2.2.1
  have he : huaPickrellMatrixKernelOrbit κ t f = affineExpectation (P := Q) N (L t) (F t) f := by
    funext H
    unfold huaPickrellMatrixKernelOrbit affineExpectation
    rw [hAff]
    exact integral_map
      ((continuous_hermitianProjectionState N).measurable.comp
        (((hLm.measurable.mul measurable_const).mul
          (continuous_adjoint.measurable.comp hLm.measurable)).add hFm.measurable)).aemeasurable
      hf.continuous.measurable.aestronglyMeasurable
  dsimp only
  rw [he]
  exact affine_expectation_regular N (L t) (J t) (F t) hLm hJm hFm hL16 hJ16 hF8 hJL f hf hc

include hXH hX0 hXI hκmap in
/-- A smooth diagonal orbit has all its first derivatives bounded by an
inverse quadratic weight on the full coordinate space. -/
theorem huaPickrellMatrixDiagonalOrbit_regular_bound (t : ℝ≥0)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    let u := huaPickrellMatrixDiagonalOrbit κ t f
    ContDiff ℝ 2 u ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ z i,
      (1 + ‖z‖)^2 * ‖vectorPartial u i z‖ ≤ M := by
  let u := huaPickrellMatrixKernelOrbit κ t f
  let Diag := hermitianDiagonalCLM N
  obtain ⟨hu, _, M, _, _, hM, _, hBound⟩ :=
    huaPickrellMatrixKernelOrbit_regular C hC mC hpathC s X hXa hXc hXH hX0 hXI κ hκmap t f hf hc
  refine ⟨hu.comp Diag.contDiff, M, hM, fun z i => ?_⟩
  have hDeriv := ((hu.differentiable (by norm_num) (Diag z)).hasFDerivAt.comp z Diag.hasFDerivAt).fderiv
  have hDir : ‖Diag (Pi.single i (1 : ℝ))‖ = 1 := by
    change ‖(hermitianDiagonal (Pi.single i (1 : ℝ)) : HermitianMatrix N)‖ = 1
    rw [norm_hermitianDiagonal, Pi.norm_single, norm_one]
  have hPartial : ‖vectorPartial (huaPickrellMatrixDiagonalOrbit κ t f) i z‖ ≤
      ‖fderiv ℝ u (Diag z)‖ := by
    change ‖fderiv ℝ (u ∘ Diag) z (Pi.single i 1)‖ ≤ _
    rw [hDeriv, ContinuousLinearMap.comp_apply]
    simpa only [hDir, mul_one] using (fderiv ℝ u (Diag z)).le_opNorm (Diag (Pi.single i 1))
  have hDiag : ‖Diag z‖ = ‖z‖ := norm_hermitianDiagonal z
  exact (mul_le_mul_of_nonneg_left hPartial (sq_nonneg _)).trans
    (by simpa only [hDiag] using (hBound (Diag z)).2.1)

include hXH hX0 hXI hκmap in
/-- The ambient diagonal orbit is C² and its linearly weighted first
derivatives vanish at infinity on the closed signed chamber. -/
theorem huaPickrellMatrixDiagonalOrbit_regular (t : ℝ≥0)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    let u := huaPickrellMatrixDiagonalOrbit κ t f
    ContDiff ℝ 2 u ∧ ∀ i,
      Tendsto (fun x : Row N => (1 + ‖x.val‖) * ‖vectorPartial u i x.val‖)
        (cocompact (Row N)) (𝓝 0) := by
  let u := huaPickrellMatrixDiagonalOrbit κ t f
  obtain ⟨hu, M, _, hM⟩ := huaPickrellMatrixDiagonalOrbit_regular_bound C hC mC hpathC s X
    hXa hXc hXH hX0 hXI κ hκmap t f hf hc
  refine ⟨hu, fun i => ?_⟩
  have hTop : Tendsto (fun x : Row N => ‖x.val‖) (cocompact (Row N)) atTop :=
    tendsto_norm_cocompact_atTop.comp
      ((OrbitalBeta.Foundations.isClosed_row N).isClosedEmbedding_subtypeVal.tendsto_cocompact)
  have hInv : Tendsto (fun x : Row N => M / (1 + ‖x.val‖)) (cocompact (Row N)) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 hTop)).const_mul M)
  apply squeeze_zero (fun x => mul_nonneg (by positivity) (norm_nonneg _)) ?_ hInv
  intro x
  apply (le_div_iff₀ (by positivity : 0 < 1 + ‖x.val‖)).mpr
  have hx := hM x.val i
  nlinarith only [hx]

end

end ISDE.Finite
