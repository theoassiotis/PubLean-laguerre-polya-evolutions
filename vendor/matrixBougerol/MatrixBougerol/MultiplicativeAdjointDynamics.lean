module

public import MatrixBougerol.NaturalMultiplicativeProcess

/-!
# Actual inverse-adjoint dynamics

Conjugate transposition acts on literal real coordinates and on actual local
Itô integrals. The resulting diffusion is negative right multiplication by
the adjoint Brownian direction, with the unchanged factor 1/sqrt(2).
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MultiplicativeInverseCoordinates
open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.ContinuousLocalItoLinearity MatrixBougerol.FiniteLinearItoAssembly

namespace MatrixBougerol.MultiplicativeAdjointDynamics

noncomputable def adjointCoordinates {n : Type*} (z : n × n × Bool → ℝ)
    (c : n × n × Bool) : ℝ := (if c.2.2 then (-1 : ℝ) else 1) * z (c.2.1,c.1,c.2.2)

lemma matrixOfCoordinates_adjoint {n : Type*} (z : n × n × Bool → ℝ) :
    matrixOfCoordinates (adjointCoordinates z) = (matrixOfCoordinates z)ᴴ := by
  ext i j
  apply Complex.ext <;> simp [matrixOfCoordinates, adjointCoordinates, Matrix.conjTranspose_apply]

lemma adjointCoordinates_involutive {n : Type*} (z : n × n × Bool → ℝ) :
    adjointCoordinates (adjointCoordinates z) = z := by
  funext ⟨i,j,b⟩
  cases b <;> simp [adjointCoordinates]

lemma continuous_adjointCoordinates {n : Type*} : Continuous (adjointCoordinates (n := n)) := by
  apply continuous_pi
  intro c
  exact continuous_const.mul (continuous_apply _)

noncomputable def adjointInverseDiffusionCoordinates {n : Type*} [Fintype n] [DecidableEq n]
    (j : n × n × Bool) (z : n × n × Bool → ℝ) : n × n × Bool → ℝ :=
  adjointCoordinates (inverseDiffusionCoordinates j (adjointCoordinates z))

lemma continuous_adjointInverseDiffusionCoordinates {n : Type*} [Fintype n] [DecidableEq n]
    (j : n × n × Bool) : Continuous (adjointInverseDiffusionCoordinates j) :=
  continuous_adjointCoordinates.comp
    ((lipschitzWith_inverseDiffusionCoordinates j).continuous.comp continuous_adjointCoordinates)

/-- The literal matrix diffusion is −A dW† / sqrt(2). -/
lemma matrixOfCoordinates_adjointInverseDiffusion {n : Type*} [Fintype n] [DecidableEq n]
    (j : n × n × Bool) (z : n × n × Bool → ℝ) :
    matrixOfCoordinates (adjointInverseDiffusionCoordinates j z) =
      (-InverseAlgebra.noiseScale) • (matrixOfCoordinates z * (NoiseAlgebra.direction j)ᴴ) := by
  rw [adjointInverseDiffusionCoordinates, matrixOfCoordinates_adjoint,
    matrixOfCoordinates_inverseDiffusion, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, matrixOfCoordinates_adjoint, Matrix.conjTranspose_conjTranspose]
  rfl

lemma continuousLocalIto_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (r : ℝ) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ t,
      continuousLocalIto hB ℱ hBa hind (fun t ω => r * K t ω)
        (fun t => (hKa t).const_mul r) (hKc.mono fun _ h => continuous_const.mul h) t ω =
      r * continuousLocalIto hB ℱ hBa hind K hKa hKc t ω := by
  have h := continuousLocalIto_finite_linear hB ℱ hBa hind
    (fun _ : Unit => r) (fun _ => K) (fun _ => hKa) (fun _ => hKc)
  have heq : finiteLinearProcess (fun _ : Unit => r) (fun _ => K) = (fun t ω => r * K t ω) := by
    funext t ω
    simp [finiteLinearProcess]
  have he := ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq hB ℱ hBa hind _ _
    (finiteLinearProcess_adapted ℱ _ (fun _ : Unit => K) (fun _ => hKa))
    (fun t => (hKa t).const_mul r)
    (finiteLinearProcess_continuous _ (fun _ : Unit => K) (fun _ => hKc))
    (hKc.mono fun _ hc => continuous_const.mul hc) heq
  filter_upwards [h] with ω hω
  intro t
  rw [← he]
  simpa only [Fintype.sum_unique] using hω t

set_option backward.isDefEq.respectTransparency false in


theorem inverse_adjoint_dynamics
    {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (ν : ℝ) (K : ℝ≥0 → Ω → n × n × Bool → ℝ)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hKI : ∀ c S, (fun ω => K S ω c - K 0 ω c -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), driftCoordinates (-ν) (K u.toNNReal ω) c) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => inverseDiffusionCoordinates j (K t ω) c)
        (fun t => ((continuous_apply c).comp (lipschitzWith_inverseDiffusionCoordinates j).continuous).comp_stronglyMeasurable (hKa t))
        (hKc.mono fun _ hc => ((continuous_apply c).comp (lipschitzWith_inverseDiffusionCoordinates j).continuous).comp hc) S ω) :
    ∀ c S, (fun ω => adjointCoordinates (K S ω) c - adjointCoordinates (K 0 ω) c -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), driftCoordinates (-ν) (adjointCoordinates (K u.toNNReal ω)) c) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => adjointInverseDiffusionCoordinates j (adjointCoordinates (K t ω)) c)
        (fun t => ((continuous_apply c).comp ((continuous_adjointInverseDiffusionCoordinates j).comp continuous_adjointCoordinates)).comp_stronglyMeasurable (hKa t))
        (hKc.mono fun _ hc => ((continuous_apply c).comp ((continuous_adjointInverseDiffusionCoordinates j).comp continuous_adjointCoordinates)).comp hc) S ω := by
  intro c S
  let r : ℝ := if c.2.2 then -1 else 1
  let d : n × n × Bool := (c.2.1,c.1,c.2.2)
  have hlin j := continuousLocalIto_const_mul (hB j) ℱ (hBa j) (hind j) r
    (fun t ω => inverseDiffusionCoordinates j (K t ω) d)
    (fun t => ((continuous_apply d).comp (lipschitzWith_inverseDiffusionCoordinates j).continuous).comp_stronglyMeasurable (hKa t))
    (hKc.mono fun _ hc => ((continuous_apply d).comp (lipschitzWith_inverseDiffusionCoordinates j).continuous).comp hc)
  filter_upwards [hKI d S, ae_all_iff.mpr hlin] with ω hω hlinω
  have h := congrArg (fun x : ℝ => r * x) hω
  rw [Finset.mul_sum] at h
  have hd : (∫ u in Ioc (0 : ℝ) (S : ℝ), driftCoordinates (-ν) (adjointCoordinates (K u.toNNReal ω)) c) =
      r * ∫ u in Ioc (0 : ℝ) (S : ℝ), driftCoordinates (-ν) (K u.toNNReal ω) d := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by
      simp only [driftCoordinates, Pi.smul_apply, smul_eq_mul, adjointCoordinates, r, d]
      ring
  rw [hd]
  calc
    _ = r * (K S ω d - K 0 ω d - ∫ u in Ioc (0 : ℝ) (S : ℝ), driftCoordinates (-ν) (K u.toNNReal ω) d) := by
      simp only [adjointCoordinates, r, d]
      ring
    _ = _ := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← hlinω j S]
      congr 2
      funext t ω
      simp only [adjointInverseDiffusionCoordinates, adjointCoordinates_involutive]
      rfl

lemma continuous_joint_adjoint_diffusion_coordinate {n : Type*} [Fintype n] [DecidableEq n]
    (j c : n × n × Bool) : Continuous (fun z : Bool → n × n × Bool → ℝ =>
      adjointInverseDiffusionCoordinates j (adjointCoordinates (z false)) c) :=
  ((continuous_apply c).comp ((continuous_adjointInverseDiffusionCoordinates j).comp
    continuous_adjointCoordinates)).comp (continuous_apply false)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse-adjoint equation for an actual constructed natural-filtration
source multiplicative matrix, with no supplied solution or inverse premise. -/
theorem exists_natural_inverse_adjoint_solution
    {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) P)
    (mB : ∀ j t, Measurable (B j t))
    (hpath : iIndepFun (fun j ω t => B j t ω) P) (ν : ℝ) :
    ∃ Z : ℝ≥0 → Ω → Bool → n × n × Bool → ℝ,
    ∃ hZa : StronglyAdapted (naturalFiltration mB) Z,
    ∃ hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω),
      (∀ᵐ ω ∂P, ∀ b, matrixOfCoordinates (Z 0 ω b) = 1) ∧
      (∀ b c S, (fun ω => Z S ω b c - Z 0 ω b c -
        ∫ u in Ioc (0 : ℝ) (S : ℝ), jointDriftCoordinates ν (Z u.toNNReal ω) b c) =ᵐ[P]
        fun ω => ∑ j, continuousLocalIto (hB j) (naturalFiltration mB)
          (stronglyAdapted_coordinate mB j)
          (fun s t hst => coordinate_increment_indep_past (s := s) (t := t)
            (fun j => (hB j).toIsPreBrownianReal) mB hpath j hst)
          (fun t ω => jointDiffusionCoordinates j (Z t ω) b c)
          (fun t => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp_stronglyMeasurable (hZa t))
          (hZc.mono fun _ hc => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp hc) S ω) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (matrixOfCoordinates (Z t ω true)) ∧
        matrixOfCoordinates (Z t ω false) = (matrixOfCoordinates (Z t ω true))⁻¹ ∧
        (matrixOfCoordinates (Z t ω false))ᴴ = ((matrixOfCoordinates (Z t ω true))ᴴ)⁻¹) ∧
      (∀ c S, (fun ω => adjointCoordinates (Z S ω false) c - adjointCoordinates (Z 0 ω false) c -
        ∫ u in Ioc (0 : ℝ) (S : ℝ), driftCoordinates (-ν) (adjointCoordinates (Z u.toNNReal ω false)) c) =ᵐ[P]
        fun ω => ∑ j, continuousLocalIto (hB j) (naturalFiltration mB)
          (stronglyAdapted_coordinate mB j)
          (fun s t hst => coordinate_increment_indep_past (s := s) (t := t)
            (fun j => (hB j).toIsPreBrownianReal) mB hpath j hst)
          (fun t ω => adjointInverseDiffusionCoordinates j (adjointCoordinates (Z t ω false)) c)
          (fun t => (continuous_joint_adjoint_diffusion_coordinate j c).comp_stronglyMeasurable (hZa t))
          (hZc.mono fun _ hc => (continuous_joint_adjoint_diffusion_coordinate j c).comp hc) S ω) := by
  obtain ⟨Z, hZa, hZc, hZ0, hZI, hinv⟩ :=
    NaturalMultiplicativeProcess.exists_natural_multiplicative_solution B hB mB hpath ν
  refine ⟨Z, hZa, hZc, hZ0, hZI, hinv, ?_⟩
  have hKa : StronglyAdapted (naturalFiltration mB) (fun t ω => Z t ω false) :=
    fun t => (continuous_apply false).comp_stronglyMeasurable (hZa t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω false) :=
    hZc.mono fun _ hc => (continuous_apply false).comp hc
  have hKI c S : (fun ω => Z S ω false c - Z 0 ω false c -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), driftCoordinates (-ν) (Z u.toNNReal ω false) c) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) (naturalFiltration mB)
        (stronglyAdapted_coordinate mB j)
        (fun s t hst => coordinate_increment_indep_past (s := s) (t := t)
          (fun j => (hB j).toIsPreBrownianReal) mB hpath j hst)
        (fun t ω => inverseDiffusionCoordinates j (Z t ω false) c)
        (fun t => ((continuous_apply c).comp (lipschitzWith_inverseDiffusionCoordinates j).continuous).comp_stronglyMeasurable (hKa t))
        (hKc.mono fun _ hc => ((continuous_apply c).comp (lipschitzWith_inverseDiffusionCoordinates j).continuous).comp hc) S ω := by
    simpa only [jointDriftCoordinates, jointDiffusionCoordinates, Bool.false_eq_true, ↓reduceIte] using hZI false c S
  exact inverse_adjoint_dynamics B hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
    (fun j s t hst => coordinate_increment_indep_past
      (fun j => (hB j).toIsPreBrownianReal) mB hpath j hst)
    ν (fun t ω => Z t ω false) hKa hKc hKI

end MatrixBougerol.MultiplicativeAdjointDynamics
