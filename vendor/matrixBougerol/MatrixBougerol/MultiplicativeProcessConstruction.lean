module

public import MatrixBougerol.JointMultiplicativeProduct
public import MatrixBougerol.ZeroDriftSDE
public import MatrixBougerol.DeterministicExponentialIto

/-!
Finite coordinate adapters for constructing the joint multiplicative process
from the genuine globally Lipschitz zero-drift SDE solver. These preserve all
Brownian coordinates, rather than replacing the shared noise by diagonal noise.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MultiplicativeInverseCoordinates

namespace MatrixBougerol.MultiplicativeProcessConstruction

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def stateEquiv : (Bool × (n × n × Bool)) ≃ Fin (Fintype.card (Bool × (n × n × Bool))) :=
  Fintype.equivFin _

noncomputable def driverEquiv : (n × n × Bool) ≃ Fin (Fintype.card (n × n × Bool)) :=
  Fintype.equivFin _

noncomputable def unflatten (z : Fin (Fintype.card (Bool × (n × n × Bool))) → ℝ)
    (b : Bool) (c : n × n × Bool) : ℝ := z (stateEquiv (b,c))

omit [DecidableEq n] in
lemma norm_unflatten_le (z : Fin (Fintype.card (Bool × (n × n × Bool))) → ℝ) :
    ‖unflatten z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro b
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro c
  exact norm_le_pi_norm z _

omit [DecidableEq n] in
lemma lipschitzWith_unflatten : LipschitzWith 1 (unflatten (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hs : unflatten z - unflatten w = unflatten (z - w) := by
    funext b c
    rfl
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul, hs] using norm_unflatten_le (z - w)

noncomputable def flattenedDiffusion
    (z : Fin (Fintype.card (Bool × (n × n × Bool))) → ℝ)
    (i : Fin (Fintype.card (Bool × (n × n × Bool))))
    (a : Fin (Fintype.card (n × n × Bool))) : ℝ :=
  jointDiffusionCoordinates (driverEquiv.symm a) (unflatten z)
    (stateEquiv.symm i).1 (stateEquiv.symm i).2

lemma lipschitzWith_flattenedDiffusion (i : Fin (Fintype.card (Bool × (n × n × Bool))))
    (a : Fin (Fintype.card (n × n × Bool))) :
    LipschitzWith ‖InverseAlgebra.noiseScale‖₊ (fun z => flattenedDiffusion (n := n) z i a) := by
  simpa only [mul_one, flattenedDiffusion, Function.comp_def] using
    (lipschitzWith_jointDiffusionCoordinate (driverEquiv.symm a) (stateEquiv.symm i).2
      (stateEquiv.symm i).1).comp lipschitzWith_unflatten

lemma flattenedDiffusion_growth (z : Fin (Fintype.card (Bool × (n × n × Bool))) → ℝ)
    (i : Fin (Fintype.card (Bool × (n × n × Bool))))
    (a : Fin (Fintype.card (n × n × Bool))) :
    ‖flattenedDiffusion (n := n) z i a‖ ≤ ‖InverseAlgebra.noiseScale‖₊ * (1 + ‖z‖) := by
  have h1 := norm_le_pi_norm (jointDiffusionCoordinates (driverEquiv.symm a) (unflatten z)
    (stateEquiv.symm i).1) (stateEquiv.symm i).2
  have h2 := norm_le_pi_norm (jointDiffusionCoordinates (driverEquiv.symm a) (unflatten z))
    (stateEquiv.symm i).1
  have h3 := norm_jointDiffusionCoordinates_le (driverEquiv.symm a) (unflatten z)
  change ‖jointDiffusionCoordinates _ _ _ _‖ ≤ _
  exact (h1.trans (h2.trans h3)).trans
    (mul_le_mul_of_nonneg_left ((norm_unflatten_le z).trans (by linarith)) (abs_nonneg _))

set_option backward.isDefEq.respectTransparency false in
/-- A constructed joint multiplicative/inverse process at zero drift. The
actual SDE is produced by Picard iteration; invertibility is then proved by
the actual matrix Itô product rule. No solution-existence premise is used. -/
theorem exists_joint_zeroDrift_solution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P) :
    ∃ Z : ℝ≥0 → Ω → Bool → n × n × Bool → ℝ,
    ∃ hZa : StronglyAdapted ℱ Z,
    ∃ hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω),
      (∀ᵐ ω ∂P, ∀ b, matrixOfCoordinates (Z 0 ω b) = 1) ∧
      (∀ b c S, (fun ω => Z S ω b c - Z 0 ω b c -
        ∫ u in Ioc (0 : ℝ) (S : ℝ), jointDriftCoordinates 0 (Z u.toNNReal ω) b c) =ᵐ[P]
        fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
          (fun t ω => jointDiffusionCoordinates j (Z t ω) b c)
          (fun t => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp_stronglyMeasurable (hZa t))
          (hZc.mono fun _ hc => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp hc) S ω) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (matrixOfCoordinates (Z t ω true)) ∧
        matrixOfCoordinates (Z t ω false) = (matrixOfCoordinates (Z t ω true))⁻¹) := by
  let BF := fun a => B (driverEquiv.symm a)
  let ξ : Ω → Fin (Fintype.card (Bool × (n × n × Bool))) → ℝ :=
    fun _ i => coordinatesOfMatrix (1 : Matrix n n ℂ) (stateEquiv.symm i).2
  obtain ⟨X, hXa, hXc, J, _, hX0, _, _, _, hcan, _⟩ :=
    ZeroDriftSDE.exists_zeroDrift_sde _ _ BF (fun a => hB (driverEquiv.symm a)) ℱ
      (fun a => hBa (driverEquiv.symm a)) (fun a => hind (driverEquiv.symm a))
      flattenedDiffusion ‖InverseAlgebra.noiseScale‖₊ ‖InverseAlgebra.noiseScale‖₊
      lipschitzWith_flattenedDiffusion flattenedDiffusion_growth ξ stronglyMeasurable_const (memLp_const _)
  let Z := fun t ω => unflatten (X t ω)
  have hZa : StronglyAdapted ℱ Z := fun t =>
    lipschitzWith_unflatten.continuous.comp_stronglyMeasurable (hXa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    hXc.mono fun _ hc => lipschitzWith_unflatten.continuous.comp hc
  have hZ0 : ∀ᵐ ω ∂P, ∀ b, matrixOfCoordinates (Z 0 ω b) = 1 := by
    filter_upwards [hX0] with ω hω
    intro b
    have hz : Z 0 ω b = coordinatesOfMatrix (1 : Matrix n n ℂ) := by
      funext c
      change X 0 ω (stateEquiv (b,c)) = _
      rw [hω]
      simp only [ξ, Equiv.symm_apply_apply]
    rw [hz, matrixOfCoordinates_coordinatesOfMatrix]
  have hZI b c S : (fun ω => Z S ω b c - Z 0 ω b c -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), jointDriftCoordinates 0 (Z u.toNNReal ω) b c) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => jointDiffusionCoordinates j (Z t ω) b c)
        (fun t => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp_stronglyMeasurable (hZa t))
        (hZc.mono fun _ hc => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp hc) S ω := by
    filter_upwards [hcan] with ω hω
    have he := hω S (stateEquiv (b,c))
    change Z S ω b c - Z 0 ω b c = _ at he
    simpa only [jointDriftCoordinates, driftCoordinates, ite_self, neg_zero, zero_smul,
      Pi.zero_apply, integral_zero, sub_zero] using he.trans (by
        rw [← (driverEquiv (n := n)).sum_comp]
        apply Finset.sum_congr rfl
        intro j _
        simp only [flattenedDiffusion, BF, Z, Equiv.symm_apply_apply])
  exact ⟨Z, hZa, hZc, hZ0, hZI,
    JointMultiplicativeProduct.joint_solution_inverse B hB ℱ hBa hind hcross hjoint
      0 Z hZa hZc hZ0 hZI⟩

omit [Fintype n] in
/-- Each block of the joint diffusion is homogeneous in its own matrix. -/
lemma jointDiffusion_block_scale (e : Bool → ℝ) (z : Bool → n × n × Bool → ℝ)
    (j : n × n × Bool) (b : Bool) (c : n × n × Bool) :
    jointDiffusionCoordinates j (fun q => e q • z q) b c =
      e b * jointDiffusionCoordinates j z b c := by
  cases b <;>
    simp only [jointDiffusionCoordinates, Bool.false_eq_true, ↓reduceIte,
      inverseDiffusionCoordinates, transposeCoordinates, Pi.neg_apply, diffusionCoordinates,
      Pi.smul_apply, smul_eq_mul]
  all_goals split_ifs <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- The actual joint multiplicative process and inverse, with arbitrary
real drift ν and precisely the paper's 1/sqrt(2) Brownian coefficient.
There is no supplied solution or invertibility assumption. -/
theorem exists_joint_multiplicative_solution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (ν : ℝ) :
    ∃ Z : ℝ≥0 → Ω → Bool → n × n × Bool → ℝ,
    ∃ hZa : StronglyAdapted ℱ Z,
    ∃ hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω),
      (∀ᵐ ω ∂P, ∀ b, matrixOfCoordinates (Z 0 ω b) = 1) ∧
      (∀ b c S, (fun ω => Z S ω b c - Z 0 ω b c -
        ∫ u in Ioc (0 : ℝ) (S : ℝ), jointDriftCoordinates ν (Z u.toNNReal ω) b c) =ᵐ[P]
        fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
          (fun t ω => jointDiffusionCoordinates j (Z t ω) b c)
          (fun t => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp_stronglyMeasurable (hZa t))
          (hZc.mono fun _ hc => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp hc) S ω) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (matrixOfCoordinates (Z t ω true)) ∧
        matrixOfCoordinates (Z t ω false) = (matrixOfCoordinates (Z t ω true))⁻¹) := by
  obtain ⟨Z₀, hZ₀a, hZ₀c, hZ₀0, hZ₀I, _⟩ := exists_joint_zeroDrift_solution B hB ℱ hBa hind hcross hjoint
  let v := fun b : Bool => if b then ν else -ν
  let Z : ℝ≥0 → Ω → Bool → n × n × Bool → ℝ :=
    fun t ω b c => Real.exp (v b * (t : ℝ)) * Z₀ t ω b c
  have hZa : StronglyAdapted ℱ Z := by
    intro t
    exact (continuous_pi fun b => continuous_pi fun c =>
      continuous_const.mul ((continuous_apply c).comp (continuous_apply b))).comp_stronglyMeasurable (hZ₀a t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hZ₀c] with ω hc
    exact continuous_pi fun b => continuous_pi fun c =>
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        ((continuous_apply c).comp ((continuous_apply b).comp hc))
  have hZ0 : ∀ᵐ ω ∂P, ∀ b, matrixOfCoordinates (Z 0 ω b) = 1 := by
    filter_upwards [hZ₀0] with ω hω
    intro b
    simpa only [Z, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul] using hω b
  have hZI b c S : (fun ω => Z S ω b c - Z 0 ω b c -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), jointDriftCoordinates ν (Z u.toNNReal ω) b c) =ᵐ[P]
      fun ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => jointDiffusionCoordinates j (Z t ω) b c)
        (fun t => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp_stronglyMeasurable (hZa t))
        (hZc.mono fun _ hc => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp hc) S ω := by
    let X := fun t ω => Z₀ t ω b c
    let K := fun j t ω => jointDiffusionCoordinates j (Z₀ t ω) b c
    have hXa : StronglyAdapted ℱ X := fun t => (continuous_apply c).comp_stronglyMeasurable
      ((continuous_apply b).comp_stronglyMeasurable (hZ₀a t))
    have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := hZ₀c.mono fun _ hc =>
      (continuous_apply c).comp ((continuous_apply b).comp hc)
    have hKa j : StronglyAdapted ℱ (K j) := fun t =>
      (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp_stronglyMeasurable (hZ₀a t)
    have hKc j : ∀ᵐ ω ∂P, Continuous (fun t => K j t ω) := hZ₀c.mono fun _ hc =>
      (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp hc
    have hXI T : (fun ω => X T ω - X 0 ω) =ᵐ[P] fun ω => ∑ j,
        continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) T ω := by
      simpa only [jointDriftCoordinates, driftCoordinates, ite_self, neg_zero,
        zero_smul, Pi.zero_apply, integral_zero, sub_zero] using hZ₀I b c T
    have he := DeterministicExponentialIto.expScale_zeroDrift_sde B hB ℱ hBa hind hcross hjoint
      (v b) X hXa hXc K hKa hKc hXI
    have hσ j : DeterministicExponentialIto.expScale (v b) (K j) =
        (fun t ω => jointDiffusionCoordinates j (Z t ω) b c) := by
      funext t ω
      exact (jointDiffusion_block_scale (fun q => Real.exp (v q * (t : ℝ))) (Z₀ t ω) j b c).symm
    filter_upwards [he] with ω hω
    have hr := hω S
    change Z S ω b c - Z 0 ω b c - (∫ u in Ioc (0 : ℝ) (S : ℝ), v b * Z u.toNNReal ω b c) = _ at hr
    have hd : (fun u : ℝ => v b * Z u.toNNReal ω b c) =
        (fun u => jointDriftCoordinates ν (Z u.toNNReal ω) b c) := rfl
    rw [hd] at hr
    refine hr.trans (Finset.sum_congr rfl fun j _ => ?_)
    have hj := ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq (hB j) ℱ (hBa j) (hind j)
      _ _ (DeterministicExponentialIto.expScale_adapted ℱ (v b) (K j) (hKa j))
      (fun t => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp_stronglyMeasurable (hZa t))
      (DeterministicExponentialIto.expScale_continuous (v b) (K j) (hKc j))
      (hZc.mono fun _ hc => (lipschitzWith_jointDiffusionCoordinate j c b).continuous.comp hc) (hσ j)
    exact congrFun (congrFun hj S) ω
  exact ⟨Z, hZa, hZc, hZ0, hZI,
    JointMultiplicativeProduct.joint_solution_inverse B hB ℱ hBa hind hcross hjoint
      ν Z hZa hZc hZ0 hZI⟩

end MatrixBougerol.MultiplicativeProcessConstruction
