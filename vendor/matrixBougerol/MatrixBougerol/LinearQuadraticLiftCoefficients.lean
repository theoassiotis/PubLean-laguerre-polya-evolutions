module

public import MatrixBougerol.GeneralSDEInitialStabilitySource
public import LaguerreEvolution.Internal.FiniteVectorTaylor

/-! The genuine homogeneous quadratic tensor lift of finite real linear
coefficients. All lifted coefficients are actual continuous linear maps. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal

namespace MatrixBougerol.LinearQuadraticLift

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

noncomputable def quadraticLift (x : ι → ℝ) : ι × ι → ℝ := fun p => x p.1*x p.2

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_quadraticLift : Continuous (quadraticLift (ι := ι)) :=
  continuous_pi fun p => (continuous_apply p.1).mul (continuous_apply p.2)

/-- Tensor action, defined on the full coordinate space, not only rank-one tensors. -/
noncomputable def tensorMap (L R : (ι → ℝ) →L[ℝ] (ι → ℝ)) :
    (ι × ι → ℝ) →L[ℝ] (ι × ι → ℝ) :=
  ContinuousLinearMap.pi fun p => ∑ i : ι, ∑ j : ι,
    (L (Pi.single i 1) p.1*R (Pi.single j 1) p.2) • ContinuousLinearMap.proj (i,j)

lemma tensorMap_apply (L R : (ι → ℝ) →L[ℝ] (ι → ℝ)) (y : ι × ι → ℝ) (p : ι × ι) :
    tensorMap L R y p = ∑ i : ι, ∑ j : ι,
      (L (Pi.single i 1) p.1*R (Pi.single j 1) p.2)*y (i,j) := by
  simp only [tensorMap,ContinuousLinearMap.pi_apply,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]

lemma tensorMap_quadraticLift (L R : (ι → ℝ) →L[ℝ] (ι → ℝ)) (x : ι → ℝ) (p : ι × ι) :
    tensorMap L R (quadraticLift x) p = L x p.1*R x p.2 := by
  have hl := finite_vector_linear_expansion ((ContinuousLinearMap.proj p.1).comp L) x
  have hr := finite_vector_linear_expansion ((ContinuousLinearMap.proj p.2).comp R) x
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply] at hl hr
  calc
    _ = ∑ i : ι, ∑ j : ι, (x i*L (Pi.single i 1) p.1)*(x j*R (Pi.single j 1) p.2) := by
      rw [tensorMap_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [quadraticLift]
      ring
    _ = (∑ i, x i*L (Pi.single i 1) p.1)*(∑ j, x j*R (Pi.single j 1) p.2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      exact (Finset.mul_sum ..).symm
    _ = _ := by rw [← hl,← hr]

noncomputable def liftDrift (A : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (S : α → (ι → ℝ) →L[ℝ] (ι → ℝ)) : (ι × ι → ℝ) →L[ℝ] (ι × ι → ℝ) :=
  tensorMap A (.id ℝ _) + tensorMap (.id ℝ _) A + ∑ a, tensorMap (S a) (S a)

noncomputable def liftDiffusion (S : α → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (a : α) : (ι × ι → ℝ) →L[ℝ] (ι × ι → ℝ) :=
  tensorMap (S a) (.id ℝ _) + tensorMap (.id ℝ _) (S a)

lemma liftDrift_quadraticLift (A : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (S : α → (ι → ℝ) →L[ℝ] (ι → ℝ)) (x : ι → ℝ) (p : ι × ι) :
    liftDrift A S (quadraticLift x) p = x p.1*A x p.2+x p.2*A x p.1+
      ∑ a, S a x p.1*S a x p.2 := by
  simp only [liftDrift,_root_.add_apply,_root_.sum_apply,Pi.add_apply,Finset.sum_apply,
    tensorMap_quadraticLift,ContinuousLinearMap.id_apply]
  ring

omit [Fintype α] in
lemma liftDiffusion_quadraticLift (S : α → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (a : α) (x : ι → ℝ) (p : ι × ι) :
    liftDiffusion S a (quadraticLift x) p = x p.1*S a x p.2+x p.2*S a x p.1 := by
  change tensorMap (S a) (.id ℝ _) (quadraticLift x) p + tensorMap (.id ℝ _) (S a) (quadraticLift x) p = _
  simp only [tensorMap_quadraticLift,ContinuousLinearMap.id_apply]
  ring

omit [DecidableEq ι] in
lemma coordinate_lipschitz (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) (i : ι) :
    LipschitzWith ‖L‖₊ (fun x => L x i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_eq_norm,map_sub,Pi.sub_apply,coe_nnnorm] using
    (norm_le_pi_norm (L (x-y)) i).trans (L.le_opNorm (x-y))

noncomputable def noiseBound (S : α → (ι → ℝ) →L[ℝ] (ι → ℝ)) : ℝ≥0 := ∑ a, ‖S a‖₊

omit [DecidableEq ι] in
lemma diffusion_coordinate_lipschitz (S : α → (ι → ℝ) →L[ℝ] (ι → ℝ)) (i : ι) (a : α) :
    LipschitzWith (noiseBound S) (fun x => S a x i) :=
  (coordinate_lipschitz (S a) i).weaken
    (Finset.single_le_sum (fun b _ => show (0:ℝ≥0) ≤ ‖S b‖₊ from bot_le) (Finset.mem_univ a))

omit [DecidableEq ι] in
lemma norm_quadraticLift (x : ι → ℝ) : ‖quadraticLift x‖ = ‖x‖^2 := by
  have hu : ‖quadraticLift x‖ ≤ ‖x‖^2 := by
    apply (pi_norm_le_iff_of_nonneg (sq_nonneg ‖x‖)).mpr
    intro p
    simpa only [quadraticLift,norm_mul,pow_two] using
      mul_le_mul (norm_le_pi_norm x p.1) (norm_le_pi_norm x p.2) (norm_nonneg _) (norm_nonneg _)
  have hx : ‖x‖ ≤ Real.sqrt ‖quadraticLift x‖ := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    have h := norm_le_pi_norm (quadraticLift x) (i,i)
    change ‖x i*x i‖ ≤ ‖quadraticLift x‖ at h
    simpa only [norm_mul,pow_two] using h
  have hs := Real.sq_sqrt (norm_nonneg (quadraticLift x))
  nlinarith only [hu,hx,hs,norm_nonneg x,Real.sqrt_nonneg ‖quadraticLift x‖]

end MatrixBougerol.LinearQuadraticLift
