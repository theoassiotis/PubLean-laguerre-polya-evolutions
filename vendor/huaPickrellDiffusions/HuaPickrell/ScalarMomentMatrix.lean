module

public import HuaPickrell.ScalarMomentIto
public import LaguerreEvolution.Internal.ForwardLinearODE
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-! The finite triangular moment system of the actual affine scalar paths. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace HuaPickrell
namespace ScalarMoments

open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def leading (c : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1) + c * (k : ℝ)

private theorem second_deriv_power (k : ℕ) (z : ℝ) :
    deriv (deriv (fun y : ℝ => y ^ k)) z =
      (k : ℝ) * ((k : ℝ) - 1) * z ^ (k - 2) := by
  have he : deriv (fun y : ℝ => y ^ k) = fun y => (k : ℝ) * y ^ (k - 1) :=
    funext fun y => (hasDerivAt_pow k y).deriv
  rw [he, ((hasDerivAt_pow (k - 1) z).const_mul (k : ℝ)).deriv]
  obtain _ | k := k
  · simp
  · rw [show k + 1 - 2 = k - 1 by omega]
    simp only [Nat.succ_sub_one, Nat.cast_succ, add_sub_cancel_right]
    ring

/-- The monomial generator is triangular, including degrees zero and one. -/
theorem affine_monomial_generator (c d : ℝ) (k : ℕ) (z : ℝ) :
    (affinePolynomialGenerator c d (Polynomial.X ^ k)).eval z =
      leading c k * z ^ k + (d * (k : ℝ)) * z ^ (k - 1) +
        ((k : ℝ) * ((k : ℝ) - 1)) * z ^ (k - 2) := by
  rw [affinePolynomialGenerator_eval]
  have he : (fun y : ℝ => (Polynomial.X ^ k : Polynomial ℝ).eval y) = fun y => y ^ k := by
    funext y
    simp
  rw [he, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    second_deriv_power, (hasDerivAt_pow k z).deriv, sigma_sq]
  obtain _ | _ | k := k
  · simp [leading]
  · simp [leading]
  · simp [leading, pow_add]
    ring

noncomputable def moment (X : Time → Ω → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ ω, X t.toNNReal ω ^ k ∂μ

theorem affine_moment_continuous (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X) (k : ℕ) :
    ContinuousOn (moment (μ := μ) X k) (Ici 0) := by
  have h := (affine_polynomial_moment_integral D c d x X hX (Polynomial.X ^ k)).1
  change ContinuousOn (fun t : ℝ => ∫ ω, X t.toNNReal ω ^ k ∂μ) (Ici 0)
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using h

/-- Exact triangular scalar moment integral equations for every polynomial degree. -/
theorem affine_moment_integral (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X)
    (k : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    moment (μ := μ) X k T = x ^ k + ∫ r in (0 : ℝ)..T,
      leading c k * moment (μ := μ) X k r + (d * (k : ℝ)) * moment (μ := μ) X (k - 1) r +
        ((k : ℝ) * ((k : ℝ) - 1)) * moment (μ := μ) X (k - 2) r := by
  have he := (affine_polynomial_moment_integral D c d x X hX (Polynomial.X ^ k)).2 T hT
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at he
  change (∫ ω, X T.toNNReal ω ^ k ∂μ) = _
  rw [he]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  change (∫ ω, (affinePolynomialGenerator c d (Polynomial.X ^ k)).eval (X r.toNNReal ω) ∂μ) = _
  rw [show (fun ω => (affinePolynomialGenerator c d (Polynomial.X ^ k)).eval (X r.toNNReal ω)) =
    (fun ω => leading c k * X r.toNNReal ω ^ k + (d * (k : ℝ)) * X r.toNNReal ω ^ (k - 1) +
      ((k : ℝ) * ((k : ℝ) - 1)) * X r.toNNReal ω ^ (k - 2)) from
    funext fun ω => affine_monomial_generator c d k (X r.toNNReal ω)]
  have h₀ := (affine_power_integrable D c d x X hX r.toNNReal k).const_mul (leading c k)
  have h₁ := (affine_power_integrable D c d x X hX r.toNNReal (k - 1)).const_mul (d * (k : ℝ))
  have h₂ := (affine_power_integrable D c d x X hX r.toNNReal (k - 2)).const_mul
    ((k : ℝ) * ((k : ℝ) - 1))
  change Integrable (fun ω => leading c k * X r.toNNReal ω ^ k) μ at h₀
  change Integrable (fun ω => (d * (k : ℝ)) * X r.toNNReal ω ^ (k - 1)) μ at h₁
  change Integrable (fun ω => ((k : ℝ) * ((k : ℝ) - 1)) * X r.toNNReal ω ^ (k - 2)) μ at h₂
  have h₀₁ := h₀.add h₁
  change Integrable (fun ω => leading c k * X r.toNNReal ω ^ k +
    (d * (k : ℝ)) * X r.toNNReal ω ^ (k - 1)) μ at h₀₁
  rw [integral_add h₀₁ h₂, integral_add h₀ h₁, integral_const_mul,
    integral_const_mul, integral_const_mul]
  rfl

/-- The finite triangular ODE holds with a right derivative at time zero. -/
theorem affine_moment_hasDerivWithinAt (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X)
    (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (moment (μ := μ) X k)
      (leading c k * moment (μ := μ) X k t + (d * (k : ℝ)) * moment (μ := μ) X (k - 1) t +
        ((k : ℝ) * ((k : ℝ) - 1)) * moment (μ := μ) X (k - 2) t) (Ici t) t := by
  let g := fun r => leading c k * moment (μ := μ) X k r +
    (d * (k : ℝ)) * moment (μ := μ) X (k - 1) r +
    ((k : ℝ) * ((k : ℝ) - 1)) * moment (μ := μ) X (k - 2) r
  have hc : ContinuousOn g (Ici 0) :=
    (((affine_moment_continuous D c d x X hX k).const_mul _).add
      ((affine_moment_continuous D c d x X hX (k - 1)).const_mul _)).add
      ((affine_moment_continuous D c d x X hX (k - 2)).const_mul _)
  have hi : IntervalIntegrable g volume 0 t :=
    (hc.mono (by simpa only [uIcc_of_le ht] using Icc_subset_Ici_self)).intervalIntegrable
  have hct := hc.mono (Ici_subset_Ici.mpr ht)
  have hco := hc.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))
  have hd : HasDerivWithinAt (fun u => x ^ k + ∫ s in (0 : ℝ)..u, g s) (g t) (Ici t) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right hi
    (hco.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t)
    ((hct t le_rfl).mono Ioi_subset_Ici_self)).const_add (x ^ k)
  exact hd.congr (fun u hu => affine_moment_integral D c d x X hX k u (ht.trans hu))
    (affine_moment_integral D c d x X hX k t ht)

/-- Truncated predecessors remain in the same finite degree range. -/
def predecessorIndex {N : ℕ} (j : Fin N) (k : ℕ) : Fin N :=
  ⟨j.val - k, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

/-- Ascending-monomial coefficient matrix of the scalar generator. -/
noncomputable def generatorMatrix (c d : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (if i = j then leading c j.val else 0) +
    (if i = predecessorIndex j 1 then d * (j.val : ℝ) else 0) +
    (if i = predecessorIndex j 2 then (j.val : ℝ) * ((j.val : ℝ) - 1) else 0)

theorem generatorMatrix_upperTriangular (c d : ℝ) (N : ℕ) :
    (generatorMatrix c d N).IsUpperTriangular := by
  intro i j hij
  have h₀ : i ≠ j := (ne_of_lt hij).symm
  have h₁ : i ≠ predecessorIndex j 1 := by
    intro he
    have hh := congrArg Fin.val he
    change i.val = j.val - 1 at hh
    have hji : j.val < i.val := hij
    omega
  have h₂ : i ≠ predecessorIndex j 2 := by
    intro he
    have hh := congrArg Fin.val he
    change i.val = j.val - 2 at hh
    have hji : j.val < i.val := hij
    omega
  simp only [generatorMatrix, h₀, h₁, h₂, ite_false, add_zero]

theorem generatorMatrix_diagonal (c d : ℝ) (N : ℕ) (j : Fin N) :
    generatorMatrix c d N j j = leading c j.val := by
  by_cases h0 : j.val = 0
  · simp [generatorMatrix, h0, leading]
  · have h₁ : j ≠ predecessorIndex j 1 := by
      intro he
      have hh := congrArg Fin.val he
      change j.val = j.val - 1 at hh
      omega
    have h₂ : j ≠ predecessorIndex j 2 := by
      intro he
      have hh := congrArg Fin.val he
      change j.val = j.val - 2 at hh
      omega
    simp [generatorMatrix, h₁, h₂]

theorem generatorMatrix_transpose_mulVec (c d : ℝ) (N : ℕ) (v : Fin N → ℝ) (j : Fin N) :
    ((generatorMatrix c d N).transpose.mulVec v) j =
      leading c j.val * v j + (d * (j.val : ℝ)) * v (predecessorIndex j 1) +
        ((j.val : ℝ) * ((j.val : ℝ) - 1)) * v (predecessorIndex j 2) := by
  classical
  simp [Matrix.mulVec, dotProduct, generatorMatrix, Matrix.transpose_apply,
    add_mul, Finset.sum_add_distrib, ite_mul]

noncomputable def momentVector (X : Time → Ω → ℝ) (N : ℕ) (t : ℝ) : Fin N → ℝ :=
  fun j => moment (μ := μ) X j.val t

/-- The actual finite moment vector satisfies the lower triangular matrix ODE;
the polynomial coefficient matrix is its upper triangular transpose. -/
theorem affine_momentVector_ode (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (momentVector (μ := μ) X N)
      ((generatorMatrix c d N).transpose.mulVec (momentVector (μ := μ) X N t)) (Ici t) t := by
  apply hasDerivWithinAt_pi.mpr
  intro j
  simpa only [generatorMatrix_transpose_mulVec, momentVector, predecessorIndex] using
    affine_moment_hasDerivWithinAt D c d x X hX j.val t ht

private theorem upperTriangular_mul_diagonal {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : Fin N) :
    (A * B) i i = A i i * B i i := by
  classical
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hj | hj
    · rw [hA hj, zero_mul]
    · rw [hB hj, mul_zero]
  · simp

private theorem upperTriangular_pow_diagonal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsUpperTriangular) (i : Fin N) (k : ℕ) : (A ^ k) i i = (A i i) ^ k := by
  induction k with
  | zero => simp
  | succ k hk =>
      rw [pow_succ, upperTriangular_mul_diagonal _ _ (hA.pow k) hA, hk, pow_succ]

open scoped Matrix.Norms.Operator in
theorem upperTriangular_exp_diagonal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsUpperTriangular) (i : Fin N) : (NormedSpace.exp A) i i = Real.exp (A i i) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  change (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • A ^ k) i i =
    ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (A i i) ^ k
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) A
  rw [Pi.tsum_apply hs, Pi.tsum_apply (Pi.summable.mp hs i)]
  simp only [Matrix.smul_apply, smul_eq_mul, upperTriangular_pow_diagonal A hA]

/-- The canonical triangular coefficient matrix, independent of the scalar start. -/
noncomputable def momentMatrix (c d : ℝ) (N : ℕ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  NormedSpace.exp (t • generatorMatrix c d N)

theorem momentMatrix_upperTriangular (c d : ℝ) (N : ℕ) (t : ℝ) :
    (momentMatrix c d N t).IsUpperTriangular := by
  have h : (t • generatorMatrix c d N).IsUpperTriangular := by
    intro i j hij
    simp only [Matrix.smul_apply, generatorMatrix_upperTriangular c d N hij, smul_zero]
  exact h.exp

theorem momentMatrix_diagonal (c d : ℝ) (N : ℕ) (t : ℝ) (j : Fin N) :
    momentMatrix c d N t j j = Real.exp (leading c j.val * t) := by
  have h : (t • generatorMatrix c d N).IsUpperTriangular := by
    intro i j hij
    simp only [Matrix.smul_apply, generatorMatrix_upperTriangular c d N hij, smul_zero]
  rw [momentMatrix, upperTriangular_exp_diagonal _ h,
    Matrix.smul_apply, smul_eq_mul, generatorMatrix_diagonal, mul_comm]

noncomputable def momentOperator (c d : ℝ) (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap (generatorMatrix c d N).transpose.mulVecLin

theorem momentOperator_apply (c d : ℝ) (N : ℕ) (v : Fin N → ℝ) :
    momentOperator c d N v = (generatorMatrix c d N).transpose.mulVec v := rfl

theorem affine_momentVector_initial (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X) (N : ℕ) :
    momentVector (μ := μ) X N 0 = fun j => x ^ j.val := by
  funext j
  unfold momentVector moment
  rw [Real.toNNReal_zero]
  change (∫ ω, X (0 : Time) ω ^ j.val ∂μ) = x ^ j.val
  calc
    _ = ∫ _ω : Ω, x ^ j.val ∂μ := integral_congr_ae (hX.initial.mono fun _ h => by rw [h])
    _ = _ := by simp

theorem affine_momentVector_eq_flow (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X) (N : ℕ) :
    EqOn (momentVector (μ := μ) X N)
      (linearExponentialFlow (momentOperator c d N) (fun j => x ^ j.val)) (Ici 0) := by
  apply linearExponentialFlow_unique_Ici
  · exact affine_momentVector_initial D c d x X hX N
  · exact continuousOn_pi.mpr fun j => affine_moment_continuous D c d x X hX j.val
  · intro t ht
    exact affine_momentVector_ode D c d x X hX N t ht

open scoped Matrix.Norms.Operator in
theorem matrixExponential_mulVec_deriv {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • A)).mulVec v)
      (A.mulVec ((NormedSpace.exp (t • A)).mulVec v)) t := by
  let L : Matrix (Fin N) (Fin N) ℝ →L[ℝ] (Fin N → ℝ) :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℝ ℝ).flip v)
  have h := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  simpa only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply,
    Matrix.mulVecBilin_apply, Function.comp_def, Matrix.mulVec_mulVec] using h

theorem linearExponentialFlow_matrix_mulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) (t : ℝ) :
    linearExponentialFlow (LinearMap.toContinuousLinearMap A.mulVecLin) v t =
      (NormedSpace.exp (t • A)).mulVec v := by
  have h : (fun t : ℝ => (NormedSpace.exp (t • A)).mulVec v) =
      linearExponentialFlow (LinearMap.toContinuousLinearMap A.mulVecLin) v :=
    linearExponentialFlow_unique _ v _ (by simp) (fun t => matrixExponential_mulVec_deriv A v t)
  exact (congrFun h t).symm

/-- Polynomial moments of the actual paths are given by the canonical upper
triangular matrix, with its explicit exponential diagonal. -/
theorem affine_moment_eq_matrix (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X)
    (N : ℕ) (t : Time) (j : Fin N) :
    (∫ ω, X t ω ^ j.val ∂μ) = ∑ k : Fin N, x ^ k.val * momentMatrix c d N (t : ℝ) k j := by
  have h := congrFun (affine_momentVector_eq_flow D c d x X hX N t.coe_nonneg) j
  rw [momentOperator, linearExponentialFlow_matrix_mulVec] at h
  have he : (t : ℝ) • (generatorMatrix c d N).transpose =
      ((t : ℝ) • generatorMatrix c d N).transpose := rfl
  rw [he, Matrix.exp_transpose] at h
  simpa only [momentVector, moment, Real.toNNReal_coe, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, momentMatrix, mul_comm] using h

end ScalarMoments
end HuaPickrell
