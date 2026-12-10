module

public import InverseWishart.LaguerreMoments
public import InverseWishart.ProjectionMarginal
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Algebra.Polynomial

/-! The ordinary Laguerre kernel in Section 4 is a finite orthogonal projection. -/

@[expose] public section

open scoped BigOperators Classical
open MeasureTheory

namespace InverseWishart

open Draft

theorem laguerreWeight_pos (ν : ℝ) (x : Positive) : 0 < laguerreWeight ν x.val :=
  mul_pos (Real.rpow_pos_of_pos x.property _) (Real.exp_pos _)

theorem laguerreNormSq_pos {ν : ℝ} (hν : -1 < ν) (n : ℕ) : 0 < laguerreNormSq ν n :=
  mul_pos (by exact_mod_cast Nat.factorial_pos n)
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))

noncomputable def laguerreWavefunction (ν : ℝ) (n : ℕ) (x : Positive) : ℝ :=
  (Real.sqrt (laguerreWeight ν x.val) * monicLaguerre ν n x.val) /
    Real.sqrt (laguerreNormSq ν n)

theorem continuous_laguerreWavefunction (ν : ℝ) (hν : -1 < ν) (n : ℕ) :
    Continuous (laguerreWavefunction ν n) := by
  have hp : Continuous (fun x : Positive => monicLaguerre ν n x.val) := by
    simp_rw [← eval_monicLaguerrePolynomial ν hν n]
    exact (monicLaguerrePolynomial ν n).continuous.comp continuous_subtype_val
  have hw : Continuous (fun x : Positive => laguerreWeight ν x.val) := by
    change Continuous (fun x : Positive => x.val ^ ν * Real.exp (-x.val))
    exact (continuous_subtype_val.rpow_const fun x =>
      Or.inl x.property.ne').mul (Real.continuous_exp.comp continuous_subtype_val.neg)
  exact (hw.sqrt.mul hp).div_const _

theorem laguerreWavefunction_orthonormal (ν : ℝ) (hν : -1 < ν) (i j : ℕ) :
    Integrable (fun x : Positive => laguerreWavefunction ν i x * laguerreWavefunction ν j x)
      positiveLebesgue ∧
    (∫ x : Positive, laguerreWavefunction ν i x * laguerreWavefunction ν j x ∂positiveLebesgue) =
      if i = j then 1 else 0 := by
  have he (x : Positive) : laguerreWavefunction ν i x * laguerreWavefunction ν j x =
      (monicLaguerre ν i x.val * monicLaguerre ν j x.val * laguerreWeight ν x.val) /
        (Real.sqrt (laguerreNormSq ν i) * Real.sqrt (laguerreNormSq ν j)) := by
    rw [laguerreWavefunction, laguerreWavefunction, div_mul_div_comm]
    congr 1
    rw [show ∀ a b c : ℝ, (a * b) * (a * c) = b * c * (a * a) from fun _ _ _ => by ring,
      Real.mul_self_sqrt (laguerreWeight_pos ν x).le]
  obtain ⟨hI, hE⟩ := laguerreOrthogonality ν hν i j
  simp only [he]
  refine ⟨hI.div_const _, ?_⟩
  rw [integral_div, hE]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl, Real.mul_self_sqrt (laguerreNormSq_pos hν i).le,
      div_self (laguerreNormSq_pos hν i).ne']
  · simp [h]

theorem laguerreKernel_eq_projection (ν : ℝ) (hν : -1 < ν) (N : ℕ) (x y : Positive) :
    laguerreKernel ν N x y = ∑ i : Fin N, laguerreWavefunction ν i x * laguerreWavefunction ν i y := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => laguerreWavefunction ν i x * laguerreWavefunction ν i y),
    laguerreKernel, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.sqrt_mul (laguerreWeight_pos ν x).le, laguerreWavefunction, laguerreWavefunction,
    div_mul_div_comm, Real.mul_self_sqrt (laguerreNormSq_pos hν i).le]
  ring

theorem laguerreKernel_integral_diagonal (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    Integrable (fun z => laguerreKernel ν N z z) positiveLebesgue ∧
    (∫ z, laguerreKernel ν N z z ∂positiveLebesgue) = (N : ℝ) := by
  simp only [laguerreKernel_eq_projection ν hν]
  have h (i : Fin N) := laguerreWavefunction_orthonormal ν hν i i
  constructor
  · exact integrable_finsetSum _ fun i _ => (h i).1
  · rw [integral_finsetSum _ fun i _ => (h i).1]
    simp [fun i : Fin N => (h i).2]

theorem laguerreKernel_integral_pair (ν : ℝ) (hν : -1 < ν) (N : ℕ) (a b : Positive) :
    Integrable (fun z => laguerreKernel ν N a z * laguerreKernel ν N z b) positiveLebesgue ∧
    (∫ z, laguerreKernel ν N a z * laguerreKernel ν N z b ∂positiveLebesgue) =
      laguerreKernel ν N a b := by
  let ψ := fun (i : Fin N) => laguerreWavefunction ν i
  have he (z : Positive) : laguerreKernel ν N a z * laguerreKernel ν N z b =
      ∑ i : Fin N, ∑ j : Fin N, (ψ i a * ψ j b) * (ψ i z * ψ j z) := by
    rw [laguerreKernel_eq_projection ν hν, laguerreKernel_eq_projection ν hν, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [ψ]
    ring
  have h (i j : Fin N) := laguerreWavefunction_orthonormal ν hν i j
  have hI (i j : Fin N) :
      Integrable (fun z => (ψ i a * ψ j b) * (ψ i z * ψ j z)) positiveLebesgue :=
    (h i j).1.const_mul _
  simp only [he]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  simp_rw [integral_finsetSum _ (fun j _ => hI _ j), integral_const_mul]
  rw [laguerreKernel_eq_projection ν hν]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [(h i i).2, ite_eq_left rfl, mul_one]
  · intro j _ hji
    rw [(h i j).2, ite_eq_right (fun e => hji (Fin.ext e).symm), mul_zero]
  · simp

/-- The Laguerre projection removes one particle with factor (N-n). -/
theorem laguerreKernel_integral_cons (ν : ℝ) (hν : -1 < ν) (N : ℕ)
    {n : ℕ} (x : Fin n → Positive) :
    Integrable (fun z => kernelDet (laguerreKernel ν N) (Fin.cons z x)) positiveLebesgue ∧
    (∫ z, kernelDet (laguerreKernel ν N) (Fin.cons z x) ∂positiveLebesgue) =
      ((N : ℝ) - n) * kernelDet (laguerreKernel ν N) x :=
  kernelDet_integral_cons _ _ (laguerreKernel_integral_diagonal ν hν N)
    (laguerreKernel_integral_pair ν hν N) x

end InverseWishart
