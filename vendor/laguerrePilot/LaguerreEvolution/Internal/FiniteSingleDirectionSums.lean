module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Actual finite-coordinate direction and squared-direction double-sum
identities for arbitrary real matrices, including zero-dimensional index types. -/

public section

open scoped BigOperators

namespace LaguerreGeneral.Internal

lemma finite_single_direction_double_sum (n : ℕ) (A : Fin n → Fin n → ℝ) (k : Fin n) :
    (∑ i,∑ j,A i j*((Pi.single k (1 : ℝ) : Fin n → ℝ) i-(Pi.single k (1 : ℝ) : Fin n → ℝ) j))=
      (∑ j,A k j)-(∑ i,A i k) := by
  let v : Fin n → ℝ := Pi.single k 1
  have heval (g : Fin n → ℝ) : (∑ i,g i*v i)=g k := by
    calc
      _ = ∑ i,v i*g i := Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = _ := by simpa only [v,smul_eq_mul,one_mul] using Fintype.sum_single_smul g (1 : ℝ) k
  have hr : (∑ i,∑ j,A i j*v i)=∑ j,A k j := by
    simpa only [Finset.sum_mul] using heval (fun i => ∑ j,A i j)
  have hc : (∑ i,∑ j,A i j*v j)=∑ i,A i k := Finset.sum_congr rfl fun i _ => heval (A i)
  change (∑ i,∑ j,A i j*(v i-v j))=_
  simp only [mul_sub,Finset.sum_sub_distrib,hr,hc]
lemma finite_single_squared_direction_double_sum (n : ℕ) (A : Fin n → Fin n → ℝ) (k : Fin n) :
    (∑ i,∑ j,A i j*((Pi.single k (1 : ℝ) : Fin n → ℝ) i-(Pi.single k (1 : ℝ) : Fin n → ℝ) j)^2)=
      (∑ j,A k j)+(∑ i,A i k)-2*A k k := by
  let v : Fin n → ℝ := Pi.single k 1
  have heval (g : Fin n → ℝ) : (∑ i,g i*v i)=g k := by
    calc
      _ = ∑ i,v i*g i := Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = _ := by simpa only [v,smul_eq_mul,one_mul] using Fintype.sum_single_smul g (1 : ℝ) k
  have hvsq (i : Fin n) : v i^2=v i := by
    by_cases hi : i=k
    · subst i; simp only [v,Pi.single_eq_same,one_pow]
    · simp only [v,Pi.single_eq_of_ne hi,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hr : (∑ i,∑ j,A i j*v i^2)=∑ j,A k j := by
    simpa only [hvsq,Finset.sum_mul] using heval (fun i => ∑ j,A i j)
  have hc : (∑ i,∑ j,A i j*v j^2)=∑ i,A i k := by
    simpa only [hvsq] using (Finset.sum_congr rfl fun i _ => heval (A i))
  have hx : (∑ i,∑ j,A i j*v i*v j)=A k k := by
    calc
      _ = ∑ i,A i k*v i := Finset.sum_congr rfl fun i _ => heval (fun j => A i j*v i)
      _ = _ := heval (fun i => A i k)
  change (∑ i,∑ j,A i j*(v i-v j)^2)=_
  calc
    _ = ∑ i,∑ j,(A i j*v i^2+A i j*v j^2-2*(A i j*v i*v j)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro j _hj
      ring
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hr,hc,hx]

end LaguerreGeneral.Internal
