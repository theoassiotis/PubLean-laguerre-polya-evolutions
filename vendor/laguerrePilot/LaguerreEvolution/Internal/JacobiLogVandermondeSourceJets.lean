module

public import LaguerreEvolution.Internal.JacobiLogVandermondeDifferentials
public import LaguerreEvolution.Internal.FiniteSingleDirectionSums
import Mathlib.Tactic

/-! Actual source reciprocal-gap first and diagonal-second jets of the literal
smooth Vandermonde test at separated states, without order/cube hypotheses. -/

public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobiSmoothLogVandermonde_source_jets (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (hgap : ∀ i j,i ≠ j → δ ≤ |z i-z j|) :
    ∀ k,vectorPartial (jacobiSmoothLogVandermonde n δ) k z=(∑ j ∈ Finset.univ.erase k,1/(z k-z j)) ∧
      vectorSecondPartial (jacobiSmoothLogVandermonde n δ) k k z= -(∑ j ∈ Finset.univ.erase k,1/(z k-z j)^2) := by
  have hs (i j : Fin n) (hij : i ≠ j) : deriv (jacobiSmoothLogGap δ) (z i-z j)=1/(z i-z j) ∧
      iteratedDeriv 2 (jacobiSmoothLogGap δ) (z i-z j)= -(1/(z i-z j)^2) :=
    (jacobiSmoothLogGap_log_jets δ hδ (z i-z j) (hgap i j hij)).2
  intro k
  have herase : (∑ j ∈ Finset.univ.erase k,(1 : ℝ)/(z k-z j))=∑ j,(1 : ℝ)/(z k-z j) :=
    Finset.sum_erase _ (a:=k) (f:=fun j => (1 : ℝ)/(z k-z j)) (by simp)
  have herase2 : (∑ j ∈ Finset.univ.erase k,(1 : ℝ)/(z k-z j)^2)=∑ j,(1 : ℝ)/(z k-z j)^2 :=
    Finset.sum_erase _ (a:=k) (f:=fun j => (1 : ℝ)/(z k-z j)^2) (by simp)
  constructor
  · let A := fun i j : Fin n => (1 : ℝ)/(z i-z j)
    have hrepl : (∑ i,∑ j ∈ Finset.univ.erase i,deriv (jacobiSmoothLogGap δ) (z i-z j)*
        ((Pi.single k (1 : ℝ) : Fin n → ℝ) i-(Pi.single k (1 : ℝ) : Fin n → ℝ) j))=
        ∑ i,∑ j,A i j*((Pi.single k (1 : ℝ) : Fin n → ℝ) i-(Pi.single k (1 : ℝ) : Fin n → ℝ) j) := by
      apply Finset.sum_congr rfl
      intro i _hi
      calc
        _ = ∑ j ∈ Finset.univ.erase i,A i j*((Pi.single k (1 : ℝ) : Fin n → ℝ) i-
            (Pi.single k (1 : ℝ) : Fin n → ℝ) j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [(hs i j (Finset.mem_erase.mp hj).1.symm).1]
        _ = _ := Finset.sum_erase _ (a:=i)
          (f:=fun j => A i j*((Pi.single k (1 : ℝ) : Fin n → ℝ) i-
            (Pi.single k (1 : ℝ) : Fin n → ℝ) j)) (by simp)
    have hc : (∑ i,A i k)= -(∑ j,A k j) := by
      calc
        _ = ∑ i,-A k i := by
          apply Finset.sum_congr rfl
          intro i _hi
          dsimp only [A]
          rw [show z i-z k= -(z k-z i) by ring,div_neg]
        _ = _ := Finset.sum_neg_distrib (fun i => A k i)
    rw [jacobiSmoothLogVandermonde_vectorPartial_formula n δ hδ z k,hrepl,
      finite_single_direction_double_sum,hc,herase]
    dsimp only [A]
    ring
  · let A := fun i j : Fin n => -((1 : ℝ)/(z i-z j)^2)
    have hrepl : (∑ i,∑ j ∈ Finset.univ.erase i,iteratedDeriv 2 (jacobiSmoothLogGap δ) (z i-z j)*
        ((Pi.single k (1 : ℝ) : Fin n → ℝ) i-(Pi.single k (1 : ℝ) : Fin n → ℝ) j)^2)=
        ∑ i,∑ j,A i j*((Pi.single k (1 : ℝ) : Fin n → ℝ) i-(Pi.single k (1 : ℝ) : Fin n → ℝ) j)^2 := by
      apply Finset.sum_congr rfl
      intro i _hi
      calc
        _ = ∑ j ∈ Finset.univ.erase i,A i j*((Pi.single k (1 : ℝ) : Fin n → ℝ) i-
            (Pi.single k (1 : ℝ) : Fin n → ℝ) j)^2 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [(hs i j (Finset.mem_erase.mp hj).1.symm).2]
        _ = _ := Finset.sum_erase _ (a:=i)
          (f:=fun j => A i j*((Pi.single k (1 : ℝ) : Fin n → ℝ) i-
            (Pi.single k (1 : ℝ) : Fin n → ℝ) j)^2) (by simp)
    have hc : (∑ i,A i k)=∑ j,A k j := Finset.sum_congr rfl fun i _ => by
      dsimp only [A]
      rw [show (z i-z k)^2=(z k-z i)^2 by ring]
    have hd : A k k=0 := by dsimp only [A]; simp
    rw [jacobiSmoothLogVandermonde_vectorSecondPartial_diag_formula n δ hδ z k,hrepl,
      finite_single_squared_direction_double_sum,hc,hd]
    calc
      _ = ∑ j,A k j := by ring
      _ = -(∑ j,(1 : ℝ)/(z k-z j)^2) := by dsimp only [A]; rw [Finset.sum_neg_distrib]
      _ = _ := congrArg Neg.neg herase2.symm

end LaguerreGeneral.Internal
