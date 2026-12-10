module

public import LaguerreEvolution.Internal.LaguerreTraceAlgebra
public import LaguerreEvolution.Internal.JacobiWeightedTraceAlgebra
import Mathlib.Tactic

/-! Positive pair trace and absolute-drift control on the unbounded ordered orthant.
The reused trace weights are the dimension-only numbers i+1. No cube cap is used. -/
@[expose] public section
open Set
open scoped BigOperators
namespace LaguerreGeneral.Internal

noncomputable def laguerrePositivePairRatio (u v : ℝ) : ℝ := (u+v)/|u-v|
noncomputable def laguerrePairTrace (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i<j), laguerrePositivePairRatio (x i) (x j)
noncomputable def laguerreWeightedPairTrace (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i<j),
    (jacobiTraceWeight j-jacobiTraceWeight i)*laguerrePositivePairRatio (x i) (x j)
noncomputable def laguerreTraceRegular (n : ℕ) (d : ℝ) : ℝ :=
  (∑ i : Fin n, jacobiTraceWeight i*(d/2)) +
    ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, jacobiTraceWeight i

lemma laguerrePositivePairRatio_symm (u v : ℝ) :
    laguerrePositivePairRatio u v=laguerrePositivePairRatio v u := by
  simp only [laguerrePositivePairRatio,abs_sub_comm u v,add_comm]
lemma laguerrePositivePairRatio_nonneg (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    0≤laguerrePositivePairRatio u v := div_nonneg (add_nonneg hu hv) (abs_nonneg _)
lemma laguerrePositivePairRatio_of_lt (u v : ℝ) (h : u<v) :
    laguerrePositivePairRatio u v=(u+v)/(v-u) := by
  rw [laguerrePositivePairRatio,abs_of_neg (sub_neg.mpr h),neg_sub]
lemma laguerre_interaction_decomposition (u v : ℝ) (hne : u≠v) :
    2*u/(u-v)=(u+v)/(u-v)+1 := by
  field_simp [sub_ne_zero.mpr hne]
  ring
lemma laguerre_interaction_abs_le (u v : ℝ) (hne : u≠v) (hu : 0≤u) (hv : 0≤v) :
    |2*u/(u-v)|≤laguerrePositivePairRatio u v+1 := by
  rw [laguerre_interaction_decomposition u v hne]
  calc
    _≤|(u+v)/(u-v)|+|1| := abs_add_le _ _
    _=_ := by rw [abs_div,abs_of_nonneg (add_nonneg hu hv),abs_one]; rfl
lemma laguerre_weighted_interaction_pair (u v wi wj : ℝ) (huv : u<v) :
    wi*(2*u/(u-v))+wj*(2*v/(v-u))=
      (wi+wj)+(wj-wi)*laguerrePositivePairRatio u v := by
  rw [laguerrePositivePairRatio_of_lt u v huv]
  field_simp [sub_ne_zero.mpr huv.ne,sub_ne_zero.mpr huv.ne.symm]
  ring
lemma laguerre_weighted_interaction_sum (n : ℕ) (x : Fin n → ℝ) (hx : StrictMono x) :
    (∑ i,∑ j ∈ Finset.univ.erase i,jacobiTraceWeight i*(2*x i/(x i-x j)))=
      (∑ i : Fin n,∑ _j ∈ Finset.univ.erase i,jacobiTraceWeight i)+laguerreWeightedPairTrace n x := by
  unfold laguerreWeightedPairTrace
  rw [sum_erase_eq_sum_lt_pair_generic,sum_erase_eq_sum_lt_pair_generic,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact laguerre_weighted_interaction_pair _ _ _ _ (hx (Finset.mem_filter.mp hj).2)
lemma laguerreItoDrift_weighted_sum (n : ℕ) (d θ : ℝ) (x : Fin n → ℝ) (hx : StrictMono x) :
    (∑ i,jacobiTraceWeight i*laguerreItoDrift n d θ x i)=
      2*θ*(laguerreTraceRegular n d+laguerreWeightedPairTrace n x) := by
  have hid (i : Fin n) : jacobiTraceWeight i*laguerreItoDrift n d θ x i=
      2*θ*(jacobiTraceWeight i*(d/2)+∑ j ∈ Finset.univ.erase i,
        jacobiTraceWeight i*(2*x i/(x i-x j))) := by
    unfold laguerreItoDrift
    rw [←Finset.mul_sum]
    ring
  simp_rw [hid]
  rw [←Finset.mul_sum,Finset.sum_add_distrib,laguerre_weighted_interaction_sum n x hx]
  unfold laguerreTraceRegular
  ring
lemma laguerreTraceRegular_nonneg (n : ℕ) (d : ℝ) (hd : 0≤d) :
    0≤laguerreTraceRegular n d := by
  unfold laguerreTraceRegular
  apply add_nonneg
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (jacobiTraceWeight_nonneg i) (by positivity)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => jacobiTraceWeight_nonneg i
lemma laguerrePairTrace_le_weighted (n : ℕ) (x : Fin n → ℝ) (hx : ∀i,0≤x i) :
    laguerrePairTrace n x≤laguerreWeightedPairTrace n x := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j hj
  exact le_mul_of_one_le_left (laguerrePositivePairRatio_nonneg _ _ (hx i) (hx j))
    (jacobiTraceWeight_sub_ge_one i j (Finset.mem_filter.mp hj).2)
lemma laguerre_pair_ratio_double_sum (n : ℕ) (x : Fin n → ℝ) :
    (∑ i,∑ j ∈ Finset.univ.erase i,laguerrePositivePairRatio (x i) (x j))=2*laguerrePairTrace n x := by
  rw [sum_erase_eq_sum_lt_pair_generic]
  unfold laguerrePairTrace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [laguerrePositivePairRatio_symm (x j) (x i)]
  ring
lemma laguerreItoDrift_abs_le_pair_row (n : ℕ) (d θ : ℝ) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hn : ∀i,0≤x i) (i : Fin n) :
    |laguerreItoDrift n d θ x i|≤2*|θ| *(|d/2| +
      ∑j ∈ Finset.univ.erase i,(laguerrePositivePairRatio (x i) (x j)+1)) := by
  have hs : |∑j ∈ Finset.univ.erase i,2*x i/(x i-x j)|≤
      ∑j ∈ Finset.univ.erase i,(laguerrePositivePairRatio (x i) (x j)+1) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
      laguerre_interaction_abs_le _ _ (hx.ne (Finset.mem_erase.mp hj).1.symm) (hn i) (hn j))
  rw [laguerreItoDrift,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl hs)) (by positivity)
lemma laguerreItoDrift_sum_abs_le_pair_trace (n : ℕ) (d θ : ℝ) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hn : ∀i,0≤x i) :
    (∑i,|laguerreItoDrift n d θ x i|)≤2*|θ| *((n:ℝ)*|d/2| +2*laguerrePairTrace n x+(n:ℝ)^2) := by
  calc
    _≤∑i,2*|θ| *(|d/2| +∑j ∈ Finset.univ.erase i,(laguerrePositivePairRatio (x i) (x j)+1)) :=
      Finset.sum_le_sum fun i _ => laguerreItoDrift_abs_le_pair_row n d θ x hx hn i
    _=2*|θ| *((n:ℝ)*|d/2| +2*laguerrePairTrace n x+
        ∑i:Fin n,∑_j ∈ Finset.univ.erase i,(1:ℝ)) := by
      simp only [←Finset.mul_sum,Finset.sum_add_distrib,laguerre_pair_ratio_double_sum,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _≤_ := by
      have hc : (∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, (1 : ℝ)) ≤ (n : ℝ)^2 := by
        calc
          _ ≤ ∑ _i : Fin n, (n : ℝ) := Finset.sum_le_sum fun i _ => jacobi_erase_sum_one_le n i
          _ = _ := by simp; ring
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) (by positivity)
lemma laguerre_positive_pair_trace_le_source_trace (n : ℕ) (d θ : ℝ)
    (hd : 0≤d) (hθ : 0≤θ) (x : Fin n → ℝ) (hx : StrictMono x) (hn : ∀i,0≤x i) :
    2*θ*laguerrePairTrace n x≤∑i,jacobiTraceWeight i*laguerreItoDrift n d θ x i := by
  rw [laguerreItoDrift_weighted_sum n d θ x hx]
  exact mul_le_mul_of_nonneg_left ((laguerrePairTrace_le_weighted n x hn).trans
    (le_add_of_nonneg_left (laguerreTraceRegular_nonneg n d hd))) (by positivity)
lemma laguerreItoDrift_sum_abs_le_weighted_trace (n : ℕ) (d θ : ℝ)
    (hd : 0≤d) (hθ : 0≤θ) (x : Fin n → ℝ) (hx : StrictMono x) (hn : ∀i,0≤x i) :
    (∑i,|laguerreItoDrift n d θ x i|)≤
      2*(∑i,jacobiTraceWeight i*laguerreItoDrift n d θ x i)+2*θ*((n:ℝ)*|d/2| +(n:ℝ)^2) := by
  have hp := laguerre_positive_pair_trace_le_source_trace n d θ hd hθ x hx hn
  have ha := laguerreItoDrift_sum_abs_le_pair_trace n d θ x hx.injective hn
  rw [abs_of_nonneg hθ] at ha
  nlinarith

end LaguerreGeneral.Internal
