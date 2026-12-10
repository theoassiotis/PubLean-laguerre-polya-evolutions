module

public import LaguerreEvolution.Internal.LaguerreTraceAlgebra
public import LaguerreEvolution.Internal.JacobiEndpointClusterBounds
import Mathlib.Tactic

/-! Literal Laguerre drift and variance of a first cluster at the zero endpoint.
Internal singular interactions are cancelled before extending external gaps. -/

@[expose] public section
open Set
open scoped BigOperators
namespace LaguerreGeneral.Internal

noncomputable def laguerreFirstClusterSum (r k : ℕ) (x : Fin (r+k) → ℝ) : ℝ :=
  ∑ i : Fin r, x (Fin.castAdd k i)

noncomputable def laguerreFirstClusterExtendedDrift (r k : ℕ) (d θ η : ℝ)
    (x : Fin (r+k) → ℝ) : ℝ :=
  laguerreTraceDimension r d θ + 4 * θ * ∑ i : Fin r, ∑ j : Fin k,
    x (Fin.castAdd k i) *
      jacobiGapRegularization (η/2) (x (Fin.castAdd k i)-x (Fin.natAdd r j))

lemma laguerreFirstClusterSum_continuous (r k : ℕ) :
    Continuous (laguerreFirstClusterSum r k) := by
  unfold laguerreFirstClusterSum
  fun_prop

lemma laguerreFirstClusterSum_nonneg (r k : ℕ) (x : Fin (r+k) → ℝ)
    (hxn : ∀ i, 0 ≤ x i) : 0 ≤ laguerreFirstClusterSum r k x :=
  Finset.sum_nonneg fun _ _ => hxn _

lemma laguerre_first_cluster_coordinate_le_sum (r k : ℕ) (x : Fin (r+k) → ℝ)
    (hxn : ∀ i, 0 ≤ x i) (i : Fin r) :
    x (Fin.castAdd k i) ≤ laguerreFirstClusterSum r k x :=
  Finset.single_le_sum (f := fun j : Fin r => x (Fin.castAdd k j))
    (fun _ _ => hxn _) (Finset.mem_univ i)

lemma laguerreItoDrift_first_cluster_row (r k : ℕ) (d θ : ℝ)
    (x : Fin (r+k) → ℝ) (i : Fin r) :
    laguerreItoDrift (r+k) d θ x (Fin.castAdd k i) =
      laguerreItoDrift r d θ (fun j => x (Fin.castAdd k j)) i +
        4 * θ * ∑ j : Fin k, x (Fin.castAdd k i) /
          (x (Fin.castAdd k i)-x (Fin.natAdd r j)) := by
  have hbig : (∑ j ∈ Finset.univ.erase (Fin.castAdd k i),
      2*x (Fin.castAdd k i)/(x (Fin.castAdd k i)-x j)) =
      ∑ j : Fin (r+k), 2*x (Fin.castAdd k i)/(x (Fin.castAdd k i)-x j) :=
    Finset.sum_erase Finset.univ (by simp)
  have hsmall : (∑ j ∈ Finset.univ.erase i,
      2*x (Fin.castAdd k i)/(x (Fin.castAdd k i)-x (Fin.castAdd k j))) =
      ∑ j : Fin r, 2*x (Fin.castAdd k i)/(x (Fin.castAdd k i)-x (Fin.castAdd k j)) :=
    Finset.sum_erase Finset.univ (by simp)
  unfold laguerreItoDrift
  rw [hbig,hsmall,Fin.sum_univ_add]
  simp_rw [mul_div_assoc,← Finset.mul_sum]
  ring

lemma laguerreItoDrift_first_cluster_sum (r k : ℕ) (d θ : ℝ)
    (x : Fin (r+k) → ℝ) (hx : Function.Injective x) :
    (∑ i : Fin r, laguerreItoDrift (r+k) d θ x (Fin.castAdd k i)) =
      laguerreTraceDimension r d θ + 4 * θ * ∑ i : Fin r, ∑ j : Fin k,
        x (Fin.castAdd k i)/(x (Fin.castAdd k i)-x (Fin.natAdd r j)) := by
  simp_rw [laguerreItoDrift_first_cluster_row]
  have hxr : Function.Injective (fun j : Fin r => x (Fin.castAdd k j)) := by
    intro i j hij
    exact Fin.castAdd_injective r k (hx hij)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,laguerreItoDrift_sum r d θ _ hxr]

lemma laguerre_cluster_inward_constant_pos (r : ℕ) (hr : 2 ≤ r) (d θ : ℝ)
    (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) : 0 < laguerreTraceDimension r d θ := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hθp : 0 < θ := by linarith
  have hrp : (0 : ℝ) < r := by linarith
  have hdp : 0 < d+2*((r : ℝ)-1) := by linarith
  unfold laguerreTraceDimension
  positivity

lemma laguerre_cluster_external_interaction_bound (u v η : ℝ)
    (hu : 0 ≤ u) (hv : η ≤ v) (hη : 0 < η) (huη : u ≤ η/2) :
    -(2/η)*u ≤ u/(u-v) ∧ u/(u-v) ≤ 0 := by
  have hgap : 0 < v-u := by linarith
  have hden : η/2 ≤ v-u := by linarith
  have hr : u/(v-u) ≤ (2/η)*u := by
    apply (div_le_iff₀ hgap).2
    have hh := mul_le_mul_of_nonneg_left hden
      (mul_nonneg (show 0 ≤ 2/η by positivity) hu)
    have hid : (2/η)*u*(η/2)=u := by field_simp
    rwa [hid] at hh
  have hid : u/(u-v)= -(u/(v-u)) := by rw [← neg_sub v u,div_neg]
  rw [hid]
  exact ⟨by linarith only [hr],neg_nonpos.mpr (div_nonneg hu hgap.le)⟩

lemma laguerreFirstClusterExtendedDrift_continuous (r k : ℕ) (d θ η : ℝ)
    (hη : 0 < η) : Continuous (laguerreFirstClusterExtendedDrift r k d θ η) := by
  have hg := jacobiGapRegularization_continuous (η/2) (by positivity)
  unfold laguerreFirstClusterExtendedDrift
  apply continuous_const.add
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (continuous_apply _).mul (hg.comp ((continuous_apply _).sub (continuous_apply _)))

lemma laguerre_first_cluster_external_gap (r k : ℕ) (η : ℝ)
    (x : Fin (r+k) → ℝ) (hxn : ∀ i, 0 ≤ x i)
    (hS : laguerreFirstClusterSum r k x ≤ η/2)
    (hext : ∀ j : Fin k, η ≤ x (Fin.natAdd r j)) (i : Fin r) (j : Fin k) :
    η/2 ≤ |x (Fin.castAdd k i)-x (Fin.natAdd r j)| := by
  have hi := (laguerre_first_cluster_coordinate_le_sum r k x hxn i).trans hS
  have hj := hext j
  exact (by linarith : η/2 ≤ -(x (Fin.castAdd k i)-x (Fin.natAdd r j))).trans
    (neg_le_abs _)

lemma laguerreFirstClusterExtendedDrift_eq_rational_external (r k : ℕ) (d θ η : ℝ)
    (hη : 0 < η) (x : Fin (r+k) → ℝ) (hxn : ∀ i, 0 ≤ x i)
    (hS : laguerreFirstClusterSum r k x ≤ η/2)
    (hext : ∀ j : Fin k, η ≤ x (Fin.natAdd r j)) :
    laguerreFirstClusterExtendedDrift r k d θ η x =
      laguerreTraceDimension r d θ + 4*θ*∑ i : Fin r, ∑ j : Fin k,
        x (Fin.castAdd k i)/(x (Fin.castAdd k i)-x (Fin.natAdd r j)) := by
  unfold laguerreFirstClusterExtendedDrift
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [jacobiGapRegularization_eq_reciprocal (η/2) (by positivity) _
    (laguerre_first_cluster_external_gap r k η x hxn hS hext i j)]
  ring

lemma laguerreFirstClusterExtendedDrift_eq_source (r k : ℕ) (d θ η : ℝ)
    (hη : 0 < η) (x : Fin (r+k) → ℝ) (hx : Function.Injective x)
    (hxn : ∀ i, 0 ≤ x i) (hS : laguerreFirstClusterSum r k x ≤ η/2)
    (hext : ∀ j : Fin k, η ≤ x (Fin.natAdd r j)) :
    laguerreFirstClusterExtendedDrift r k d θ η x =
      ∑ i : Fin r, laguerreItoDrift (r+k) d θ x (Fin.castAdd k i) := by
  rw [laguerreFirstClusterExtendedDrift_eq_rational_external r k d θ η hη x hxn hS hext,
    laguerreItoDrift_first_cluster_sum r k d θ x hx]

lemma laguerre_first_cluster_external_sum_bounds (r k : ℕ) (η : ℝ) (hη : 0 < η)
    (x : Fin (r+k) → ℝ) (hxn : ∀ i, 0 ≤ x i)
    (hS : laguerreFirstClusterSum r k x ≤ η/2)
    (hext : ∀ j : Fin k, η ≤ x (Fin.natAdd r j)) :
    -(2*(k : ℝ)/η)*laguerreFirstClusterSum r k x ≤
      (∑ i : Fin r, ∑ j : Fin k,
        x (Fin.castAdd k i)/(x (Fin.castAdd k i)-x (Fin.natAdd r j))) ∧
    (∑ i : Fin r, ∑ j : Fin k,
      x (Fin.castAdd k i)/(x (Fin.castAdd k i)-x (Fin.natAdd r j))) ≤ 0 := by
  have hh (i : Fin r) (j : Fin k) := laguerre_cluster_external_interaction_bound
    (x (Fin.castAdd k i)) (x (Fin.natAdd r j)) η (hxn _) (hext j) hη
    ((laguerre_first_cluster_coordinate_le_sum r k x hxn i).trans hS)
  constructor
  · calc
      _ = ∑ i : Fin r, ∑ _j : Fin k, -(2/η)*x (Fin.castAdd k i) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          laguerreFirstClusterSum,← Finset.mul_sum]
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hh i j).1
  · exact Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => (hh i j).2

lemma laguerreFirstClusterExtendedDrift_inward_bound (r k : ℕ) (d θ η : ℝ)
    (hθ : 0 ≤ θ) (hη : 0 < η) (x : Fin (r+k) → ℝ) (hxn : ∀ i, 0 ≤ x i)
    (hS : laguerreFirstClusterSum r k x ≤ η/2)
    (hext : ∀ j : Fin k, η ≤ x (Fin.natAdd r j)) :
    laguerreTraceDimension r d θ - (8*θ*k/η)*laguerreFirstClusterSum r k x ≤
      laguerreFirstClusterExtendedDrift r k d θ η x := by
  rw [laguerreFirstClusterExtendedDrift_eq_rational_external r k d θ η hη x hxn hS hext]
  have he := mul_le_mul_of_nonneg_left
    (laguerre_first_cluster_external_sum_bounds r k η hη x hxn hS hext).1
    (show 0 ≤ 4*θ by positivity)
  calc
    _ = laguerreTraceDimension r d θ +
      4*θ*(-(2*(k : ℝ)/η)*laguerreFirstClusterSum r k x) := by ring
    _ ≤ _ := by linarith only [he]

lemma laguerre_first_cluster_source_inward_bound (r k : ℕ) (d θ η : ℝ)
    (hθ : 0 ≤ θ) (hη : 0 < η) (x : Fin (r+k) → ℝ) (hx : Function.Injective x)
    (hxn : ∀ i, 0 ≤ x i) (hS : laguerreFirstClusterSum r k x ≤ η/2)
    (hext : ∀ j : Fin k, η ≤ x (Fin.natAdd r j)) :
    laguerreTraceDimension r d θ - (8*θ*k/η)*laguerreFirstClusterSum r k x ≤
      ∑ i : Fin r, laguerreItoDrift (r+k) d θ x (Fin.castAdd k i) := by
  rw [← laguerreFirstClusterExtendedDrift_eq_source r k d θ η hη x hx hxn hS hext]
  exact laguerreFirstClusterExtendedDrift_inward_bound r k d θ η hθ hη x hxn hS hext

lemma laguerreFirstClusterExtendedDrift_at_zero_cluster (r k : ℕ) (d θ η : ℝ)
    (x : Fin (r+k) → ℝ) (hz : ∀ i : Fin r, x (Fin.castAdd k i)=0) :
    laguerreFirstClusterExtendedDrift r k d θ η x = laguerreTraceDimension r d θ := by
  simp only [laguerreFirstClusterExtendedDrift,hz,zero_mul,Finset.sum_const_zero,mul_zero,add_zero]

lemma laguerreFirstClusterExtendedDrift_at_sum_zero (r k : ℕ) (d θ η : ℝ)
    (x : Fin (r+k) → ℝ) (hxn : ∀ i, 0 ≤ x i) (hz : laguerreFirstClusterSum r k x=0) :
    laguerreFirstClusterExtendedDrift r k d θ η x = laguerreTraceDimension r d θ := by
  apply laguerreFirstClusterExtendedDrift_at_zero_cluster
  intro i
  exact le_antisymm ((laguerre_first_cluster_coordinate_le_sum r k x hxn i).trans hz.le) (hxn _)

lemma laguerre_first_cluster_variance (r k : ℕ) (x : Fin (r+k) → ℝ)
    (hxn : ∀ i, 0 ≤ x i) :
    (∑ i : Fin r, laguerreItoDiffusion (x (Fin.castAdd k i))^2) =
      4*laguerreFirstClusterSum r k x := by
  simp only [laguerreItoDiffusion_sq _ (hxn _),laguerreFirstClusterSum,Finset.mul_sum]

lemma laguerreFirstClusterExtendedDrift_bounded_on_box (r k : ℕ) (d θ η R : ℝ)
    (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Icc (0 : Fin (r+k) → ℝ) (fun _ => R),
        |laguerreFirstClusterExtendedDrift r k d θ η x| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : Fin (r+k) → ℝ) (fun _ => R))).exists_bound_of_continuousOn
    (laguerreFirstClusterExtendedDrift_continuous r k d θ η hη).continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx
  exact (show |laguerreFirstClusterExtendedDrift r k d θ η x| ≤ C by
    simpa only [Real.norm_eq_abs] using hC x hx).trans (le_max_left _ _)

lemma laguerreFirstClusterExtendedDrift_no_external (r : ℕ) (d θ η : ℝ)
    (x : Fin (r+0) → ℝ) :
    laguerreFirstClusterExtendedDrift r 0 d θ η x = laguerreTraceDimension r d θ := by
  simp only [laguerreFirstClusterExtendedDrift,Finset.univ_eq_empty,Finset.sum_empty,
    Finset.sum_const_zero,mul_zero,add_zero]

lemma laguerreItoDrift_permutation (n : ℕ) (d θ : ℝ) (x : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) (i : Fin n) :
    laguerreItoDrift n d θ (fun j => x (e j)) i = laguerreItoDrift n d θ x (e i) := by
  have h1 : (∑ j ∈ Finset.univ.erase i, 2*x (e i)/(x (e i)-x (e j))) =
      ∑ j : Fin n, 2*x (e i)/(x (e i)-x (e j)) :=
    Finset.sum_erase Finset.univ (by simp)
  have h2 : (∑ j ∈ Finset.univ.erase (e i),2*x (e i)/(x (e i)-x j)) =
      ∑ j : Fin n,2*x (e i)/(x (e i)-x j) :=
    Finset.sum_erase Finset.univ (by simp)
  unfold laguerreItoDrift
  rw [h1,h2]
  congr 2
  exact Fintype.sum_equiv e (fun j => 2*x (e i)/(x (e i)-x (e j)))
    (fun j => 2*x (e i)/(x (e i)-x j)) (fun _ => rfl)

end LaguerreGeneral.Internal
