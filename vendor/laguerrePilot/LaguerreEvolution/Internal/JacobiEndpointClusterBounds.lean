module

public import LaguerreEvolution.Internal.JacobiClusterDriftAlgebra
public import LaguerreEvolution.Internal.JacobiGapRegularization
import Mathlib.Tactic

/-! Continuous cluster-drift coefficients and their actual source agreement
near an endpoint cluster. The singular internal interactions are cancelled
before extending the external gaps. No limiting SDE or occupation assertion
is assumed or concluded. -/

@[expose] public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

noncomputable def jacobiFirstClusterSum (r k : ℕ) (x : Fin (r + k) → ℝ) : ℝ :=
  ∑ i : Fin r, x (Fin.castAdd k i)

noncomputable def jacobiFirstClusterExtendedDrift (r k : ℕ) (a b θ δ : ℝ)
    (x : Fin (r + k) → ℝ) : ℝ :=
  2 * θ * ((r : ℝ) * (a + (r : ℝ) - 1) -
    (a + b + 2 * ((r : ℝ) - 1)) * jacobiFirstClusterSum r k x +
      ∑ i : Fin r, ∑ j : Fin k,
        (2 * x (Fin.castAdd k i) * (1 - x (Fin.castAdd k i))) *
          jacobiGapRegularization (δ / 2) (x (Fin.castAdd k i) - x (Fin.natAdd r j)))

lemma jacobiFirstClusterSum_continuous (r k : ℕ) : Continuous (jacobiFirstClusterSum r k) := by
  unfold jacobiFirstClusterSum
  fun_prop

lemma jacobiFirstClusterSum_cube_bounds (r k : ℕ) (x : Fin (r + k) → ℝ)
    (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    0 ≤ jacobiFirstClusterSum r k x ∧ jacobiFirstClusterSum r k x ≤ r := by
  constructor
  · exact Finset.sum_nonneg fun i _ => hxcube.1 _
  · calc
      _ ≤ ∑ _i : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ => hxcube.2 _
      _ = _ := by simp

lemma jacobi_first_cluster_coordinate_le_sum (r k : ℕ) (x : Fin (r + k) → ℝ)
    (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1) (i : Fin r) :
    x (Fin.castAdd k i) ≤ jacobiFirstClusterSum r k x := by
  exact Finset.single_le_sum (f := fun j : Fin r => x (Fin.castAdd k j))
    (fun j _ => hxcube.1 _) (Finset.mem_univ i)

lemma jacobiFirstClusterExtendedDrift_continuous (r k : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ) :
    Continuous (jacobiFirstClusterExtendedDrift r k a b θ δ) := by
  have hg := jacobiGapRegularization_continuous (δ / 2) (by positivity)
  unfold jacobiFirstClusterExtendedDrift
  apply continuous_const.mul
  apply (continuous_const.sub (continuous_const.mul (jacobiFirstClusterSum_continuous r k))).add
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((continuous_const.mul (continuous_apply _)).mul (continuous_const.sub (continuous_apply _))).mul
    (hg.comp ((continuous_apply _).sub (continuous_apply _)))

lemma jacobi_first_cluster_external_gap (r k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (x : Fin (r + k) → ℝ) (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hS : jacobiFirstClusterSum r k x ≤ δ / 2)
    (hext : ∀ j : Fin k, δ ≤ x (Fin.natAdd r j)) (i : Fin r) (j : Fin k) :
    δ / 2 ≤ |x (Fin.castAdd k i) - x (Fin.natAdd r j)| := by
  have hi := (jacobi_first_cluster_coordinate_le_sum r k x hxcube i).trans hS
  have hj := hext j
  rw [abs_of_nonpos (by linarith : x (Fin.castAdd k i) - x (Fin.natAdd r j) ≤ 0)]
  linarith

lemma jacobiFirstClusterExtendedDrift_eq_polynomial_external (r k : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ)
    (x : Fin (r + k) → ℝ)
    (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hS : jacobiFirstClusterSum r k x ≤ δ / 2)
    (hext : ∀ j : Fin k, δ ≤ x (Fin.natAdd r j)) :
    jacobiFirstClusterExtendedDrift r k a b θ δ x =
      2 * θ * ((r : ℝ) * (a + (r : ℝ) - 1) -
        (a + b + 2 * ((r : ℝ) - 1)) * jacobiFirstClusterSum r k x +
          ∑ i : Fin r, ∑ j : Fin k,
            2 * x (Fin.castAdd k i) * (1 - x (Fin.castAdd k i)) /
              (x (Fin.castAdd k i) - x (Fin.natAdd r j))) := by
  unfold jacobiFirstClusterExtendedDrift jacobiFirstClusterSum
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [jacobiGapRegularization_eq_reciprocal (δ / 2) (by positivity) _
    (jacobi_first_cluster_external_gap r k δ hδ x hxcube hS hext i j)]
  ring

lemma jacobiFirstClusterExtendedDrift_eq_source (r k : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ)
    (x : Fin (r + k) → ℝ) (hx : Function.Injective x)
    (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hS : jacobiFirstClusterSum r k x ≤ δ / 2)
    (hext : ∀ j : Fin k, δ ≤ x (Fin.natAdd r j)) :
    jacobiFirstClusterExtendedDrift r k a b θ δ x =
      ∑ i : Fin r, jacobiItoDrift (r + k) a b θ x (Fin.castAdd k i) := by
  rw [jacobiFirstClusterExtendedDrift_eq_polynomial_external r k a b θ δ hδ x hxcube hS hext,
    jacobiItoDrift_first_cluster_sum r k a b θ x hx]
  rfl

lemma jacobi_first_cluster_external_sum_bounds (r k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (x : Fin (r + k) → ℝ) (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hS : jacobiFirstClusterSum r k x ≤ δ / 2)
    (hext : ∀ j : Fin k, δ ≤ x (Fin.natAdd r j)) :
    -(4 * (k : ℝ) / δ) * jacobiFirstClusterSum r k x ≤
      (∑ i : Fin r, ∑ j : Fin k,
        2 * x (Fin.castAdd k i) * (1 - x (Fin.castAdd k i)) /
          (x (Fin.castAdd k i) - x (Fin.natAdd r j))) ∧
      (∑ i : Fin r, ∑ j : Fin k,
        2 * x (Fin.castAdd k i) * (1 - x (Fin.castAdd k i)) /
          (x (Fin.castAdd k i) - x (Fin.natAdd r j))) ≤ 0 := by
  have hh (i : Fin r) (j : Fin k) := jacobi_cluster_external_interaction_bound
    (x (Fin.castAdd k i)) (x (Fin.natAdd r j)) δ
    ⟨hxcube.1 _, hxcube.2 _⟩ (hext j) hδ
    ((jacobi_first_cluster_coordinate_le_sum r k x hxcube i).trans hS)
  constructor
  · calc
      _ = ∑ i : Fin r, ∑ _j : Fin k, -(4 / δ) * x (Fin.castAdd k i) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          jacobiFirstClusterSum, ← Finset.mul_sum]
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hh i j).1
  · exact Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => (hh i j).2

lemma jacobi_first_cluster_polynomial_inward_bound (r k : ℕ) (a b θ δ : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) (x : Fin (r + k) → ℝ)
    (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hS : jacobiFirstClusterSum r k x ≤ δ / 2)
    (hext : ∀ j : Fin k, δ ≤ x (Fin.natAdd r j)) :
    2 * θ * (r : ℝ) * (a + (r : ℝ) - 1) -
        (2 * θ * (|a + b + 2 * ((r : ℝ) - 1)| + 4 * (k : ℝ) / δ)) *
          jacobiFirstClusterSum r k x ≤
      2 * θ * ((r : ℝ) * (a + (r : ℝ) - 1) -
        (a + b + 2 * ((r : ℝ) - 1)) * jacobiFirstClusterSum r k x +
          ∑ i : Fin r, ∑ j : Fin k,
            2 * x (Fin.castAdd k i) * (1 - x (Fin.castAdd k i)) /
              (x (Fin.castAdd k i) - x (Fin.natAdd r j))) := by
  have he := (jacobi_first_cluster_external_sum_bounds r k δ hδ x hxcube hS hext).1
  have hreg := mul_le_mul_of_nonneg_right (le_abs_self (a + b + 2 * ((r : ℝ) - 1)))
    (jacobiFirstClusterSum_cube_bounds r k x hxcube).1
  have hpoly :
      (r : ℝ) * (a + (r : ℝ) - 1) -
          (|a + b + 2 * ((r : ℝ) - 1)| + 4 * (k : ℝ) / δ) * jacobiFirstClusterSum r k x ≤
        (r : ℝ) * (a + (r : ℝ) - 1) -
          (a + b + 2 * ((r : ℝ) - 1)) * jacobiFirstClusterSum r k x +
            ∑ i : Fin r, ∑ j : Fin k,
              2 * x (Fin.castAdd k i) * (1 - x (Fin.castAdd k i)) /
                (x (Fin.castAdd k i) - x (Fin.natAdd r j)) := by
    linarith only [he, hreg]
  have hmul := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 2 * θ by positivity)
  nlinarith only [hmul]

lemma jacobi_first_cluster_source_inward_bound (r k : ℕ) (a b θ δ : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) (x : Fin (r + k) → ℝ) (hx : Function.Injective x)
    (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hS : jacobiFirstClusterSum r k x ≤ δ / 2)
    (hext : ∀ j : Fin k, δ ≤ x (Fin.natAdd r j)) :
    2 * θ * (r : ℝ) * (a + (r : ℝ) - 1) -
        (2 * θ * (|a + b + 2 * ((r : ℝ) - 1)| + 4 * (k : ℝ) / δ)) *
          jacobiFirstClusterSum r k x ≤
      ∑ i : Fin r, jacobiItoDrift (r + k) a b θ x (Fin.castAdd k i) := by
  rw [jacobiItoDrift_first_cluster_sum r k a b θ x hx]
  exact jacobi_first_cluster_polynomial_inward_bound r k a b θ δ hθ hδ x hxcube hS hext

lemma jacobiFirstClusterExtendedDrift_inward_bound (r k : ℕ) (a b θ δ : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) (x : Fin (r + k) → ℝ)
    (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hS : jacobiFirstClusterSum r k x ≤ δ / 2)
    (hext : ∀ j : Fin k, δ ≤ x (Fin.natAdd r j)) :
    2 * θ * (r : ℝ) * (a + (r : ℝ) - 1) -
        (2 * θ * (|a + b + 2 * ((r : ℝ) - 1)| + 4 * (k : ℝ) / δ)) *
          jacobiFirstClusterSum r k x ≤ jacobiFirstClusterExtendedDrift r k a b θ δ x := by
  rw [jacobiFirstClusterExtendedDrift_eq_polynomial_external r k a b θ δ hδ x hxcube hS hext]
  exact jacobi_first_cluster_polynomial_inward_bound r k a b θ δ hθ hδ x hxcube hS hext

lemma jacobiFirstClusterExtendedDrift_at_zero_cluster (r k : ℕ) (a b θ δ : ℝ)
    (x : Fin (r + k) → ℝ) (hz : ∀ i : Fin r, x (Fin.castAdd k i) = 0) :
    jacobiFirstClusterExtendedDrift r k a b θ δ x = 2 * θ * (r : ℝ) * (a + (r : ℝ) - 1) := by
  simp only [jacobiFirstClusterExtendedDrift, jacobiFirstClusterSum, hz, zero_mul,
    Finset.sum_const_zero, mul_zero, sub_zero, add_zero]
  ring

lemma jacobiFirstClusterExtendedDrift_at_sum_zero (r k : ℕ) (a b θ δ : ℝ)
    (x : Fin (r + k) → ℝ) (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hz : jacobiFirstClusterSum r k x = 0) :
    jacobiFirstClusterExtendedDrift r k a b θ δ x = 2 * θ * (r : ℝ) * (a + (r : ℝ) - 1) := by
  apply jacobiFirstClusterExtendedDrift_at_zero_cluster
  intro i
  exact le_antisymm ((jacobi_first_cluster_coordinate_le_sum r k x hxcube i).trans hz.le) (hxcube.1 _)

lemma jacobi_first_cluster_variance_le (r k : ℕ) (x : Fin (r + k) → ℝ)
    (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    (∑ i : Fin r, jacobiItoDiffusion (x (Fin.castAdd k i)) ^ 2) ≤ 4 * jacobiFirstClusterSum r k x := by
  unfold jacobiFirstClusterSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [jacobiItoDiffusion_sq _ ⟨hxcube.1 _, hxcube.2 _⟩]
  nlinarith only [sq_nonneg (x (Fin.castAdd k i))]

lemma jacobiFirstClusterExtendedDrift_bounded_on_cube (r k : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : Fin (r + k) → ℝ) 1,
      |jacobiFirstClusterExtendedDrift r k a b θ δ x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : Fin (r + k) → ℝ) 1)).exists_bound_of_continuousOn
    (jacobiFirstClusterExtendedDrift_continuous r k a b θ δ hδ).continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (show |jacobiFirstClusterExtendedDrift r k a b θ δ x| ≤ C by
    simpa only [Real.norm_eq_abs] using hC x hx).trans (le_max_left _ _)

lemma jacobi_cluster_external_lower_of_next (r k : ℕ) (δ : ℝ)
    (x : Fin (r + (k + 1)) → ℝ) (hx : Monotone x)
    (hnext : δ ≤ x (Fin.natAdd r (0 : Fin (k + 1)))) :
    ∀ j : Fin (k + 1), δ ≤ x (Fin.natAdd r j) := by
  intro j
  apply hnext.trans
  apply hx
  change r + 0 ≤ r + j.val
  omega

lemma jacobiFirstClusterExtendedDrift_no_external (r : ℕ) (a b θ δ : ℝ)
    (x : Fin (r + 0) → ℝ) :
    jacobiFirstClusterExtendedDrift r 0 a b θ δ x =
      2 * θ * ((r : ℝ) * (a + (r : ℝ) - 1) -
        (a + b + 2 * ((r : ℝ) - 1)) * jacobiFirstClusterSum r 0 x) := by
  simp only [jacobiFirstClusterExtendedDrift, Finset.univ_eq_empty, Finset.sum_empty,
    Finset.sum_const_zero, add_zero]

lemma jacobiItoDrift_permutation (n : ℕ) (a b θ : ℝ) (x : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) (i : Fin n) :
    jacobiItoDrift n a b θ (fun j => x (e j)) i = jacobiItoDrift n a b θ x (e i) := by
  have h1 : (∑ j ∈ Finset.univ.erase i,
      2 * x (e i) * (1 - x (e i)) / (x (e i) - x (e j))) =
      ∑ j : Fin n, 2 * x (e i) * (1 - x (e i)) / (x (e i) - x (e j)) :=
    Finset.sum_erase Finset.univ (by simp)
  have h2 : (∑ j ∈ Finset.univ.erase (e i),
      2 * x (e i) * (1 - x (e i)) / (x (e i) - x j)) =
      ∑ j : Fin n, 2 * x (e i) * (1 - x (e i)) / (x (e i) - x j) :=
    Finset.sum_erase Finset.univ (by simp)
  unfold jacobiItoDrift
  rw [h1, h2]
  congr 2
  exact Fintype.sum_equiv e
    (fun j => 2 * x (e i) * (1 - x (e i)) / (x (e i) - x (e j)))
    (fun j => 2 * x (e i) * (1 - x (e i)) / (x (e i) - x j)) (fun _ => rfl)

lemma jacobiItoDrift_complement (n : ℕ) (a b θ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    jacobiItoDrift n b a θ (fun j => 1 - x j) i = -jacobiItoDrift n a b θ x i := by
  have hp (u v : ℝ) : 2 * (1 - u) * (1 - (1 - u)) / ((1 - u) - (1 - v)) =
      -(2 * u * (1 - u) / (u - v)) := by
    have hn : 2 * (1 - u) * (1 - (1 - u)) = 2 * u * (1 - u) := by ring
    have hd : (1 - u) - (1 - v) = -(u - v) := by ring
    rw [hn, hd, div_neg]
  unfold jacobiItoDrift
  simp_rw [hp, Finset.sum_neg_distrib]
  ring

def jacobiEndpointReflection (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ := fun i => 1 - x i.rev

lemma jacobiEndpointReflection_continuous (n : ℕ) : Continuous (jacobiEndpointReflection n) := by
  unfold jacobiEndpointReflection
  fun_prop

lemma jacobiEndpointReflection_cube (n : ℕ) (x : Fin n → ℝ)
    (hx : x ∈ Icc (0 : Fin n → ℝ) 1) :
    jacobiEndpointReflection n x ∈ Icc (0 : Fin n → ℝ) 1 := by
  constructor
  · intro i
    exact sub_nonneg.mpr (hx.2 i.rev)
  · intro i
    change 1 - x i.rev ≤ (1 : ℝ)
    have hi : (0 : ℝ) ≤ x i.rev := hx.1 i.rev
    linarith only [hi]

lemma jacobiEndpointReflection_injective (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x) :
    Function.Injective (jacobiEndpointReflection n x) := by
  intro i j hij
  apply Fin.rev_injective
  apply hx
  dsimp only [jacobiEndpointReflection] at hij
  linarith only [hij]

lemma jacobiEndpointReflection_strictMono (n : ℕ) (x : Fin n → ℝ) (hx : StrictMono x) :
    StrictMono (jacobiEndpointReflection n x) := by
  intro i j hij
  have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  have h := hx hrev
  dsimp only [jacobiEndpointReflection]
  linarith only [h]

lemma jacobiItoDrift_endpoint_reflection (n : ℕ) (a b θ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    jacobiItoDrift n b a θ (jacobiEndpointReflection n x) i = -jacobiItoDrift n a b θ x i.rev := by
  change jacobiItoDrift n b a θ (fun j => (fun l => 1 - x l) (Fin.revPerm j)) i = _
  rw [jacobiItoDrift_permutation n b a θ (fun l => 1 - x l) Fin.revPerm i,
    jacobiItoDrift_complement]
  rfl

noncomputable def jacobiLastClusterDeficit (r k : ℕ) (x : Fin (r + k) → ℝ) : ℝ :=
  jacobiFirstClusterSum r k (jacobiEndpointReflection (r + k) x)

noncomputable def jacobiLastClusterExtendedInwardDrift (r k : ℕ) (a b θ δ : ℝ)
    (x : Fin (r + k) → ℝ) : ℝ :=
  jacobiFirstClusterExtendedDrift r k b a θ δ (jacobiEndpointReflection (r + k) x)

lemma jacobiLastClusterDeficit_continuous (r k : ℕ) : Continuous (jacobiLastClusterDeficit r k) :=
  (jacobiFirstClusterSum_continuous r k).comp (jacobiEndpointReflection_continuous (r + k))

lemma jacobiLastClusterDeficit_cube_bounds (r k : ℕ) (x : Fin (r + k) → ℝ)
    (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    0 ≤ jacobiLastClusterDeficit r k x ∧ jacobiLastClusterDeficit r k x ≤ r :=
  jacobiFirstClusterSum_cube_bounds r k _ (jacobiEndpointReflection_cube (r + k) x hxcube)

lemma jacobiLastClusterExtendedInwardDrift_continuous (r k : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ) :
    Continuous (jacobiLastClusterExtendedInwardDrift r k a b θ δ) :=
  (jacobiFirstClusterExtendedDrift_continuous r k b a θ δ hδ).comp
    (jacobiEndpointReflection_continuous (r + k))

lemma jacobiLastClusterExtendedInwardDrift_eq_source (r k : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ)
    (x : Fin (r + k) → ℝ) (hx : Function.Injective x)
    (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hS : jacobiLastClusterDeficit r k x ≤ δ / 2)
    (hext : ∀ j : Fin k, δ ≤ 1 - x (Fin.natAdd r j).rev) :
    jacobiLastClusterExtendedInwardDrift r k a b θ δ x =
      -(∑ i : Fin r, jacobiItoDrift (r + k) a b θ x (Fin.castAdd k i).rev) := by
  unfold jacobiLastClusterExtendedInwardDrift
  rw [jacobiFirstClusterExtendedDrift_eq_source r k b a θ δ hδ _
    (jacobiEndpointReflection_injective (r + k) x hx) (jacobiEndpointReflection_cube (r + k) x hxcube) hS hext]
  simp_rw [jacobiItoDrift_endpoint_reflection, Finset.sum_neg_distrib]

lemma jacobiLastClusterExtendedInwardDrift_inward_bound (r k : ℕ) (a b θ δ : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) (x : Fin (r + k) → ℝ)
    (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hS : jacobiLastClusterDeficit r k x ≤ δ / 2)
    (hext : ∀ j : Fin k, δ ≤ 1 - x (Fin.natAdd r j).rev) :
    2 * θ * (r : ℝ) * (b + (r : ℝ) - 1) -
        (2 * θ * (|b + a + 2 * ((r : ℝ) - 1)| + 4 * (k : ℝ) / δ)) *
          jacobiLastClusterDeficit r k x ≤ jacobiLastClusterExtendedInwardDrift r k a b θ δ x :=
  jacobiFirstClusterExtendedDrift_inward_bound r k b a θ δ hθ hδ _
    (jacobiEndpointReflection_cube (r + k) x hxcube) hS hext

lemma jacobiLastClusterExtendedInwardDrift_at_deficit_zero (r k : ℕ) (a b θ δ : ℝ)
    (x : Fin (r + k) → ℝ) (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1)
    (hz : jacobiLastClusterDeficit r k x = 0) :
    jacobiLastClusterExtendedInwardDrift r k a b θ δ x = 2 * θ * (r : ℝ) * (b + (r : ℝ) - 1) :=
  jacobiFirstClusterExtendedDrift_at_sum_zero r k b a θ δ _
    (jacobiEndpointReflection_cube (r + k) x hxcube) hz

lemma jacobiLastClusterExtendedInwardDrift_bounded_on_cube (r k : ℕ) (a b θ δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : Fin (r + k) → ℝ) 1,
      |jacobiLastClusterExtendedInwardDrift r k a b θ δ x| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := jacobiFirstClusterExtendedDrift_bounded_on_cube r k b a θ δ hδ
  exact ⟨C, hC, fun x hx => hbound _ (jacobiEndpointReflection_cube (r + k) x hx)⟩

lemma jacobiItoDiffusion_complement (z : ℝ) : jacobiItoDiffusion (1 - z) = jacobiItoDiffusion z := by
  have hq : (1 - z) * (1 - (1 - z)) = z * (1 - z) := by ring
  simp only [jacobiItoDiffusion, hq]

lemma jacobi_last_cluster_variance_le (r k : ℕ) (x : Fin (r + k) → ℝ)
    (hxcube : x ∈ Icc (0 : Fin (r + k) → ℝ) 1) :
    (∑ i : Fin r, jacobiItoDiffusion (x (Fin.castAdd k i).rev) ^ 2) ≤
      4 * jacobiLastClusterDeficit r k x := by
  have h := jacobi_first_cluster_variance_le r k (jacobiEndpointReflection (r + k) x)
    (jacobiEndpointReflection_cube (r + k) x hxcube)
  simpa only [jacobiEndpointReflection, jacobiItoDiffusion_complement, jacobiLastClusterDeficit] using h

end LaguerreGeneral.Internal
