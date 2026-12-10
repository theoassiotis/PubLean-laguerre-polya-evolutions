module

public import LaguerreEvolution.Internal.JacobiDriftComparison
import Mathlib.Tactic

/-! L¹ one-sided control of the literal singular Jacobi drift on its strict
ordered cube. This is a coefficient theorem, not stochastic uniqueness. -/

public section

open Set MeasureTheory
open scoped BigOperators NNReal

namespace LaguerreGeneral.Internal

lemma strictMono_pointwise_min_max (n : ℕ) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) :
    StrictMono (fun i => min (x i) (y i)) ∧ StrictMono (fun i => max (x i) (y i)) := by
  constructor
  · intro i j hij
    exact lt_min ((min_le_left _ _).trans_lt (hx hij)) ((min_le_right _ _).trans_lt (hy hij))
  · intro i j hij
    exact max_lt ((hx hij).trans_le (le_max_left _ _)) ((hy hij).trans_le (le_max_right _ _))

lemma unitCube_pointwise_min_max (n : ℕ) (x y : Fin n → ℝ)
    (hx : x ∈ Icc (0 : Fin n → ℝ) 1) (hy : y ∈ Icc (0 : Fin n → ℝ) 1) :
    (fun i => min (x i) (y i)) ∈ Icc (0 : Fin n → ℝ) 1 ∧
      (fun i => max (x i) (y i)) ∈ Icc (0 : Fin n → ℝ) 1 := by
  exact ⟨⟨fun i => le_min (hx.1 i) (hy.1 i), fun i => (min_le_left _ _).trans (hx.2 i)⟩,
    ⟨fun i => (hx.1 i).trans (le_max_left _ _), fun i => max_le (hx.2 i) (hy.2 i)⟩⟩

lemma jacobiItoDrift_sign_difference_le_lattice (n : ℕ) (a b θ : ℝ) (hθ : 0 ≤ θ)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) (hycube : y ∈ Icc (0 : Fin n → ℝ) 1)
    (i : Fin n) :
    Real.sign (x i - y i) * (jacobiItoDrift n a b θ x i - jacobiItoDrift n a b θ y i) ≤
      jacobiItoDrift n a b θ (fun j => max (x j) (y j)) i -
        jacobiItoDrift n a b θ (fun j => min (x j) (y j)) i := by
  let u := fun j => min (x j) (y j)
  let v := fun j => max (x j) (y j)
  have hu := (strictMono_pointwise_min_max n x y hx hy).1
  have hv := (strictMono_pointwise_min_max n x y hx hy).2
  have huc := (unitCube_pointwise_min_max n x y hxcube hycube).1
  have hux : u ≤ x := fun j => min_le_left _ _
  have huy : u ≤ y := fun j => min_le_right _ _
  have hxv : x ≤ v := fun j => le_max_left _ _
  have hyv : y ≤ v := fun j => le_max_right _ _
  rcases lt_trichotomy (x i) (y i) with h | h | h
  · rw [Real.sign_of_neg (sub_neg.mpr h), neg_one_mul]
    have h1 := jacobiItoDrift_cooperative n a b θ hθ y v hy hv hycube hyv
      i (by dsimp [v]; rw [max_eq_right h.le])
    have h2 := jacobiItoDrift_cooperative n a b θ hθ u x hu hx huc hux
      i (by dsimp [u]; rw [min_eq_left h.le])
    linarith only [h1, h2]
  · rw [h, sub_self, Real.sign_zero, zero_mul]
    have huv : u ≤ v := fun j => (min_le_left _ _).trans (le_max_left _ _)
    have hi : u i = v i := by dsimp [u, v]; rw [h, min_self, max_self]
    have hm := jacobiItoDrift_cooperative n a b θ hθ u v hu hv huc huv i hi
    linarith only [hm]
  · rw [Real.sign_of_pos (sub_pos.mpr h), one_mul]
    have h1 := jacobiItoDrift_cooperative n a b θ hθ x v hx hv hxcube hxv
      i (by dsimp [v]; rw [max_eq_left h.le])
    have h2 := jacobiItoDrift_cooperative n a b θ hθ u y hu hy huc huy
      i (by dsimp [u]; rw [min_eq_right h.le])
    linarith only [h1, h2]

lemma jacobiItoDrift_l1_one_sided (n : ℕ) (a b θ : ℝ) (hθ : 0 ≤ θ)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) (hycube : y ∈ Icc (0 : Fin n → ℝ) 1) :
    (∑ i, Real.sign (x i - y i) * (jacobiItoDrift n a b θ x i - jacobiItoDrift n a b θ y i)) ≤
      -(2 * θ * (a + b + 2 * ((n : ℝ) - 1))) * ∑ i, |x i - y i| := by
  have hu := (strictMono_pointwise_min_max n x y hx hy).1
  have hv := (strictMono_pointwise_min_max n x y hx hy).2
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    jacobiItoDrift_sign_difference_le_lattice n a b θ hθ x y hx hy hxcube hycube i)
  rw [Finset.sum_sub_distrib, jacobiItoDrift_sum n a b θ _ hv.injective,
    jacobiItoDrift_sum n a b θ _ hu.injective] at hs
  have hgap : (∑ i, max (x i) (y i)) - (∑ i, min (x i) (y i)) = ∑ i, |x i - y i| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (max_sub_min_eq_abs _ _).trans (abs_sub_comm _ _)
  calc
    _ ≤ 2 * θ * ((n : ℝ) * (a + (n : ℝ) - 1) -
          (a + b + 2 * ((n : ℝ) - 1)) * ∑ i, max (x i) (y i)) -
        2 * θ * ((n : ℝ) * (a + (n : ℝ) - 1) -
          (a + b + 2 * ((n : ℝ) - 1)) * ∑ i, min (x i) (y i)) := hs
    _ = -(2 * θ * (a + b + 2 * ((n : ℝ) - 1))) *
        ((∑ i, max (x i) (y i)) - (∑ i, min (x i) (y i))) := by ring
    _ = _ := by rw [hgap]

lemma jacobiItoDrift_l1_dissipative (n : ℕ) (a b θ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) (hycube : y ∈ Icc (0 : Fin n → ℝ) 1) :
    (∑ i, Real.sign (x i - y i) * (jacobiItoDrift n a b θ x i - jacobiItoDrift n a b θ y i)) ≤ 0 := by
  rcases n with _ | n
  · simp
  · have hc : 0 ≤ a + b + 2 * (((n + 1 : ℕ) : ℝ) - 1) := by
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      positivity
    have hs := jacobiItoDrift_l1_one_sided (n + 1) a b θ hθ x y hx hy hxcube hycube
    exact hs.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))

lemma jacobi_coupled_coefficient_bounds (n : ℕ) (a b θ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) (hycube : y ∈ Icc (0 : Fin n → ℝ) 1) :
    ((∑ i, Real.sign (x i - y i) * (jacobiItoDrift n a b θ x i - jacobiItoDrift n a b θ y i)) ≤ 0) ∧
      ((∑ i, (jacobiItoDiffusion (x i) - jacobiItoDiffusion (y i)) ^ 2) ≤ 4 * ∑ i, |x i - y i|) := by
  exact ⟨jacobiItoDrift_l1_dissipative n a b θ ha hb hθ x y hx hy hxcube hycube,
    jacobiItoDiffusion_sum_sub_sq_le n x y hxcube hycube⟩

lemma jacobi_coupled_coefficient_bounds_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXcube : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hYcube : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXorder : ∀ᵐ ω ∂P, ∀ t, Monotone (X t ω))
    (hYorder : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω))
    (hXsep : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (hYsep : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y r.toNNReal ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ((∑ i, Real.sign (X r.toNNReal ω i - Y r.toNNReal ω i) *
        (jacobiItoDrift n a b θ (X r.toNNReal ω) i - jacobiItoDrift n a b θ (Y r.toNNReal ω) i)) ≤ 0) ∧
      ((∑ i, (jacobiItoDiffusion (X r.toNNReal ω i) - jacobiItoDiffusion (Y r.toNNReal ω i)) ^ 2) ≤
        4 * ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i|) := by
  filter_upwards [hXcube, hYcube, hXorder, hYorder, hXsep, hYsep] with ω hxc hyc hxo hyo hxs hys
  filter_upwards [hxs, hys] with r hxsep hysep
  exact jacobi_coupled_coefficient_bounds n a b θ ha hb hθ _ _
    ((hxo _).strictMono_of_injective hxsep) ((hyo _).strictMono_of_injective hysep) (hxc _) (hyc _)

end LaguerreGeneral.Internal
