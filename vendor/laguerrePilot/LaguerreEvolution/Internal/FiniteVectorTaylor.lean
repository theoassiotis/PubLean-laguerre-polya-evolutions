module

public import LaguerreEvolution.Internal.MultivariateTaylor
public import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

/-! Coordinate expansions and dimension-free quadratic control for the finite
product's sup norm. The Hessian sum includes every ordered pair of coordinates. -/

public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma finite_vector_linear_expansion (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  classical
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, smul_eq_mul]

lemma finite_vector_bilinear_expansion (H : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ)
    (v w : ι → ℝ) :
    H v w = ∑ i, ∑ j, v i * w j * H (Pi.single i 1) (Pi.single j 1) := by
  classical
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [finite_vector_linear_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq ι] in
lemma finite_vector_norm_sq_le (v : ι → ℝ) : ‖v‖ ^ 2 ≤ ∑ i, v i ^ 2 := by
  classical
  have hs : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb : ‖v‖ ≤ Real.sqrt (∑ i, v i ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  simpa only [Real.sq_sqrt hs] using
    (sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg _)).mpr hb

lemma finite_vector_taylor_mesh_identity (f : (ι → ℝ) → ℝ) (u : ℕ → ι → ℝ) (N : ℕ) :
    f (u N) - f (u 0) =
      (∑ k ∈ Finset.range N, ∑ i,
        (u (k + 1) i - u k i) * fderiv ℝ f (u k) (Pi.single i 1)) +
      (1 / 2 : ℝ) * (∑ k ∈ Finset.range N, ∑ i, ∑ j,
        (u (k + 1) i - u k i) * (u (k + 1) j - u k j) *
          fderiv ℝ (fderiv ℝ f) (u k) (Pi.single i 1) (Pi.single j 1)) +
      vectorTaylorSum f u N := by
  classical
  have hlin : (∑ k ∈ Finset.range N, fderiv ℝ f (u k) (u (k + 1) - u k)) =
      ∑ k ∈ Finset.range N, ∑ i,
        (u (k + 1) i - u k i) * fderiv ℝ f (u k) (Pi.single i 1) := by
    apply Finset.sum_congr rfl
    intro k _
    exact finite_vector_linear_expansion _ _
  have hquad : (∑ k ∈ Finset.range N,
      fderiv ℝ (fderiv ℝ f) (u k) (u (k + 1) - u k) (u (k + 1) - u k)) =
      ∑ k ∈ Finset.range N, ∑ i, ∑ j,
        (u (k + 1) i - u k i) * (u (k + 1) j - u k j) *
          fderiv ℝ (fderiv ℝ f) (u k) (Pi.single i 1) (Pi.single j 1) := by
    apply Finset.sum_congr rfl
    intro k _
    exact finite_vector_bilinear_expansion _ _ _
  rw [← hlin, ← hquad]
  exact vectorTaylorSum_mesh_identity f u N

omit [DecidableEq ι] in
lemma finite_vector_taylor_uniform_bound (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (K : Set (ι → ℝ)) (hK : IsCompact K) (hconv : Convex ℝ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (u : ℕ → ι → ℝ) (N : ℕ), (∀ k ≤ N, u k ∈ K) →
      (∀ k < N, dist (u k) (u (k + 1)) < δ) →
        ‖vectorTaylorSum f u N‖ ≤
          ε * ∑ k ∈ Finset.range N, ∑ i, (u (k + 1) i - u k i) ^ 2 := by
  obtain ⟨δ, hδ, hb⟩ := vectorTaylorSum_uniform_bound f hf K hK hconv ε hε
  refine ⟨δ, hδ, ?_⟩
  intro u N hu hd
  exact (hb u N hu hd).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ => by
      simpa only [Pi.sub_apply] using finite_vector_norm_sq_le (u (k + 1) - u k)) hε.le)

end LaguerreGeneral.Internal
