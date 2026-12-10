module

public import LaguerreEvolution.Internal.SecondOrderTaylorMesh
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Second-order Taylor remainders in a real normed space.  These are ordinary
analytic tools; no stochastic formula or paper-facing statement is assumed. -/

@[expose] public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def vectorTaylorRemainder (f : E → ℝ) (x y : E) : ℝ :=
  f y - f x - fderiv ℝ f x (y - x) -
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (y - x) (y - x)

noncomputable def vectorTaylorSum (f : E → ℝ) (u : ℕ → E) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, vectorTaylorRemainder f (u i) (u (i + 1))

lemma line_deriv_fderiv (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x v : E) (t : ℝ) :
    deriv (fun s : ℝ => f (x + s • v)) t = fderiv ℝ f (x + t • v) v := by
  simpa only [Function.comp_def, id_eq, one_smul] using
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id t).smul_const v).const_add x)).deriv

lemma line_second_deriv_fderiv (f : E → ℝ) (hf : ContDiff ℝ 2 f)
    (x v : E) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => f (x + s • v)) t =
      fderiv ℝ (fderiv ℝ f) (x + t • v) v v := by
  have hd : deriv (fun s : ℝ => f (x + s • v)) =
      fun s : ℝ => fderiv ℝ f (x + s • v) v :=
    funext (line_deriv_fderiv f hf x v)
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hline := (((hasDerivAt_id t).smul_const v).const_add x)
  have hh := ((hdf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    hline).clm_apply (hasDerivAt_const t v)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd]
  simpa only [Function.comp_def, id_eq, one_smul, map_zero, add_zero] using hh.deriv

lemma vector_taylor_second_order_mean (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x y : E) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      f y - f x - fderiv ℝ f x (y - x) =
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) (y - x) := by
  have hc : ContDiff ℝ 2 (fun t : ℝ => f (x + t • (y - x))) :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨t, ht, he⟩ := taylor_second_order_mean _ hc 0 1 (by norm_num)
  refine ⟨t, by simpa only [uIoo_of_lt (by norm_num : (0 : ℝ) < 1)] using ht, ?_⟩
  rw [line_deriv_fderiv f hf, line_second_deriv_fderiv f hf] at he
  simpa only [zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, one_pow,
    mul_one, div_eq_mul_inv, one_mul, mul_comm] using he

set_option backward.isDefEq.respectTransparency false in
lemma vectorTaylorRemainder_uniform (f : E → ℝ) (hf : ContDiff ℝ 2 f)
    (K : Set E) (hK : IsCompact K) (hconv : Convex ℝ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      ‖vectorTaylorRemainder f x y‖ ≤ ε * ‖y - x‖ ^ 2 := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hh : Continuous (fderiv ℝ (fderiv ℝ f)) := hdf.continuous_fderiv (by norm_num)
  have hu : UniformContinuousOn (fderiv ℝ (fderiv ℝ f)) K :=
    hK.uniformContinuousOn_of_continuous hh.continuousOn
  obtain ⟨δ, hδ, hm⟩ := (Metric.uniformContinuousOn_iff (f := fderiv ℝ (fderiv ℝ f))).mp hu (2 * ε) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  obtain ⟨t, ht, he⟩ := vector_taylor_second_order_mean f hf x y
  let z := x + t • (y - x)
  have hz : z ∈ K := by
    have hz' := hconv hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    convert hz' using 1; module
  have hzx : dist z x < δ := by
    rw [dist_eq_norm]
    have hz' : z - x = t • (y - x) := by dsimp [z]; abel
    rw [hz', norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    calc
      t * ‖y - x‖ ≤ ‖y - x‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2.le
      _ < δ := by simpa only [dist_eq_norm, norm_sub_rev] using hxy
  have hmod : ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x‖ ≤ 2 * ε :=
    by
      have hm' := hm z hz x hx hzx
      rw [dist_eq_norm (fderiv ℝ (fderiv ℝ f) z) (fderiv ℝ (fderiv ℝ f) x)] at hm'
      exact hm'.le
  have hr : vectorTaylorRemainder f x y = (1 / 2 : ℝ) *
      (fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x) (y - x) (y - x) := by
    dsimp only [vectorTaylorRemainder]
    rw [he]
    simp only [sub_apply]
    ring
  rw [hr, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x‖ *
        ‖y - x‖ * ‖y - x‖) := by
      gcongr
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
    _ ≤ (1 / 2 : ℝ) * (2 * ε * ‖y - x‖ * ‖y - x‖) := by gcongr
    _ = _ := by ring

lemma vectorTaylorRemainder_continuous (f : E → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : E × E => vectorTaylorRemainder f p.1 p.2) := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hh : Continuous (fderiv ℝ (fderiv ℝ f)) := hdf.continuous_fderiv (by norm_num)
  have hd := continuous_snd.sub (continuous_fst : Continuous (fun p : E × E => p.1))
  exact (((hf.continuous.comp continuous_snd).sub
    (hf.continuous.comp continuous_fst)).sub
      (((hf.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply hd)).sub
        (continuous_const.mul (((hh.comp continuous_fst).clm_apply hd).clm_apply hd))

lemma vectorTaylorSum_mesh_identity (f : E → ℝ) (u : ℕ → E) (N : ℕ) :
    f (u N) - f (u 0) =
      (∑ i ∈ Finset.range N, fderiv ℝ f (u i) (u (i + 1) - u i)) +
        (1 / 2 : ℝ) * (∑ i ∈ Finset.range N,
          fderiv ℝ (fderiv ℝ f) (u i) (u (i + 1) - u i) (u (i + 1) - u i)) +
            vectorTaylorSum f u N := by
  rw [← Finset.sum_range_sub (fun i => f (u i)) N]
  simp only [vectorTaylorSum, vectorTaylorRemainder, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma vectorTaylorSum_uniform_bound (f : E → ℝ) (hf : ContDiff ℝ 2 f)
    (K : Set E) (hK : IsCompact K) (hconv : Convex ℝ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (u : ℕ → E) (N : ℕ), (∀ i ≤ N, u i ∈ K) →
      (∀ i < N, dist (u i) (u (i + 1)) < δ) →
        ‖vectorTaylorSum f u N‖ ≤ ε * ∑ i ∈ Finset.range N, ‖u (i + 1) - u i‖ ^ 2 := by
  obtain ⟨δ, hδ, hb⟩ := vectorTaylorRemainder_uniform f hf K hK hconv ε hε
  refine ⟨δ, hδ, ?_⟩
  intro u N hu hd
  calc
    _ ≤ ∑ i ∈ Finset.range N, ‖vectorTaylorRemainder f (u i) (u (i + 1))‖ := norm_sum_le ..
    _ ≤ ∑ i ∈ Finset.range N, ε * ‖u (i + 1) - u i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hin := Finset.mem_range.mp hi
      exact hb _ (hu i hin.le) _ (hu (i + 1) (Nat.succ_le_of_lt hin)) (hd i hin)
    _ = _ := (Finset.mul_sum ..).symm

end LaguerreGeneral.Internal
