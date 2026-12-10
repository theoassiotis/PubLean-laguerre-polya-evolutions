module

public import GLNSpde.Finite.LogParticleDrift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Deterministic stability of the logarithmic form of (7) in
arXiv:2605.06429v1. The common additive driving path cancels. -/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators

namespace GLNSpde

/-- Two log particle paths with common additive driving are contractive in
squared Euclidean distance. Strict ordering is required only almost
everywhere on the interval of integration, so the starting rows may tie. -/
theorem glLogParticle_contraction {n : ℕ} (θ : ℝ)
    (x y noise : ℝ → Fin n → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hxint : ∀ i, IntervalIntegrable (fun r => glLogParticleDrift θ (x r) i) volume a b)
    (hyint : ∀ i, IntervalIntegrable (fun r => glLogParticleDrift θ (y r) i) volume a b)
    (hx : ∀ t ∈ Icc a b, ∀ i, x t i = x a i + noise t i +
      ∫ r in a..t, glLogParticleDrift θ (x r) i)
    (hy : ∀ t ∈ Icc a b, ∀ i, y t i = y a i + noise t i +
      ∫ r in a..t, glLogParticleDrift θ (y r) i)
    (hstrict : ∀ᵐ t ∂volume.restrict (Ioc a b), StrictMono (x t) ∧ StrictMono (y t)) :
    ∑ i, (x b i - y b i) ^ 2 ≤ ∑ i, (x a i - y a i) ^ 2 := by
  let g : Fin n → ℝ → ℝ := fun i r => glLogParticleDrift θ (x r) i - glLogParticleDrift θ (y r) i
  let d : Fin n → ℝ → ℝ := fun i t => (x a i - y a i) + ∫ r in a..t, g i r
  have hg (i : Fin n) : IntervalIntegrable (g i) volume a b := (hxint i).sub (hyint i)
  have hbase : a ∈ uIcc a b := left_mem_uIcc
  have hd (i : Fin n) : AbsolutelyContinuousOnInterval (d i) a b := by
    have hc (c : ℝ) : AbsolutelyContinuousOnInterval (fun _ => c) a b := by
      simpa [AbsolutelyContinuousOnInterval] using
        (tendsto_const_nhds (x := (0 : ℝ)) :
          Filter.Tendsto (fun _ => (0 : ℝ)) _ (nhds 0))
    exact (hc (x a i - y a i)).fun_add
      ((hg i).absolutelyContinuousOnInterval_intervalIntegral hbase)
  have hpath (i : Fin n) (t : ℝ) (ht : t ∈ Icc a b) : d i t = x t i - y t i := by
    have ht' : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
    rw [hx t ht i, hy t ht i]
    dsimp [d, g]
    rw [intervalIntegral.integral_sub ((hxint i).mono_set (uIcc_subset_uIcc left_mem_uIcc ht'))
      ((hyint i).mono_set (uIcc_subset_uIcc left_mem_uIcc ht'))]
    ring
  have hderiv (i : Fin n) : ∀ᵐ t ∂volume, t ∈ uIcc a b → deriv (d i) t = g i t := by
    filter_upwards [(hg i).ae_hasDerivAt_integral] with t ht htab
    exact ((ht htab a hbase).const_add (x a i - y a i)).deriv
  let v : Fin n → ℝ → ℝ := fun i t => g i t * d i t + d i t * g i t
  have hv (i : Fin n) : IntervalIntegrable (v i) volume a b :=
    ((hg i).mul_continuousOn (hd i).continuousOn).add
      ((hg i).continuousOn_mul (hd i).continuousOn)
  have hFTC (i : Fin n) : (∫ t in a..b, v i t) = d i b ^ 2 - d i a ^ 2 := by
    rw [pow_two, pow_two, ← (hd i).integral_deriv_mul_eq_sub (hd i)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderiv i] with t ht htab
    dsimp [v]
    rw [ht (uIoc_subset_uIcc htab)]
  have hn : (∫ t in a..b, ∑ i, v i t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab]
    apply integral_nonpos_of_ae
    filter_upwards [hstrict, ae_restrict_mem measurableSet_Ioc] with t ht htab
    have hnegative := glLogParticleDrift_dissipative θ (x t) (y t) ht.1 ht.2
    have hvsum : (∑ i, v i t) =
        2 * ∑ i, (x t i - y t i) * (glLogParticleDrift θ (x t) i -
          glLogParticleDrift θ (y t) i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [v, g]
      rw [hpath i t (Ioc_subset_Icc_self htab)]
      ring
    rw [hvsum]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hnegative
  rw [intervalIntegral.integral_finsetSum (fun i _ => hv i)] at hn
  simp only [hFTC, Finset.sum_sub_distrib,
    hpath _ _ (right_mem_Icc.mpr hab), hpath _ _ (left_mem_Icc.mpr hab)] at hn
  exact sub_nonpos.mp hn

end GLNSpde
