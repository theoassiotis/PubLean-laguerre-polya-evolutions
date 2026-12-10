module

public import GLNSpde.Finite.LogParticleContraction

/-! Exact deterministic prefix uniqueness interface for the logarithmic
comparison step after the source edge time and exponential normalization.
The common additive driver cancels; no stochastic uniqueness premise is
postulated. -/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators

namespace GLNSpde

/-- Two strict log paths with the same initial row and the same additive
driver agree throughout their common finite prefix. This is the explicit
local-uniqueness adapter for comparing a localized matrix spectrum with the
known global strict canonical particle realization after applying log Itô. -/
theorem spectralChart_log_prefix_unique {n : ℕ} (θ : ℝ)
    (x y noise : ℝ → Fin n → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hxi : ∀ t ∈ Icc 0 T, ∀ i, IntervalIntegrable (fun r => glLogParticleDrift θ (x r) i) volume 0 t)
    (hyi : ∀ t ∈ Icc 0 T, ∀ i, IntervalIntegrable (fun r => glLogParticleDrift θ (y r) i) volume 0 t)
    (hx : ∀ t ∈ Icc 0 T, ∀ i, x t i = x 0 i + noise t i +
      ∫ r in (0:ℝ)..t, glLogParticleDrift θ (x r) i)
    (hy : ∀ t ∈ Icc 0 T, ∀ i, y t i = y 0 i + noise t i +
      ∫ r in (0:ℝ)..t, glLogParticleDrift θ (y r) i)
    (hstrict : ∀ t ∈ Icc 0 T, StrictMono (x t) ∧ StrictMono (y t)) (hzero : x 0 = y 0) :
    ∀ t ∈ Icc 0 T, x t = y t := by
  intro t ht
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hc := glLogParticle_contraction θ x y noise ht.1 (hxi t ht) (hyi t ht)
    (fun r hr => hx r (hsub hr)) (fun r hr => hy r (hsub hr))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hstrict r ⟨hr.1.le,hr.2.trans ht.2⟩)
  have hz : (∑ i, (x t i-y t i)^2) ≤ 0 := by simpa only [hzero,sub_self,zero_pow two_ne_zero,Finset.sum_const_zero] using hc
  funext i
  have hi : (x t i-y t i)^2 ≤ ∑ j, (x t j-y t j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x t j-y t j)) (Finset.mem_univ i)
  exact sub_eq_zero.mp (by nlinarith [sq_nonneg (x t i-y t i)])

end GLNSpde
