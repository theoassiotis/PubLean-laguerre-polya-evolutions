module

public import OV.Majorant
public import Mathlib.Analysis.Normed.Ring.InfiniteProd

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

noncomputable def quadraticProduct (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∏' i, quadraticFactor (z * (a i : ℂ))

/-- Uniform convergence of genus-two canonical products for coordinate-convergent
families with the ordered square bound. This implements the finite-factor/tail step. -/
theorem quadraticProduct_tendstoUniformlyOn {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hbound : ∀ᶠ n in atTop, ∀ i : ℕ, ((i : ℝ) + 1) * (a n i) ^ 2 ≤ C)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => quadraticProduct (a n)) (quadraticProduct b) atTop K := by
  by_cases hKe : K = ∅
  · simp [hKe, TendstoUniformlyOn]
  have : Nonempty K := by simpa only [Set.nonempty_coe_sort, Set.nonempty_iff_ne_empty] using hKe
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hzR (z : K) : ‖(z : ℂ)‖ ≤ R :=
    (show ‖(z : ℂ)‖ ≤ r by simpa only [Metric.mem_closedBall, dist_zero_right] using hr z.property).trans (le_max_left _ _)
  obtain ⟨u, hu, hmajor⟩ := exists_quadraticFactor_majorant hC hR
  have hu0 (i : ℕ) : 0 ≤ u i := by
    have hh := hmajor i 0 0 (by simpa using hC) (by simpa using hR)
    simpa only [Complex.ofReal_zero, mul_zero, quadraticFactor, zero_pow (by decide : 2 ≠ 0),
      zero_div, add_zero, Complex.exp_zero, sub_zero, mul_one, sub_self, norm_zero] using hh
  have hb (i : ℕ) : ((i : ℝ) + 1) * (b i) ^ 2 ≤ C :=
    le_of_tendsto ((ha i).pow 2 |>.const_mul ((i : ℝ) + 1))
      (hbound.mono fun n hn => hn i)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F (t : ℝ) : C(K, ℂ) := ⟨fun z => quadraticFactor ((z : ℂ) * (t : ℂ)) - 1,
    by exact (quadraticFactor_entire.continuous.comp
      (continuous_subtype_val.mul continuous_const)).sub continuous_const⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry F
    change Continuous (fun p : ℝ × K => quadraticFactor ((p.2 : ℂ) * (p.1 : ℂ)) - 1)
    exact (quadraticFactor_entire.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).mul
        (Complex.continuous_ofReal.comp continuous_fst))).sub continuous_const
  have hn : ∀ᶠ n in atTop, ∀ i, ‖F (a n i)‖ ≤ u i := by
    filter_upwards [hbound] with n hn i
    rw [ContinuousMap.norm_le _ (hu0 i)]
    exact fun z => hmajor i (a n i) z (hn i) (hzR z)
  have hbF (i : ℕ) : ‖F (b i)‖ ≤ u i := by
    rw [ContinuousMap.norm_le _ (hu0 i)]
    exact fun z => hmajor i (b i) z (hb i) (hzR z)
  have hbM : Multipliable (fun i => 1 + F (b i)) :=
    multipliable_one_add_of_summable (hu.of_norm_bounded (by simpa only [norm_norm] using hbF))
  have hM : ∀ᶠ n in atTop, Multipliable (fun i => 1 + F (a n i)) := by
    filter_upwards [hn] with n hn
    exact multipliable_one_add_of_summable (hu.of_norm_bounded (by simpa only [norm_norm] using hn))
  have ht := tendsto_tprod_one_add_of_dominated_convergence hu
    (fun i => hF.continuousAt.tendsto.comp (ha i)) hn
  have htU := ContinuousMap.tendsto_iff_tendstoUniformly.mp ht
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, ← tendstoUniformlyOn_univ]
  apply ((tendstoUniformlyOn_univ.mpr htU).congr ?_).congr_right ?_
  · filter_upwards [hM] with n hn z _
    have he := ContinuousMap.tprod_apply hn z
    trans ∏' i, (1 + F (a n i)) z
    · exact he.symm
    · apply tprod_congr
      intro i
      change 1 + (quadraticFactor ((z : ℂ) * (a n i : ℂ)) - 1) = _
      ring
  · intro z _
    have he := ContinuousMap.tprod_apply hbM z
    trans ∏' i, (1 + F (b i)) z
    · exact he.symm
    · apply tprod_congr
      intro i
      change 1 + (quadraticFactor ((z : ℂ) * (b i : ℂ)) - 1) = _
      ring

end OV
