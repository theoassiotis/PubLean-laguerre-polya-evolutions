import Mathlib.Probability.Moments.ComplexMGF

/-! A one-sided local moment-generating identity determines the law when
both transforms are analytic on a strip about the imaginary axis. -/

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace ISDE

theorem map_eq_of_mgf_eq_on_positive_interval {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {X : A → ℝ} {Y : B → ℝ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y ν) {r : ℝ} (hr : 0 < r)
    (hXi : Ioo (-r) r ⊆ integrableExpSet X μ)
    (hYi : Ioo (-r) r ⊆ integrableExpSet Y ν)
    (hEq : EqOn (mgf X μ) (mgf Y ν) (Ioo 0 r)) :
    μ.map X = ν.map Y := by
  let D : Set ℂ := {z | z.re ∈ Ioo (-r) r}
  have hD : IsPreconnected D := (convex_Ioo (-r) r).linear_preimage Complex.reLm |>.isPreconnected
  have hp : IsOpen (Ioo (-r) r) := isOpen_Ioo
  have hXa : AnalyticOnNhd ℂ (complexMGF X μ) D :=
    analyticOnNhd_complexMGF.mono fun z hz => interior_maximal hXi hp hz
  have hYa : AnalyticOnNhd ℂ (complexMGF Y ν) D :=
    analyticOnNhd_complexMGF.mono fun z hz => interior_maximal hYi hp hz
  let t : ℝ := r / 2
  have ht : t ∈ Ioo 0 r := ⟨by dsimp [t]; positivity, by dsimp [t]; linarith⟩
  have htD : (t : ℂ) ∈ D := by
    change (t : ℂ).re ∈ Ioo (-r) r
    simp only [Complex.ofReal_re]
    exact ⟨(neg_lt_zero.mpr hr).trans ht.1, ht.2⟩
  have hFreq : ∃ᶠ x : ℝ in 𝓝[≠] t, complexMGF X μ x = complexMGF Y ν x := by
    have hI : Ioo 0 r ∈ 𝓝[≠] t := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)
    apply (Eventually.frequently ?_)
    filter_upwards [hI] with x hx
    rw [complexMGF_ofReal, complexMGF_ofReal, hEq hx]
  have hFreqC : ∃ᶠ z : ℂ in 𝓝[≠] (t : ℂ), complexMGF X μ z = complexMGF Y ν z := by
    rw [frequently_iff_seq_forall] at hFreq ⊢
    obtain ⟨u, hu, heu⟩ := hFreq
    refine ⟨fun n => (u n : ℂ), ?_, heu⟩
    rw [tendsto_nhdsWithin_iff] at hu ⊢
    exact ⟨tendsto_ofReal_iff.mpr hu.1, by simpa using hu.2⟩
  have hDC := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hXa hYa hD htD hFreqC
  apply Measure.ext_of_charFun
  funext x
  rw [← complexMGF_mul_I hX, ← complexMGF_mul_I hY]
  apply hDC
  change ((x : ℂ) * I).re ∈ Ioo (-r) r
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero] using
    show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr, hr⟩

end ISDE
