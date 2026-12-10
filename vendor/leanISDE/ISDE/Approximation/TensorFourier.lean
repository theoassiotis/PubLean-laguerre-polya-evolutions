import ISDE.Approximation.SplineFourier
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Uniform Fourier testing of the products in Proposition 2.43 of
arXiv:2408.00717v2. The one-variable estimates are used on the integrable
sections of the Fourier test, and the remaining variables are integrated
using dominated convergence. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace ISDE.Approximation

private theorem integrable_mul_separated {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    {μ : Measure V} {ν : Measure W} [SFinite μ] [SFinite ν]
    {f : V → ℂ} {a : W → ℂ} (hf : Measurable f) (ha : Measurable a)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (hA : ∀ y, ‖a y‖ ≤ 1) {g : V × W → ℂ} (hg : Integrable g (μ.prod ν)) :
    Integrable (fun p => (f p.1 * a p.2) * g p) (μ.prod ν) := by
  refine hg.bdd_mul (c := M) ((hf.comp measurable_fst).mul
    (ha.comp measurable_snd)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun p => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hA p.2)).trans (hM p.1)

private theorem tendsto_integral_mul_separated_of_tests {V W : Type*}
    [MeasurableSpace V] [MeasurableSpace W]
    {μ : Measure V} {ν : Measure W} [SFinite μ] [SFinite ν]
    {f : ℕ → V → ℂ} {a : ℕ → W → ℂ}
    (hf : ∀ n, Measurable (f n)) (ha : ∀ n, Measurable (a n))
    {M : ℝ} (hM : ∀ n x, ‖f n x‖ ≤ M) (hA : ∀ n y, ‖a n y‖ ≤ 1)
    (hlim : ∀ g : V → ℂ, Integrable g μ →
      Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 0))
    {g : V × W → ℂ} (hg : Integrable g (μ.prod ν)) :
    Tendsto (fun n => ∫ p, (f n p.1 * a n p.2) * g p ∂μ.prod ν) atTop (𝓝 0) := by
  let J (n : ℕ) (y : W) : ℂ := ∫ x, f n x * g (x, y) ∂μ
  have hJ (n : ℕ) : Integrable (J n) ν := by
    have hi : Integrable (fun p : V × W => f n p.1 * g p) (μ.prod ν) :=
      hg.bdd_mul (hf n |>.comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun p => hM n p.1)
    exact hi.integral_prod_right
  have htests : ∀ᵐ y ∂ν, Tendsto (fun n => a n y * J n y) atTop (𝓝 0) := by
    filter_upwards [hg.prod_left_ae] with y hy
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := tendsto_zero_iff_norm_tendsto_zero.mp (hlim _ hy)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hA n y)) ht
  have hdom (n : ℕ) : ∀ᵐ y ∂ν, ‖a n y * J n y‖ ≤ M * ∫ x, ‖g (x, y)‖ ∂μ := by
    filter_upwards [hg.prod_left_ae] with y hy
    have hprod := hy.bdd_mul (hf n).aestronglyMeasurable (Eventually.of_forall (hM n))
    calc
      _ ≤ ‖J n y‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hA n y)
      _ ≤ ∫ x, ‖f n x * g (x, y)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, M * ‖g (x, y)‖ ∂μ :=
        integral_mono hprod.norm (hy.norm.const_mul M) fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hM n x) (norm_nonneg _)
      _ = _ := integral_const_mul _ _
  have h :=
    tendsto_integral_of_dominated_convergence (fun y => M * ∫ x, ‖g (x, y)‖ ∂μ)
      (F := fun n y => a n y * J n y) (f := fun _ => (0 : ℂ))
      (fun n => (ha n).aestronglyMeasurable.mul (hJ n).aestronglyMeasurable)
      (hg.integral_norm_prod_right.const_mul M) hdom htests
  rw [integral_zero] at h
  refine h.congr fun n => ?_
  rw [integral_prod_symm _ (integrable_mul_separated (hf n) (ha n) (hM n) (hA n) hg)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [J, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ac_rfl

private theorem tendsto_integral_sub_of_pair_tests {V W : Type*}
    [MeasurableSpace V] [MeasurableSpace W]
    {μ : Measure V} {ν : Measure W} [SFinite μ] [SFinite ν]
    {f f' : ℕ → V → ℂ} {a a' : ℕ → W → ℂ}
    (hf : ∀ n, Measurable (f n)) (hf' : ∀ n, Measurable (f' n))
    (ha : ∀ n, Measurable (a n)) (ha' : ∀ n, Measurable (a' n))
    (hF : ∀ n x, ‖f n x‖ ≤ 1) (hF' : ∀ n x, ‖f' n x‖ ≤ 1)
    (hA : ∀ n y, ‖a n y‖ ≤ 1) (hA' : ∀ n y, ‖a' n y‖ ≤ 1)
    (h₁ : ∀ g : V → ℂ, Integrable g μ →
      Tendsto (fun n => ∫ x, (f n x - f' n x) * g x ∂μ) atTop (𝓝 0))
    (h₂ : ∀ g : W → ℂ, Integrable g ν →
      Tendsto (fun n => ∫ y, (a n y - a' n y) * g y ∂ν) atTop (𝓝 0))
    {g : V × W → ℂ} (hg : Integrable g (μ.prod ν)) :
    Tendsto (fun n => ∫ p, (f n p.1 * a n p.2 - f' n p.1 * a' n p.2) * g p ∂μ.prod ν)
      atTop (𝓝 0) := by
  have hfD (n) : Measurable (fun x => f n x - f' n x) := (hf n).sub (hf' n)
  have haD (n) : Measurable (fun y => a n y - a' n y) := (ha n).sub (ha' n)
  have hFD (n x) : ‖f n x - f' n x‖ ≤ (2 : ℝ) :=
    (norm_sub_le _ _).trans (by linarith [hF n x, hF' n x])
  have hAD (n y) : ‖a n y - a' n y‖ ≤ (2 : ℝ) :=
    (norm_sub_le _ _).trans (by linarith [hA n y, hA' n y])
  have hleft := tendsto_integral_mul_separated_of_tests hfD ha hFD hA h₁ hg
  have hright := tendsto_integral_mul_separated_of_tests haD hf' hAD hF' h₂ hg.swap
  have h := hleft.add hright
  rw [add_zero] at h
  refine h.congr fun n => ?_
  have hR : Integrable (fun p : W × V => ((a n p.1 - a' n p.1) * f' n p.2) * g (p.2, p.1))
      (ν.prod μ) := integrable_mul_separated (haD n) (hf' n) (hAD n) (hF' n) hg.swap
  have hR' : Integrable (fun p : V × W => ((a n p.2 - a' n p.2) * f' n p.1) * g p)
      (μ.prod ν) := hR.swap
  have hswap :
      (∫ p : W × V, ((a n p.1 - a' n p.1) * f' n p.2) * (g ∘ Prod.swap) p ∂ν.prod μ) =
        ∫ p : V × W, ((a n p.2 - a' n p.2) * f' n p.1) * g p ∂μ.prod ν :=
    integral_prod_swap (μ := μ) (ν := ν)
      (fun p => ((a n p.2 - a' n p.2) * f' n p.1) * g p)
  rw [hswap,
    ← integral_add (integrable_mul_separated (hfD n) (ha n) (hFD n) (hA n) hg) hR']
  apply integral_congr_ae
  filter_upwards with p
  ring

private theorem integrable_comp_measurableEquiv {V W E : Type*}
    [MeasurableSpace V] [MeasurableSpace W] [NormedAddCommGroup E]
    {μ : Measure V} {ν : Measure W} (e : V ≃ᵐ W) (h : MeasurePreserving e μ ν)
    {g : W → E} (hg : Integrable g ν) :
    Integrable (g ∘ e) μ :=
  (h.integrable_comp_emb e.measurableEmbedding).mpr hg

/-- A product of bounded factors preserves tested convergence of their
differences. The test is integrable on the product frequency space. -/
theorem tendsto_integral_sub_scalarProducts {K : ℕ}
    {f f' : ℕ → Fin K → ℝ → ℂ}
    (hf : ∀ n i, Measurable (f n i)) (hf' : ∀ n i, Measurable (f' n i))
    (hF : ∀ n i z, ‖f n i z‖ ≤ 1) (hF' : ∀ n i z, ‖f' n i z‖ ≤ 1)
    (h : ∀ i (g : ℝ → ℂ), Integrable g →
      Tendsto (fun n => ∫ z, (f n i z - f' n i z) * g z) atTop (𝓝 0))
    {g : (Fin K → ℝ) → ℂ} (hg : Integrable g) :
    Tendsto (fun n => ∫ z, ((∏ i, f n i (z i)) - (∏ i, f' n i (z i))) * g z)
      atTop (𝓝 0) := by
  induction K with
  | zero => simp
  | succ K ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) 0
    have he (p : ℝ × (Fin K → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hm : MeasurePreserving e.symm (volume.prod volume) volume := by
      simpa only [← volume_pi] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) => (volume : Measure ℝ)) 0).symm
    have hgi := integrable_comp_measurableEquiv e.symm hm hg
    let a (n : ℕ) (z : Fin K → ℝ) := ∏ i, f n i.succ (z i)
    let a' (n : ℕ) (z : Fin K → ℝ) := ∏ i, f' n i.succ (z i)
    have hA (n) : Measurable (a n) :=
      Finset.measurable_fun_prod _ fun i _ => (hf n i.succ).comp (measurable_pi_apply i)
    have hA' (n) : Measurable (a' n) :=
      Finset.measurable_fun_prod _ fun i _ => (hf' n i.succ).comp (measurable_pi_apply i)
    have hAn (n z) : ‖a n z‖ ≤ 1 := by
      dsimp only [a]
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hF n i.succ (z i))
    have hAn' (n z) : ‖a' n z‖ ≤ 1 := by
      dsimp only [a']
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hF' n i.succ (z i))
    have htail (φ : (Fin K → ℝ) → ℂ) (hφ : Integrable φ) :
        Tendsto (fun n => ∫ z, (a n z - a' n z) * φ z) atTop (𝓝 0) :=
      ih (fun n i => hf n i.succ) (fun n i => hf' n i.succ)
        (fun n i => hF n i.succ) (fun n i => hF' n i.succ)
        (fun i => h i.succ) hφ
    have hl := tendsto_integral_sub_of_pair_tests
      (fun n => hf n 0) (fun n => hf' n 0) hA hA' (fun n => hF n 0) (fun n => hF' n 0)
      hAn hAn' (h 0) htail hgi
    refine hl.congr fun n => ?_
    rw [← hm.integral_comp']
    apply integral_congr_ae
    filter_upwards with p
    simp only [Function.comp_apply, he, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, a, a']

/-- The ratio of the prefix rank to the full rank in Proposition 2.43. -/
noncomputable def splineRankRatio {K : ℕ} (n : ℕ) (i : Fin K) : ℝ :=
  (n + i.val + 1 : ℝ) / (n + K : ℝ)

theorem tendsto_splineRankRatio {K : ℕ} (i : Fin K) :
    Tendsto (fun n => splineRankRatio n i) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ((n + K : ℝ))⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    change (n : ℝ) ≤ n + (K : ℝ)
    exact le_add_of_nonneg_right (Nat.cast_nonneg K)
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have ht := hconst.sub (h.const_mul ((K : ℝ) - (i.val : ℝ) - 1))
  rw [mul_zero, sub_zero] at ht
  refine ht.congr fun n => ?_
  have hi : 0 < K := Nat.zero_lt_of_lt i.isLt
  have hne : (n + K : ℝ) ≠ 0 := by positivity
  unfold splineRankRatio
  field_simp
  ring

private theorem measurable_frequency_splineFourierFactor (N : ℕ) (w : ℝ) :
    Measurable (fun z => splineFourierFactor N z w) := by
  unfold splineFourierFactor
  fun_prop

/-- The inner product integral in Proposition 2.43 tends to zero
uniformly over all the spline variables, for every integrable Fourier test. -/
theorem eventually_uniform_tensor_splineFourier_dilation {K : ℕ} (e : Equiv.Perm (Fin K))
    {g : (Fin K → ℝ) → ℂ} (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : Fin K → ℝ,
      ‖∫ z, ((∏ i, splineFourierFactor (n + (e i).val + 1) (z i) (w i)) -
        (∏ i, splineFourierFactor (n + (e i).val + 1) (z i) (splineRankRatio n (e i) * w i))) * g z‖ < ε := by
  by_contra h
  let E (n : ℕ) (w : Fin K → ℝ) : ℂ :=
    ∫ z, ((∏ i, splineFourierFactor (n + (e i).val + 1) (z i) (w i)) -
        (∏ i, splineFourierFactor (n + (e i).val + 1) (z i) (splineRankRatio n (e i) * w i))) * g z
  have hfreq : ∃ᶠ n in atTop, ¬ ∀ w, ‖E n w‖ < ε := not_eventually.mp h
  have hbad (j : ℕ) : ∃ n ≥ j, ∃ w, ε ≤ ‖E n w‖ := by
    obtain ⟨n, hj, hn⟩ := frequently_atTop.mp hfreq j
    push Not at hn
    exact ⟨n, hj, hn⟩
  choose N hN W hW using hbad
  have htop : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  let f (n : ℕ) (i : Fin K) (z : ℝ) := splineFourierFactor (N n + (e i).val + 1) z (W n i)
  let f' (n : ℕ) (i : Fin K) (z : ℝ) :=
    splineFourierFactor (N n + (e i).val + 1) z (splineRankRatio (N n) (e i) * W n i)
  have htest (i : Fin K) (φ : ℝ → ℂ) (hφ : Integrable φ) :
      Tendsto (fun n => ∫ z, (f n i z - f' n i z) * φ z) atTop (𝓝 0) := by
    have hr : Tendsto (fun n => N n + (e i).val + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => show N n ≤ N n + (e i).val + 1 by omega) htop
    have ha := (tendsto_splineRankRatio (e i)).comp htop
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [eventually_uniform_splineFourier_dilation hr ha hφ hδ] with n hn
    simpa only [dist_zero_right, f, f', Function.comp_apply] using hn (W n i)
  have hlim := tendsto_integral_sub_scalarProducts (f := f) (f' := f')
    (fun _ _ => measurable_frequency_splineFourierFactor _ _)
    (fun _ _ => measurable_frequency_splineFourierFactor _ _)
    (fun _ _ _ => norm_splineFourierFactor_le_one _ _ _)
    (fun _ _ _ => norm_splineFourierFactor_le_one _ _ _) htest hg
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  exact (not_lt_of_ge (hW j)) (by simpa only [dist_zero_right, f, f', E] using hj)

end ISDE.Approximation
