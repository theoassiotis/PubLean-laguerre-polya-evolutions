module

public import OrbitalBeta.Foundations.ReverseConditionalAE

/-! Reverse conditional expectations converge to the conditional expectation on
the raw intersection sigma algebra. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace OrbitalBeta.Foundations

/-- The tail-measurable L2 limit is the conditional expectation on the actual
intersection of the sigma algebras. -/
theorem ae_eq_condExp_iInf_of_tendsto_L2 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω))
    {X g : Ω → ℝ} (hX : MemLp X 2 μ) (hg : MemLp g 2 μ)
    (hgmeas : @Measurable Ω ℝ (⨅ n, m n) inferInstance g)
    (hlim : Tendsto (fun n => (hX.condExp (m := m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
      (μ[X | m n])) atTop (𝓝 (hg.toLp g))) :
    g =ᵐ[μ] μ[X | ⨅ n, m n] := by
  have htail : (⨅ n, m n) ≤ (inferInstance : MeasurableSpace Ω) :=
    (iInf_le m 0).trans (hm 0)
  have hXi : Integrable X μ := hX.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hgi : Integrable g μ := hg.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  apply ae_eq_condExp_of_forall_setIntegral_eq htail hXi
    (fun s _ _ => hgi.integrableOn) ?_ hgmeas.stronglyMeasurable.aestronglyMeasurable
  intro s hs hμs
  have hs0 : MeasurableSet s := htail s hs
  let I : Lp ℝ 2 μ := indicatorConstLp 2 hs0 hμs.ne (1 : ℝ)
  have hc : Continuous (fun Y : Lp ℝ 2 μ => inner ℝ I Y) := continuous_const.inner continuous_id
  have hi (n : ℕ) : inner ℝ I
      ((hX.condExp (m := m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp (μ[X | m n])) =
      ∫ ω in s, X ω ∂μ := by
    rw [show I = indicatorConstLp 2 hs0 hμs.ne (1 : ℝ) from rfl,
      L2.inner_indicatorConstLp_one]
    rw [setIntegral_congr_ae hs0 ((MemLp.coeFn_toLp _).mono fun ω hω _ => hω)]
    exact setIntegral_condExp (hm n) hXi ((iInf_le m n) s hs)
  have hval := tendsto_nhds_unique (hc.continuousAt.tendsto.comp hlim)
    (show Tendsto (fun n => inner ℝ I
      ((hX.condExp (m := m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp (μ[X | m n])))
      atTop (𝓝 (∫ ω in s, X ω ∂μ)) by simpa only [hi] using tendsto_const_nhds)
  rw [show I = indicatorConstLp 2 hs0 hμs.ne (1 : ℝ) from rfl,
    L2.inner_indicatorConstLp_one] at hval
  rwa [setIntegral_congr_ae hs0 ((MemLp.coeFn_toLp _).mono fun ω hω _ => hω)] at hval

/-- L2 convergence to the conditional expectation on the raw intersection. -/
theorem tendsto_condExp_iInf_L2 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Tendsto (fun n => (hX.condExp (m := m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
      (μ[X | m n])) atTop
      (𝓝 ((hX.condExp (m := ⨅ n, m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
        (μ[X | ⨅ n, m n]))) := by
  obtain ⟨g, hg, hgmeas, hlim, _⟩ := condExp_exists_tail_measurable_L2_limit μ m hm hanti hX
  have heq := ae_eq_condExp_iInf_of_tendsto_L2 μ m hm hX hg hgmeas hlim
  have hclass : hg.toLp g =
      (hX.condExp (m := ⨅ n, m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
        (μ[X | ⨅ n, m n]) := by
    apply Lp.ext
    exact hg.coeFn_toLp.trans (heq.trans (MemLp.coeFn_toLp _).symm)
  simpa only [hclass] using hlim

/-- Full almost-everywhere reverse conditional convergence for finite measures,
with the limit equal to the raw-intersection conditional expectation. -/
theorem ae_tendsto_condExp_iInf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[X | m n] ω) atTop (𝓝 (μ[X | ⨅ n, m n] ω)) := by
  let g : Ω → ℝ := μ[X | ⨅ n, m n]
  have hg : MemLp g 2 μ := hX.condExp (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hgmeas : @Measurable Ω ℝ (⨅ n, m n) inferInstance g :=
    stronglyMeasurable_condExp.measurable
  have hlim : Tendsto (fun n => eLpNorm (μ[X | m n] - g) 2 μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => μ[X | m n])
      (fun n => hX.condExp (m := m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)) g hg).mp
      (tendsto_condExp_iInf_L2 μ m hm hanti hX)
  have heq (n : ℕ) : μ[X-g | m n] =ᵐ[μ] μ[X | m n] - g := by
    have h := condExp_sub (hX.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      (hg.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) (m n)
    rw [condExp_of_stronglyMeasurable (hm n)
      ((hgmeas.mono (iInf_le m n) le_rfl).stronglyMeasurable)
      (hg.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))] at h
    exact h
  have hlim' : Tendsto (fun n => eLpNorm (μ[X | m n] - g) 2 μ *
      μ Set.univ ^ (1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hlim
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)))
  have hzero : Tendsto (fun n => ENNReal.ofReal (∫ ω, |μ[X-g | m n] ω| ∂μ))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
      (fun _ => zero_le) (fun n => ?_)
    have hint : Integrable (μ[X-g | m n]) μ := integrable_condExp
    have hnorm : ENNReal.ofReal (∫ ω, |μ[X-g | m n] ω| ∂μ) =
        eLpNorm (μ[X-g | m n]) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable]
      simpa only [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_enorm hint
    rw [hnorm, ← eLpNorm_congr_ae (heq n)]
    have hbound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hint.aestronglyMeasurable
    norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one] at hbound
    exact hbound
  have hAE := ae_tendsto_condExp_zero_of_tendsto_integral_abs μ m hm hanti (X-g) hzero
  have hall : ∀ᵐ ω ∂μ, ∀ n, μ[X-g | m n] ω = μ[X | m n] ω - g ω :=
    ae_all_iff.mpr heq
  filter_upwards [hAE, hall] with ω hω hωeq
  have h := hω.add_const (g ω)
  simpa only [hωeq, sub_add_cancel, zero_add] using h

end OrbitalBeta.Foundations
