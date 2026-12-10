module

public import OrbitalBeta.Boundary.TailExtremality
public import OrbitalBeta.Foundations.ReverseConditionalL2
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-! L2 conditional limits under extremal coherent laws. Tail triviality identifies
all real square-integrable reverse conditional limits with the unconditional mean.
Only an almost-everywhere convergent subsequence is asserted. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace OrbitalBeta
open Draft Foundations

theorem tailSigma_antitone : Antitone tailSigma := by
  intro i j hij
  apply iSup_le
  intro k
  exact le_iSup_of_le ⟨k.val, hij.trans k.property⟩ le_rfl

theorem extremal_tailMeasurable_ae_constant {K : Links} {M : Law}
    (hM : Extremal K M) {g : Array → ℝ}
    (hg : @Measurable Array ℝ arrayTailSigma inferInstance g) :
    ∃ c : ℝ, ∀ᵐ a ∂(M : Measure Array), g a = c := by
  have hgstd : Measurable g := hg.mono arrayTailSigma_le_array le_rfl
  let ν := Measure.map g (M : Measure Array)
  let : IsZeroOneMeasure ν := ⟨by
    intro S hS
    change (Measure.map g (M : Measure Array)) S = 0 ∨
      (Measure.map g (M : Measure Array)) S = 1
    rw [Measure.map_apply hgstd hS]
    exact extremal_tail_zero_one hM (hg hS)⟩
  obtain ⟨c, hc⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := ν)
  change Measure.map g (M : Measure Array) = Measure.dirac c at hc
  refine ⟨c, ?_⟩
  have h : ∀ᵐ z ∂Measure.map g (M : Measure Array), z = c := by
    rw [hc]
    exact ae_eq_dirac id
  exact ae_of_ae_map hgstd.aemeasurable h

theorem continuous_integral_L2_real {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    Continuous (fun f : Lp ℝ 2 μ => ∫ x, f x ∂μ) := by
  have h : Continuous (fun f : Lp ℝ 2 μ =>
      inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ)) f) :=
    continuous_const.inner continuous_id
  simpa only [L2.inner_indicatorConstLp_one, setIntegral_univ] using h

theorem extremal_condExp_tail_L2_limit {K : Links} {M : Law}
    (hM : Extremal K M) {X : Array → ℝ} (hX : MemLp X 2 (M : Measure Array)) :
    Tendsto (fun n => (hX.condExp (m := tailSigma n)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp ((M : Measure Array)[X | tailSigma n]))
      atTop (𝓝 ((memLp_const (∫ a, X a ∂(M : Measure Array))).toLp
        (fun _ : Array => ∫ a, X a ∂(M : Measure Array)))) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ a ∂(M : Measure Array),
      Tendsto (fun j => (M : Measure Array)[X | tailSigma (φ j)] a) atTop
        (𝓝 (∫ a, X a ∂(M : Measure Array))) := by
  obtain ⟨g, hg, hgmeas, hlim, φ, hφ, hAE⟩ :=
    condExp_exists_tail_measurable_L2_limit (M : Measure Array) tailSigma
      tailSigma_le_array tailSigma_antitone hX
  obtain ⟨c, hc⟩ := extremal_tailMeasurable_ae_constant hM hgmeas
  have hintlim : Tendsto (fun n => ∫ a, (M : Measure Array)[X | tailSigma n] a
      ∂(M : Measure Array)) atTop (𝓝 (∫ a, g a ∂(M : Measure Array))) := by
    have h := (continuous_integral_L2_real (M : Measure Array)).tendsto
      (hg.toLp g) |>.comp hlim
    have heq (n : ℕ) : (∫ a, ((hX.condExp (m := tailSigma n)
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
          ((M : Measure Array)[X | tailSigma n])) a ∂(M : Measure Array)) =
        ∫ a, (M : Measure Array)[X | tailSigma n] a ∂(M : Measure Array) :=
      integral_congr_ae (MemLp.coeFn_toLp _)
    simpa only [Function.comp_def, heq, integral_congr_ae hg.coeFn_toLp] using h
  have hmean : c = ∫ a, X a ∂(M : Measure Array) := by
    have hvalue : ∫ a, g a ∂(M : Measure Array) = c := by
      rw [integral_congr_ae hc]
      simp
    have hpres (n : ℕ) : (∫ a, (M : Measure Array)[X | tailSigma n] a
        ∂(M : Measure Array)) = ∫ a, X a ∂(M : Measure Array) :=
      integral_condExp (tailSigma_le_array n)
    have h := tendsto_nhds_unique hintlim (by
      simpa only [hpres] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => ∫ a, X a ∂(M : Measure Array)) atTop
          (𝓝 (∫ a, X a ∂(M : Measure Array)))))
    exact hvalue.symm.trans h
  have hgmean : g =ᵐ[(M : Measure Array)] (fun _ => ∫ a, X a ∂(M : Measure Array)) := by
    filter_upwards [hc] with a ha
    exact ha.trans hmean
  have hclass : hg.toLp g = (memLp_const (∫ a, X a ∂(M : Measure Array))).toLp
      (fun _ : Array => ∫ a, X a ∂(M : Measure Array)) :=
    MemLp.toLp_congr hg _ hgmean
  refine ⟨by simpa only [hclass] using hlim, φ, hφ, ?_⟩
  filter_upwards [hAE, hgmean] with a ha hga
  simpa only [hga] using ha

end OrbitalBeta
