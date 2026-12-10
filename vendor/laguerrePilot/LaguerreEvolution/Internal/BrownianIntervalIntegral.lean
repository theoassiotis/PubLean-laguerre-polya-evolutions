module

public import LaguerreEvolution.Internal.PredictableBrownianStep
import Mathlib.Tactic

/-! The elementary Itô integral of ξ 1_(a,b], at every nonnegative time.
The Brownian driver is given; coefficients are left-end measurable and L². -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace LaguerreGeneral.Internal

noncomputable def brownianIntervalIntegral {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (a b : ℝ≥0) (ξ : Ω → ℝ) (r : ℝ≥0) : Ω → ℝ :=
  fun ω => ξ ω * (B (min r b) ω - B (min r a) ω)

lemma brownianIntervalIntegral_split {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (a b c : ℝ≥0) (ξ : Ω → ℝ) (r : ℝ≥0) :
    brownianIntervalIntegral B a b ξ r =
      brownianIntervalIntegral B a c ξ r + brownianIntervalIntegral B c b ξ r := by
  funext ω
  simp only [brownianIntervalIntegral, Pi.add_apply]
  ring

lemma brownianIntervalIntegral_of_le_start {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (a b : ℝ≥0) (hab : a ≤ b) (ξ : Ω → ℝ) (r : ℝ≥0) (hr : r ≤ a) :
    brownianIntervalIntegral B a b ξ r = 0 := by
  funext ω
  simp only [brownianIntervalIntegral, min_eq_left hr, min_eq_left (hr.trans hab), sub_self, mul_zero, Pi.zero_apply]

set_option backward.isDefEq.respectTransparency false in
lemma brownianIntervalIntegral_of_start_le {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (a b : ℝ≥0) (ξ : Ω → ℝ) (r : ℝ≥0) (hr : a ≤ r) :
    brownianIntervalIntegral B a b ξ r = (fun ω => ξ ω * (B (min r b) ω - B a ω)) := by
  funext ω
  change ξ ω * (B (min r b) ω - B (min r a) ω) = ξ ω * (B (min r b) ω - B a ω)
  rw [min_eq_right hr]

lemma brownianIntervalIntegral_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (B : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (a b : ℝ≥0) (hab : a ≤ b) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ a] ξ) :
    StronglyAdapted ℱ (brownianIntervalIntegral B a b ξ) := by
  intro r
  by_cases hr : a ≤ r
  · rw [brownianIntervalIntegral_of_start_le B a b ξ r hr]
    exact (hξ.mono (ℱ.mono hr)).mul
      (((hBadp (min r b)).mono (ℱ.mono (min_le_left r b))).sub
        ((hBadp a).mono (ℱ.mono hr)))
  · rw [brownianIntervalIntegral_of_le_start B a b hab ξ r (le_of_not_ge hr)]
    exact stronglyMeasurable_zero

lemma brownianIntervalIntegral_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (a b : ℝ≥0) (hab : a ≤ b) (ξ : Ω → ℝ)
    (hξ : StronglyMeasurable[ℱ a] ξ) (hξ2 : MemLp ξ 2 P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (r : ℝ≥0) : MemLp (brownianIntervalIntegral B a b ξ r) 2 P := by
  by_cases hr : a ≤ r
  · rw [brownianIntervalIntegral_of_start_le B a b ξ r hr]
    exact predictable_brownian_step_memLp_two hB ℱ a (min r b) ξ hξ hξ2
      (hind a (min r b) (le_min hr hab))
  · rw [brownianIntervalIntegral_of_le_start B a b hab ξ r (le_of_not_ge hr)]
    exact MemLp.zero

set_option backward.isDefEq.respectTransparency false in
lemma brownianIntervalIntegral_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (a b : ℝ≥0) (hab : a ≤ b) (ξ : Ω → ℝ)
    (hξ : StronglyMeasurable[ℱ a] ξ) (hξ2 : MemLp ξ 2 P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :
    Martingale (brownianIntervalIntegral B a b ξ) ℱ P := by
  have hadp := brownianIntervalIntegral_stronglyAdapted B ℱ hBadp a b hab ξ hξ
  have hint (r) := (brownianIntervalIntegral_memLp_two hB ℱ a b hab ξ hξ hξ2 hind r).integrable (by norm_num)
  refine ⟨hadp, ?_⟩
  intro s t hst
  by_cases hbs : b ≤ s
  · have heq : brownianIntervalIntegral B a b ξ t = brownianIntervalIntegral B a b ξ s := by
      funext ω
      simp only [brownianIntervalIntegral, min_eq_right hbs, min_eq_right (hbs.trans hst),
        min_eq_right (hab.trans hbs), min_eq_right ((hab.trans hbs).trans hst)]
    rw [heq, condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)]
  · have hsb : s ≤ b := le_of_not_ge hbs
    by_cases has : a ≤ s
    · have hat : a ≤ t := has.trans hst
      have hd : brownianIntervalIntegral B a b ξ t - brownianIntervalIntegral B a b ξ s =
          (fun ω => ξ ω * (B (min t b) ω - B s ω)) := by
        funext ω
        simp only [Pi.sub_apply, brownianIntervalIntegral, min_eq_right hat, min_eq_right has, min_eq_left hsb]
        ring
      have hz := predictable_brownian_step_condExp_zero hB ℱ hBadp s (min t b) ξ
        (hξ.mono (ℱ.mono has)) hξ2 (hind s (min t b) (le_min hst hsb))
      have hc := condExp_sub (hint t) (hint s) (ℱ s)
      rw [hd] at hc
      rw [condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)] at hc
      filter_upwards [hc, hz] with ω hcω hzω
      exact sub_eq_zero.mp (hcω.symm.trans hzω)
    · have hsa : s ≤ a := le_of_not_ge has
      rw [brownianIntervalIntegral_of_le_start B a b hab ξ s hsa]
      by_cases hat : a ≤ t
      · have hz := predictable_brownian_step_condExp_zero hB ℱ hBadp a (min t b) ξ hξ hξ2
          (hind a (min t b) (le_min hat hab))
        rw [← brownianIntervalIntegral_of_start_le B a b ξ t hat] at hz
        calc
          P[brownianIntervalIntegral B a b ξ t | ℱ s] =ᵐ[P]
              P[P[brownianIntervalIntegral B a b ξ t | ℱ a] | ℱ s] :=
            (ℱ.condExp_condExp _ hsa).symm
          _ =ᵐ[P] 0 := (condExp_congr_ae hz).trans (by rw [condExp_zero])
      · rw [brownianIntervalIntegral_of_le_start B a b hab ξ t (le_of_not_ge hat), condExp_zero]

lemma brownianIntervalIntegral_continuous_paths {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (a b : ℝ≥0) (ξ : Ω → ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun r => brownianIntervalIntegral B a b ξ r ω) := by
  filter_upwards [hB.cont] with ω hω
  exact continuous_const.mul ((hω.comp (continuous_id.min continuous_const)).sub
    (hω.comp (continuous_id.min continuous_const)))

end LaguerreGeneral.Internal
