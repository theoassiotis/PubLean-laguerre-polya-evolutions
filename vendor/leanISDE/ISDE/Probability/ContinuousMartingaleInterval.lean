import ISDE.Probability.ContinuousMartingaleMesh
import LaguerreEvolution.Internal.BrownianIntervalIntegral

/-! Continuous-time predictable steps for general martingale integrators.
The clamping operations are the deterministic part of the Brownian step API. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable (ℱ : Filtration ℝ≥0 mΩ)

/-- Multiply the increment on the interval `(a,b]` by its left-end weight,
using the part of the interval elapsed by the observation time. -/
noncomputable abbrev martingaleIntervalIntegral
    (X : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (ξ : Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  brownianIntervalIntegral X a b ξ

/-- A predictable single-interval process is a martingale whenever its
observations are integrable. No fourth moments or independent increments
are necessary. -/
theorem martingale_martingaleIntervalIntegral [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P)
    (a b : ℝ≥0) (hab : a ≤ b) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ a] ξ)
    (hInt : ∀ r, Integrable (martingaleIntervalIntegral X a b ξ r) P) :
    Martingale (martingaleIntervalIntegral X a b ξ) ℱ P := by
  have hadp := brownianIntervalIntegral_stronglyAdapted X ℱ hX.stronglyAdapted a b hab ξ hξ
  change Martingale (brownianIntervalIntegral X a b ξ) ℱ P
  refine ⟨hadp, ?_⟩
  intro s t hst
  by_cases hbs : b ≤ s
  · have heq : brownianIntervalIntegral X a b ξ t = brownianIntervalIntegral X a b ξ s := by
      funext w
      simp only [brownianIntervalIntegral, min_eq_right hbs, min_eq_right (hbs.trans hst),
        min_eq_right (hab.trans hbs), min_eq_right ((hab.trans hbs).trans hst)]
    rw [heq, condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hInt s)]
  have hsb : s ≤ b := le_of_not_ge hbs
  by_cases has : a ≤ s
  · have hat : a ≤ t := has.trans hst
    have hd : brownianIntervalIntegral X a b ξ t - brownianIntervalIntegral X a b ξ s =
        (fun w => ξ w * (X (min t b) w - X s w)) := by
      funext w
      simp only [Pi.sub_apply, brownianIntervalIntegral, min_eq_right hat, min_eq_right has,
        min_eq_left hsb]
      ring
    have hint : Integrable (fun w => ξ w * (X (min t b) w - X s w)) P :=
      hd ▸ (hInt t).sub (hInt s)
    have hz := martingale_predictable_increment_condExp_zero_of_integrable ℱ X hX
      (le_min hst hsb) ξ (hξ.mono (ℱ.mono has)) hint
    have hc := condExp_sub (hInt t) (hInt s) (ℱ s)
    change P[brownianIntervalIntegral X a b ξ t - brownianIntervalIntegral X a b ξ s | ℱ s]
      =ᵐ[P] P[brownianIntervalIntegral X a b ξ t | ℱ s] -
        P[brownianIntervalIntegral X a b ξ s | ℱ s] at hc
    rw [hd, condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hInt s)] at hc
    filter_upwards [hc, hz] with w hw h0
    exact sub_eq_zero.mp (hw.symm.trans h0)
  have hsa : s ≤ a := le_of_not_ge has
  rw [brownianIntervalIntegral_of_le_start X a b hab ξ s hsa]
  by_cases hat : a ≤ t
  · have hint : Integrable (fun w => ξ w * (X (min t b) w - X a w)) P :=
      (brownianIntervalIntegral_of_start_le X a b ξ t hat) ▸ hInt t
    have hz := martingale_predictable_increment_condExp_zero_of_integrable ℱ X hX
      (le_min hat hab) ξ hξ hint
    rw [← brownianIntervalIntegral_of_start_le X a b ξ t hat] at hz
    calc
      P[brownianIntervalIntegral X a b ξ t | ℱ s] =ᵐ[P]
          P[P[brownianIntervalIntegral X a b ξ t | ℱ a] | ℱ s] :=
        (ℱ.condExp_condExp _ hsa).symm
      _ =ᵐ[P] 0 := (condExp_congr_ae hz).trans (by rw [condExp_zero])
  · rw [brownianIntervalIntegral_of_le_start X a b hab ξ t (le_of_not_ge hat), condExp_zero]

/-- Finite partial-interval sums have continuous paths wherever the driver does. -/
theorem continuous_martingaleIntervalIntegral (X : ℝ≥0 → Ω → ℝ)
    (a b : ℝ≥0) (ξ : Ω → ℝ) (w : Ω) (hc : Continuous (fun r => X r w)) :
    Continuous (fun r => martingaleIntervalIntegral X a b ξ r w) :=
  continuous_const.mul ((hc.comp (continuous_id.min continuous_const)).sub
    (hc.comp (continuous_id.min continuous_const)))

/-- Bounded predictable interval weights preserve L² at each time. -/
theorem memLp_martingaleIntervalIntegral
    (X : ℝ≥0 → Ω → ℝ) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (a b : ℝ≥0) (hab : a ≤ b) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ a] ξ)
    (C : ℝ≥0) (hξb : ∀ᵐ w ∂P, ‖ξ w‖ ≤ (C : ℝ)) (r : ℝ≥0) :
    MemLp (martingaleIntervalIntegral X a b ξ r) 2 P := by
  change MemLp (brownianIntervalIntegral X a b ξ r) 2 P
  by_cases hr : a ≤ r
  · rw [brownianIntervalIntegral_of_start_le X a b ξ r hr]
    exact memLp_predictableIncrement ℱ X hX₂ a (min r b) ξ hξ C hξb
  · rw [brownianIntervalIntegral_of_le_start X a b hab ξ r (le_of_not_ge hr)]
    exact MemLp.zero

omit ℱ in
private theorem integrable_martingaleIntervalIntegral_of_memLp_mul
    (X : ℝ≥0 → Ω → ℝ) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (a b : ℝ≥0) (ξ : Ω → ℝ) (hξ₂ : MemLp ξ 2 P) (r : ℝ≥0) :
    Integrable (martingaleIntervalIntegral X a b ξ r) P :=
  hξ₂.integrable_mul ((hX₂ (min r b)).sub (hX₂ (min r a)))

/-- The compensated product of two weighted increments over the same
interval is a martingale. The compensator is the original bracket
increment multiplied by the product of the left-end weights. -/
theorem martingale_martingaleIntervalIntegral_product_compensated [IsProbabilityMeasure P]
    (X Y A : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hY₂ : ∀ t, MemLp (Y t) 2 P)
    (hComp : Martingale (fun r w => X r w * Y r w - A r w) ℱ P)
    (a b : ℝ≥0) (hab : a ≤ b) (ξ ζ : Ω → ℝ)
    (hξ : StronglyMeasurable[ℱ a] ξ) (hζ : StronglyMeasurable[ℱ a] ζ)
    (C : ℝ≥0) (hξζb : ∀ᵐ w ∂P, ‖ξ w * ζ w‖ ≤ (C : ℝ)) :
    Martingale (fun r w => martingaleIntervalIntegral X a b ξ r w *
      martingaleIntervalIntegral Y a b ζ r w - martingaleIntervalIntegral A a b (ξ * ζ) r w) ℱ P := by
  let Z (r : ℝ≥0) (w : Ω) := X r w * Y r w - A r w
  let χ : Ω → ℝ := ξ * ζ
  have hχ : StronglyMeasurable[ℱ a] χ := hξ.mul hζ
  have hχm : AEStronglyMeasurable χ P := (hχ.mono (ℱ.le a)).aestronglyMeasurable
  have hχX₂ : MemLp (χ * X a) 2 P := bounded_mul_memLp_two χ hχm C hξζb (hX₂ a)
  have hχY₂ : MemLp (χ * Y a) 2 P := bounded_mul_memLp_two χ hχm C hξζb (hY₂ a)
  have hIZ : Martingale (martingaleIntervalIntegral Z a b χ) ℱ P :=
    martingale_martingaleIntervalIntegral ℱ Z hComp a b hab χ hχ fun r =>
      ((hComp.integrable (min r b)).sub (hComp.integrable (min r a))).bdd_mul hχm hξζb
  have hIY : Martingale (martingaleIntervalIntegral Y a b (χ * X a)) ℱ P :=
    martingale_martingaleIntervalIntegral ℱ Y hY a b hab _ (hχ.mul (hX.stronglyMeasurable a))
      (integrable_martingaleIntervalIntegral_of_memLp_mul Y hY₂ a b _ hχX₂)
  have hIX : Martingale (martingaleIntervalIntegral X a b (χ * Y a)) ℱ P :=
    martingale_martingaleIntervalIntegral ℱ X hX a b hab _ (hχ.mul (hY.stronglyMeasurable a))
      (integrable_martingaleIntervalIntegral_of_memLp_mul X hX₂ a b _ hχY₂)
  convert (hIZ.sub hIY).sub hIX using 1
  funext r w
  by_cases hr : a ≤ r
  · simp only [martingaleIntervalIntegral, brownianIntervalIntegral, min_eq_right hr,
      Pi.mul_apply, Pi.sub_apply, Z, χ]
    ring
  · simp only [martingaleIntervalIntegral, brownianIntervalIntegral,
      min_eq_left (le_of_not_ge hr : r ≤ a), min_eq_left ((le_of_not_ge hr).trans hab),
      Pi.mul_apply, Pi.sub_apply, sub_self, mul_zero]

/-- The product of the predictable steps on two disjoint ordered intervals
is a martingale. The finished first step is a past multiplier for the second. -/
theorem martingale_martingaleIntervalIntegral_disjoint_product [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hY₂ : ∀ t, MemLp (Y t) 2 P)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ξ ζ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ a] ξ) (hζ : StronglyMeasurable[ℱ c] ζ)
    (C D : ℝ≥0) (hξb : ∀ᵐ w ∂P, ‖ξ w‖ ≤ (C : ℝ))
    (hζb : ∀ᵐ w ∂P, ‖ζ w‖ ≤ (D : ℝ)) :
    Martingale (fun r w => martingaleIntervalIntegral X a b ξ r w *
      martingaleIntervalIntegral Y c d ζ r w) ℱ P := by
  let U := martingaleIntervalIntegral X a b ξ b
  let χ := ζ * U
  have hUm : StronglyMeasurable[ℱ c] U :=
    (brownianIntervalIntegral_stronglyAdapted X ℱ hX.stronglyAdapted a b hab ξ hξ b).mono
      (ℱ.mono hbc)
  have hχ : StronglyMeasurable[ℱ c] χ := hζ.mul hUm
  have hχ₂ : MemLp χ 2 P := bounded_mul_memLp_two ζ
    (hζ.mono (ℱ.le c)).aestronglyMeasurable D hζb
    (memLp_martingaleIntervalIntegral ℱ X hX₂ a b hab ξ hξ C hξb b)
  convert (martingale_martingaleIntervalIntegral ℱ Y hY c d hcd χ hχ
    (integrable_martingaleIntervalIntegral_of_memLp_mul Y hY₂ c d χ hχ₂)) using 1
  funext r w
  by_cases hr : c ≤ r
  · have hbr : b ≤ r := hbc.trans hr
    simp only [U, χ, martingaleIntervalIntegral, brownianIntervalIntegral, Pi.mul_apply,
      min_eq_right hbr, min_eq_right (hab.trans hbr), min_self, min_eq_right hab]
    ring
  · have hrc : r ≤ c := le_of_not_ge hr
    simp only [martingaleIntervalIntegral, brownianIntervalIntegral, min_eq_left hrc,
      min_eq_left (hrc.trans hcd), sub_self, mul_zero]

end ISDE
