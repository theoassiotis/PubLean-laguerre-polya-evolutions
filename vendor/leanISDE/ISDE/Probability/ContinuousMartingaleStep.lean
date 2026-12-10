import LaguerreEvolution.Internal.L2MartingaleMesh

/-! Conditional covariance and predictable-step integration for
square-integrable martingales. The compensator is material input and no
Brownian representation is needed. This is the algebraic starting point
for the inverse-integrand construction in arXiv:2408.00717v2, §4.2. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable (ℱ : Filtration ℝ≥0 mΩ)

/-- An integrable left-end multiplier of a martingale increment has zero
conditional mean. Only the multiplied increment needs to be integrable. -/
theorem martingale_predictable_increment_condExp_zero_of_integrable
    (X : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ)
    (hξX : Integrable (fun w => ξ w * (X t w - X s w)) P) :
    P[fun w => ξ w * (X t w - X s w) | ℱ s] =ᵐ[P] 0 := by
  have hprod : Integrable (ξ * (X t - X s)) P := hξX
  have hpull := condExp_mul_of_stronglyMeasurable_left hξ hprod
    ((hX.integrable t).sub (hX.integrable s))
  filter_upwards [hpull,martingale_increment_condExp_zero ℱ X hX s t hst] with w hp hz
  change P[ξ * (X t - X s) | ℱ s] w = 0
  change P[X t - X s | ℱ s] w = 0 at hz
  rw [hp, Pi.mul_apply, hz, mul_zero]

/-- The two L² hypotheses suffice for the predictable conditional mean identity. -/
theorem martingale_predictable_increment_condExp_zero
    (X : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) {s t : ℝ≥0} (hst : s ≤ t)
    (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ) (hξ₂ : MemLp ξ 2 P) :
    P[fun w => ξ w * (X t w - X s w) | ℱ s] =ᵐ[P] 0 :=
  martingale_predictable_increment_condExp_zero_of_integrable ℱ X hX hst ξ hξ
    (hξ₂.integrable_mul ((hX₂ t).sub (hX₂ s)))

/-- The product of two L² martingales minus their compensator has the
corresponding conditional mixed-increment identity. -/
theorem martingale_mixedIncrement_sub_compensator_condExp_zero
    (X Y A : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hY₂ : ∀ t, MemLp (Y t) 2 P)
    (hComp : Martingale (fun u w => X u w * Y u w - A u w) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun w => (X t w - X s w) * (Y t w - Y s w) - (A t w - A s w) | ℱ s] =ᵐ[P] 0 := by
  let Z (u : ℝ≥0) (w : Ω) := X u w * Y u w - A u w
  let a (w : Ω) := X s w * (Y t w - Y s w)
  let b (w : Ω) := Y s w * (X t w - X s w)
  have hAi : Integrable a P := (hX₂ s).integrable_mul ((hY₂ t).sub (hY₂ s))
  have hBi : Integrable b P := (hY₂ s).integrable_mul ((hX₂ t).sub (hX₂ s))
  have ha : P[a | ℱ s] =ᵐ[P] 0 :=
    martingale_predictable_increment_condExp_zero ℱ Y hY hY₂ hst (X s) (hX.stronglyMeasurable s) (hX₂ s)
  have hb : P[b | ℱ s] =ᵐ[P] 0 :=
    martingale_predictable_increment_condExp_zero ℱ X hX hX₂ hst (Y s) (hY.stronglyMeasurable s) (hY₂ s)
  have hz : P[Z t - Z s | ℱ s] =ᵐ[P] 0 := martingale_increment_condExp_zero ℱ Z hComp s t hst
  have hZi : Integrable (Z t - Z s) P := (hComp.integrable t).sub (hComp.integrable s)
  have h₁ := condExp_sub hZi hAi (ℱ s)
  have h₂ := condExp_sub (hZi.sub hAi) hBi (ℱ s)
  rw [show (fun w => (X t w - X s w) * (Y t w - Y s w) - (A t w - A s w)) =
      Z t - Z s - a - b from by funext w; simp only [Z,a,b,Pi.sub_apply]; ring]
  filter_upwards [h₁,h₂,ha,hb,hz] with w h1 h2 ha' hb' hz'
  simp only [Pi.sub_apply,ha',hb',hz',Pi.zero_apply,sub_zero] at h1 h2 ⊢
  exact h2.trans h1

omit [IsProbabilityMeasure P] in
/-- A compensator observation is integrable if the product and the
compensated product are both integrable. -/
theorem integrable_martingale_compensator
    (X Y A : ℝ≥0 → Ω → ℝ) (hX₂ : ∀ t, MemLp (X t) 2 P) (hY₂ : ∀ t, MemLp (Y t) 2 P)
    (hComp : Martingale (fun u w => X u w * Y u w - A u w) ℱ P) (t : ℝ≥0) :
    Integrable (A t) P :=
  (((hX₂ t).integrable_mul (hY₂ t)).sub (hComp.integrable t)).congr
    (Eventually.of_forall fun w => by simp only [Pi.sub_apply,Pi.mul_apply]; ring)

/-- The conditional bracket increment equals the conditional mixed product
of the corresponding martingale increments. -/
theorem martingale_mixedIncrement_condExp_eq_condExp_compensator
    (X Y A : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hY₂ : ∀ t, MemLp (Y t) 2 P)
    (hComp : Martingale (fun u w => X u w * Y u w - A u w) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun w => (X t w - X s w) * (Y t w - Y s w) | ℱ s] =ᵐ[P]
      P[fun w => A t w - A s w | ℱ s] := by
  have hPi := ((hX₂ t).sub (hX₂ s)).integrable_mul ((hY₂ t).sub (hY₂ s))
  have hAi (r : ℝ≥0) := integrable_martingale_compensator ℱ X Y A hX₂ hY₂ hComp r
  have hh := condExp_sub hPi ((hAi t).sub (hAi s)) (ℱ s)
  have hz := martingale_mixedIncrement_sub_compensator_condExp_zero ℱ X Y A hX hY hX₂ hY₂ hComp hst
  filter_upwards [hh,hz] with w hw h0
  exact sub_eq_zero.mp (hw.symm.trans h0)

/-- Testing the mixed-increment bracket against a bounded past weight gives
the one-step isometry, also for distinct martingale coordinates. -/
theorem martingale_weighted_mixedIncrement_integral_eq
    (X Y A : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hY₂ : ∀ t, MemLp (Y t) 2 P)
    (hComp : Martingale (fun u w => X u w * Y u w - A u w) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ)
    (C : ℝ) (hξb : ∀ᵐ w ∂P, ‖ξ w‖ ≤ C) :
    (∫ w, ξ w * ((X t w - X s w) * (Y t w - Y s w)) ∂P) =
      ∫ w, ξ w * (A t w - A s w) ∂P := by
  let G (w : Ω) := (X t w - X s w) * (Y t w - Y s w)
  let H (w : Ω) := A t w - A s w
  have hξm : AEStronglyMeasurable ξ P := (hξ.mono (ℱ.le s)).aestronglyMeasurable
  have hG : Integrable G P := ((hX₂ t).sub (hX₂ s)).integrable_mul ((hY₂ t).sub (hY₂ s))
  have hAi (r : ℝ≥0) := integrable_martingale_compensator ℱ X Y A hX₂ hY₂ hComp r
  have hH : Integrable H P := (hAi t).sub (hAi s)
  have hcenter : P[G - H | ℱ s] =ᵐ[P] 0 :=
    martingale_mixedIncrement_sub_compensator_condExp_zero ℱ X Y A hX hY hX₂ hY₂ hComp hst
  have hm := condExp_mul_of_stronglyMeasurable_left hξ ((hG.sub hH).bdd_mul hξm hξb) (hG.sub hH)
  have hzero : P[ξ * (G - H) | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [hm,hcenter] with w hw h0
    simpa only [Pi.mul_apply,h0,Pi.zero_apply,mul_zero] using hw
  have hh := integral_congr_ae hzero
  rw [integral_condExp (ℱ.le s),Pi.zero_def,integral_zero] at hh
  change (∫ w, ξ w * (G w - H w) ∂P) = 0 at hh
  simp_rw [mul_sub] at hh
  rw [integral_sub (hG.bdd_mul hξm hξb) (hH.bdd_mul hξm hξb)] at hh
  exact sub_eq_zero.mp hh

end ISDE
