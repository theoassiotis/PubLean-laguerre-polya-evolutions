import GLNSpde.Entire.ContourDerivativeMartingale
import GLNSpde.Stochastic.ComplexCompensator

/-! One-sided spectral differentiation and real polarization of the
stopped Cauchy SPDE bracket. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

namespace GLNSpde
open Draft MatrixBougerol.CharacteristicIncrementLaw

/-- Cauchy's formula in one spectral argument of the compensated product. -/
theorem martingale_deriv_mul_sub_leftDeriv_of_bounded {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    {H B : Time → Ω → ℂ → ℂ} {Y : Time → Ω → ℂ}
    (hH : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2))
    (hB : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => B t q.1 q.2))
    (hY : StronglyAdapted F Y)
    (hHD : ∀ t p, DifferentiableOn ℂ (H t p) (Metric.closedBall c r))
    (hBD : ∀ t p, DifferentiableOn ℂ (B t p) (Metric.closedBall c r))
    (hHB : ∀ t, ∃ C : ℝ, ∀ p z, z ∈ Metric.sphere c |r| → ‖H t p z‖ ≤ C)
    (hYB : ∀ t, ∃ C : ℝ, ∀ p, ‖Y t p‖ ≤ C)
    (hBB : ∀ t, ∃ C : ℝ, ∀ p z, z ∈ Metric.sphere c |r| → ‖B t p z‖ ≤ C)
    (hM : ∀ z, z ∈ Metric.sphere c |r| →
      Martingale (fun t p => H t p z * Y t p - B t p z) F P) :
    Martingale (fun t p => deriv (H t p) c * Y t p - deriv (B t p) c) F P := by
  let Q (t : Time) (p : Ω) (z : ℂ) := H t p z * Y t p - B t p z
  have hQm (t : Time) : @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => Q t q.1 q.2) := by
    let : MeasurableSpace Ω := F t
    exact ((hH t).mul ((hY t).measurable.comp measurable_fst)).sub (hB t)
  have hQd (t : Time) (p : Ω) : DifferentiableOn ℂ (Q t p) (Metric.closedBall c r) :=
    ((hHD t p).mul_const _).sub (hBD t p)
  have hQb (t : Time) : ∃ C : ℝ, ∀ p z, z ∈ Metric.sphere c |r| → ‖Q t p z‖ ≤ C := by
    obtain ⟨CH, hCH⟩ := hHB t
    obtain ⟨CY, hCY⟩ := hYB t
    obtain ⟨CB, hCB⟩ := hBB t
    refine ⟨CH * CY + CB, fun p z hz => ?_⟩
    have hprod : ‖H t p z * Y t p‖ ≤ CH * CY := by
      rw [norm_mul]
      exact mul_le_mul (hCH p z hz) (hCY p) (norm_nonneg _) ((norm_nonneg _).trans (hCH p z hz))
    exact (norm_sub_le _ _).trans (add_le_add hprod (hCB p z hz))
  have hDeriv := martingale_deriv_at_center_of_bounded hr hQm hQd hQb hM
  have he : (fun t p => deriv (Q t p) c) =
      fun t p => deriv (H t p) c * Y t p - deriv (B t p) c := by
    funext t p
    have hHc := (hHD t p c (Metric.mem_closedBall_self hr.le)).differentiableAt
      (Metric.closedBall_mem_nhds c hr)
    have hBc := (hBD t p c (Metric.mem_closedBall_self hr.le)).differentiableAt
      (Metric.closedBall_mem_nhds c hr)
    change deriv (fun z => H t p z * Y t p - B t p z) c = _
    rw [deriv_fun_sub (hHc.mul_const _) hBc, deriv_mul_const_field]
  rwa [he] at hDeriv

/-- Real-coordinate bracket extraction from a bilinear covariance and the
covariance with the conjugate of the second coordinate. -/
def hpJetRealBracket (i j : Bool) : (ℂ × ℂ) →L[ℝ] ℝ :=
  let L := complexProjection (xor i j)
  let U := L.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let V := L.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  (1 / 2 : ℝ) • (if j then (if i then V - U else U - V) else U + V)

theorem hpJetRealBracket_mul (i j : Bool) (u v : ℂ) :
    hpJetRealBracket i j (u*v, u*conj v) = complexProjection i u * complexProjection j v := by
  cases i <;> cases j <;>
    simp [hpJetRealBracket, complexProjection, Complex.mul_re, Complex.mul_im] <;> ring

/-- Simultaneous real compensated products from the two complex
martingales in the same filtration and on the same clock. -/
theorem martingale_hpJetRealBracket {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ}
    {X Y A B : Time → Ω → ℂ}
    (hA : Martingale (fun t p => X t p * Y t p - A t p) F P)
    (hB : Martingale (fun t p => X t p * conj (Y t p) - B t p) F P) (i j : Bool) :
    Martingale (fun t p => complexProjection i (X t p) * complexProjection j (Y t p) -
      hpJetRealBracket i j (A t p, B t p)) F P := by
  have hU := martingale_continuousLinearMap F _ hA (complexProjection (xor i j))
  have hV := martingale_continuousLinearMap F _ hB (complexProjection (xor i j))
  have hL : Martingale (fun t p =>
      hpJetRealBracket i j (X t p * Y t p - A t p, X t p * conj (Y t p) - B t p)) F P := by
    cases i <;> cases j
    · exact (hU.add hV).smul (1 / 2)
    · exact (hU.sub hV).smul (1 / 2)
    · exact (hU.add hV).smul (1 / 2)
    · exact (hV.sub hU).smul (1 / 2)
  have he : (fun t p => hpJetRealBracket i j
      (X t p * Y t p - A t p, X t p * conj (Y t p) - B t p)) =
      fun t p => complexProjection i (X t p) * complexProjection j (Y t p) -
        hpJetRealBracket i j (A t p, B t p) := by
    funext t p
    rw [show (X t p * Y t p - A t p, X t p * conj (Y t p) - B t p) =
      (X t p * Y t p, X t p * conj (Y t p)) - (A t p, B t p) from rfl,
      map_sub, hpJetRealBracket_mul]
  rwa [he] at hL

end GLNSpde
