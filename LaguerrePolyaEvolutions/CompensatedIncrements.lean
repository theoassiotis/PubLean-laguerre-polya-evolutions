module

public import LaguerrePolyaEvolutions.EvaluationCalculus
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Evaluation covariation on the original filtration. The discrete increment
identity is the martingale-test form of the second-order term in stopped Itô
arguments: the compensated-product hypothesis, at two times on the same
filtration, identifies the conditional product of the increments. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

/-- The real square compensator is the real part of the exact complex-bilinear
compensator at `z, conj z`. This uses the real type of the carrier and drift. -/
theorem signedResidual_normSq_compensated_localMartingale
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X) (z : ℂ) :
    isLocalMartingale (P : Measure Ω) F (fun t ω =>
      ‖residual Subtype.val (signedDrift a b) X z t ω‖ ^ 2 -
        (timeIntegral (fun r => QHP (X ω r).1 z (conj z)) t).re) := by
  have h := (hX.2.2.2.2 z (conj z)).1
  simp_rw [signedResidual_conj, Complex.mul_conj, Complex.sub_re, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at h
  exact h

section RealCompensatedProduct

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
variable {F : Filtration Time m}

theorem condExp_increment_zero {M : Process Ω ℝ} (hM : Martingale M F P)
    {s t : Time} (hst : s ≤ t) : condExp (F s) P (M t - M s) =ᵐ[P] 0 := by
  filter_upwards [condExp_sub (hM.integrable t) (hM.integrable s) (F s),
    hM.condExp_ae_eq hst, hM.condExp_ae_eq (le_rfl : s ≤ s)] with ω hsub ht hs
  simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
  rw [hsub, ht, hs, sub_self]

/-- The conditional product of two real martingale increments equals the conditional
increment of their compensator. This only needs integrability of products at the two
observation times, as provided by bounded localisation. -/
theorem condExp_mul_increments_eq_compensator {M N A : Process Ω ℝ}
    (hM : Martingale M F P) (hN : Martingale N F P)
    (hMN : Martingale (fun t => M t * N t - A t) F P)
    {s t : Time} (hst : s ≤ t)
    (hprod : ∀ u ∈ ({s, t} : Set Time), ∀ v ∈ ({s, t} : Set Time), Integrable (M u * N v) P) :
    condExp (F s) P ((M t - M s) * (N t - N s)) =ᵐ[P]
      condExp (F s) P (A t - A s) := by
  let ΔM := M t - M s
  let ΔN := N t - N s
  let L := M t * N t - M s * N s
  have hiL : Integrable L P := (hprod t (by simp) t (by simp)).sub (hprod s (by simp) s (by simp))
  have hiA (u : Time) (hu : u ∈ ({s, t} : Set Time)) : Integrable (A u) P := by
    convert (hprod u hu u hu).sub (hMN.integrable u) using 1
    funext ω
    simp
  have hiMs : Integrable (M s * ΔN) P := by
    convert (hprod s (by simp) t (by simp)).sub (hprod s (by simp) s (by simp)) using 1
    funext ω
    simp only [ΔN, Pi.mul_apply, Pi.sub_apply]
    ring
  have hiNs : Integrable (ΔM * N s) P := by
    convert (hprod t (by simp) s (by simp)).sub (hprod s (by simp) s (by simp)) using 1
    funext ω
    simp only [ΔM, Pi.mul_apply, Pi.sub_apply]
    ring
  have hcancel : ΔM * ΔN = (L - M s * ΔN) - ΔM * N s := by
    funext ω
    simp only [ΔM, ΔN, L, Pi.mul_apply, Pi.sub_apply]
    ring
  have hA : condExp (F s) P L =ᵐ[P] condExp (F s) P (A t - A s) := by
    have he : L - (A t - A s) = (M t * N t - A t) - (M s * N s - A s) := by
      funext ω
      simp only [L, Pi.mul_apply, Pi.sub_apply]
      ring
    have hc := condExp_increment_zero hMN hst
    rw [← he] at hc
    filter_upwards [hc, condExp_sub hiL ((hiA t (by simp)).sub (hiA s (by simp))) (F s)]
      with ω hz hsub
    simp only [Pi.sub_apply, Pi.zero_apply] at hz hsub
    exact sub_eq_zero.mp (hsub.symm.trans hz)
  have hMs := condExp_mul_of_stronglyMeasurable_left (hM.stronglyAdapted s) hiMs
    ((hN.integrable t).sub (hN.integrable s))
  have hNs := condExp_mul_of_stronglyMeasurable_right (hN.stronglyAdapted s) hiNs
    ((hM.integrable t).sub (hM.integrable s))
  change condExp (F s) P (ΔM * ΔN) =ᵐ[P] _
  rw [hcancel]
  filter_upwards [hA, hMs, hNs, condExp_increment_zero hM hst, condExp_increment_zero hN hst,
    condExp_sub (hiL.sub hiMs) hiNs (F s), condExp_sub hiL hiMs (F s)]
    with ω hAω hMsω hNsω hMω hNω h₁ h₂
  change condExp (F s) P ΔM ω = 0 at hMω
  change condExp (F s) P ΔN ω = 0 at hNω
  simp only [Pi.mul_apply, Pi.sub_apply] at hMsω hNsω h₁ h₂
  rw [h₁, h₂, hMsω, hNsω, hMω, hNω, mul_zero, zero_mul, sub_zero, sub_zero, hAω]

end RealCompensatedProduct

end LaguerrePolyaEvolutions
