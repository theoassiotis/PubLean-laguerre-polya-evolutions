module

public import LaguerrePolyaEvolutions.SignedMomentEstimate
public import LaguerrePolyaEvolutions.SignedTraceSquareMartingale

/-! The signed drift of `R = Γ² + Δ` in (26). The size square compensator in
(27) is a further stochastic step. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

theorem signedSizeDrift_eq_traceSquare_sub_jet (a b : ℝ) (g : E) :
    signedSizeDrift a b g = 2 * signedGammaSquareDrift a b g - signedSecondJetDrift a b g := by
  unfold signedSizeDrift signedGammaSquareDrift signedSecondJetDrift signedSecondJet signedSize
  ring

theorem signedSizeResidual_eq_traceSquare_sub_jet {Ω : Type} (a b : ℝ) (X : Ω → Path E)
    (t : Time) (ω : Ω) : signedSizeResidual a b X t ω =
      2 * signedGammaSquareResidual a b X t ω - signedSecondJetResidual a b X t ω := by
  have h₁ := ((continuous_signedGammaSquareDrift a b).comp (X ω).continuous).comp continuous_real_toNNReal
  have h₂ := ((continuous_signedSecondJetDrift a b).comp (X ω).continuous).comp continuous_real_toNNReal
  simp only [signedSizeResidual, signedGammaSquareResidual, signedSecondJetResidual, timeIntegral,
    signedSizeDrift_eq_traceSquare_sub_jet, signedSize, signedSecondJet]
  rw [intervalIntegral.integral_sub (f := fun r => 2 * signedGammaSquareDrift a b (X ω r.toNNReal))
      (g := fun r => signedSecondJetDrift a b (X ω r.toNNReal))
      ((h₁.intervalIntegrable 0 t).const_mul 2) (h₂.intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul]
  ring

/-- After the original-filtration trace-square local martingale is proved, the
size drift residual is also a local martingale on that same filtration. -/
theorem signedSizeResidual_isLocalMartingale_of_traceSquare
    {Ω : Type} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {F : Filtration Time m} {X : Ω → Path E} {a b : ℝ}
    (hX : WeakSolution Subtype.val (signedDrift a b) QHP P F X)
    (hSq : isLocalMartingale (P : Measure Ω) F (signedGammaSquareResidual a b X)) :
    isLocalMartingale (P : Measure Ω) F (signedSizeResidual a b X) := by
  let Y : Process Ω ℝ := fun t ω => 2 * signedGammaSquareResidual a b X t ω
  let Z := signedSecondJetResidual a b X
  have hY : isLocalMartingale (P : Measure Ω) F Y := by
    obtain ⟨τ, hτ, hEx, hM⟩ := hSq
    exact ⟨τ, hτ, hEx, fun n => (hM n).smul (2 : ℝ)⟩
  have hSa : StronglyAdapted F (signedGammaSquareResidual a b X) :=
    coordinateResidual_stronglyAdapted hX.2.2.1 (fun g => signedGamma g ^ 2)
      (signedGammaSquareDrift a b) (continuous_signedGamma.pow 2) (continuous_signedGammaSquareDrift a b)
  have hYa : StronglyAdapted F Y := fun t => (hSa t).const_mul 2
  have hZa : StronglyAdapted F Z :=
    coordinateResidual_stronglyAdapted hX.2.2.1 signedSecondJet (signedSecondJetDrift a b)
      continuous_signedSecondJet (continuous_signedSecondJetDrift a b)
  have hY0 (ω : Ω) : Y 0 ω = 0 := by simp [Y, signedGammaSquareResidual, timeIntegral]
  have hL := isLocalMartingale_sub_of_continuous_zero hYa hZa
    (fun ω => (continuous_signedGammaSquareResidual a b X ω).const_mul 2)
    (continuous_signedSecondJetResidual a b X) hY0 (signedSecondJetResidual_zero a b X)
    hY (signedSecondJetResidual_isLocalMartingale hX)
  have hEq : signedSizeResidual a b X = fun t ω => Y t ω - Z t ω :=
    funext fun t => funext fun ω => signedSizeResidual_eq_traceSquare_sub_jet a b X t ω
  rwa [hEq]

end LaguerrePolyaEvolutions
