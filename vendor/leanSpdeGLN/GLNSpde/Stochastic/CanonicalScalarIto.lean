module

public import GLNSpde.Stochastic.CanonicalIto
import LaguerreEvolution.Internal.ScalarItoFormula
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Identify the scalar Itô formula's stochastic term with the same
canonical local integral used by the receiving weak-solution predicates. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal
open LaguerreGeneral.Internal

namespace GLNSpde
open Draft

set_option maxHeartbeats 650000 in
/-- The checked scalar Itô formula with its output expressed by the
canonical integral, simultaneously for all times. -/
theorem canonical_scalar_ito_C2_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Time → Ω → ℝ}
    (hB : IsBrownianReal W P) (F : Filtration Time mΩ) (hBa : StronglyAdapted F W)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun w => W t w - W s w) inferInstance) (F s) P)
    (X a K : Time → Ω → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (ha : ∀ᵐ w ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal w) volume s t)
    (hKa : StronglyAdapted F K) (hKc : ∀ᵐ w ∂P, Continuous (fun t => K t w))
    (hEq : ∀ T, (fun w => X T w - X 0 w - ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal w) =ᵐ[P]
        continuousLocalIto hB F hBa hind K hKa hKc T)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    let L : Time → Ω → ℝ := fun t w => deriv f (X t w) * K t w
    let hD : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
    let hLa : StronglyAdapted F L := fun t => (hD.comp_stronglyMeasurable (hXa t)).mul (hKa t)
    let hLc : ∀ᵐ w ∂P, Continuous (fun t => L t w) :=
      (hXc.and hKc).mono fun _ h => (hD.comp h.1).mul h.2
    ∀ᵐ w ∂P, ∀ T, f (X T w) - f (X 0 w) = continuousLocalIto hB F hBa hind L hLa hLc T w +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), deriv f (X r.toNNReal w) * a r.toNNReal w) +
      (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), iteratedDeriv 2 f (X r.toNNReal w) * K r.toNNReal w ^ 2 := by
  dsimp only
  let L : Time → Ω → ℝ := fun t w => deriv f (X t w) * K t w
  have hD : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hLa : StronglyAdapted F L := fun t => (hD.comp_stronglyMeasurable (hXa t)).mul (hKa t)
  have hLc : ∀ᵐ w ∂P, Continuous (fun t => L t w) :=
    (hXc.and hKc).mono fun _ h => (hD.comp h.1).mul h.2
  let I := continuousLocalIto hB F hBa hind L hLa hLc
  obtain ⟨J, _, _, ⟨G, hG, hJG⟩, hFormula⟩ :=
    scalar_ito_C2_continuous hB F hBa hind X a K hXa hXc ha hKa hKc hEq f hf
  obtain ⟨_, _, G', hG', hIG'⟩ := continuousLocalIto_spec hB F hBa hind L hLa hLc
  have hJI := continuous_local_ito_unique hB.toIsPreBrownianReal F
    hBa hind L hLc J I G G' (fun k => (hG k).2.2.1) (fun k => (hG' k).2.2.1)
    (fun k => (hG k).2.2.2.2) (fun k => (hG' k).2.2.2.2) hJG hIG'
  filter_upwards [hFormula, hJI] with w hw hj t
  simpa only [hj t] using hw t

end GLNSpde
