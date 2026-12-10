module

public import GLNSpde.Finite.MatrixGLSpectralChartRotation
public import MatrixBougerol.BrownianRotationSubstitution

/-! Exact stochastic substitution for the constructed actual orthonormal
finite Brownian rotation, in the same original filtration. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde.SpectralChartRotation

variable {ι α Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (F s) P)
    (K : ι → α → ℝ≥0 → Ω → ℝ) (hKa : ∀ i a, StronglyAdapted F (K i a))
    (hKc : ∀ i a, ∀ᵐ ω ∂P, Continuous (fun t => K i a t ω))
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B b t ω-B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω-B a s ω,B b t ω-B b s ω)) inferInstance) (F s) P)
    (hGram : ∀ᵐ ω ∂P, ∀ t i j, (∑ a, K i a t ω*K j a t ω) = if i=j then 1 else 0)

/-- The genuine canonical integral against the i-th constructed rotated
Brownian coordinate in the original filtration. -/
noncomputable def integral (i : ι) (L : ℝ≥0 → Ω → ℝ) (hLa : StronglyAdapted F L)
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω)) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto
    ((brownian_family B hB F hBa hind K hKa hKc hcross hjoint hGram).2.1 i)
    F (coordinate_adapted B hB F hBa hind K hKa hKc i)
    (fun s t hst => coordinate_increment_indep B hB F hBa hind K hKa hKc hcross hjoint hGram i hst)
    L hLa hLc

/-- The checked original-driver substitution theorem applies to the actual
constructed rotated driver, because its Brownian law, full-past increment
independence and canonical integral representation have all been proved. -/
theorem integral_substitution (i : ι) (L : ℝ≥0 → Ω → ℝ) (hLa : StronglyAdapted F L)
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      integral B hB F hBa hind K hKa hKc hcross hjoint hGram i L hLa hLc T ω =
      ∑ a, continuousLocalIto (hB a) F (hBa a) (hind a)
        (fun t ω => L t ω*K i a t ω)
        (fun t => (hLa t).mul (hKa i a t))
        ((hLc.and (hKc i a)).mono fun _ h => h.1.mul h.2) T ω := by
  have hb (a : α) : ∀ᵐ ω ∂P, ∀ t, ‖K i a t ω‖ ≤ ((1:ℝ≥0):ℝ) :=
    hGram.mono fun ω hh t => by
      rw [Real.norm_eq_abs]
      exact coefficient_bound (fun i a => K i a t ω) (hh t) i a
  have hGI (T : ℝ≥0) :
      (fun ω => coordinate B hB F hBa hind K hKa hKc i T ω -
        coordinate B hB F hBa hind K hKa hKc i 0 ω) =ᵐ[P]
      fun ω => ∑ a, continuousLocalIto (hB a) F (hBa a) (hind a) (K i a) (hKa i a) (hKc i a) T ω := by
    filter_upwards [coordinate_zero B hB F hBa hind K hKa hKc i] with ω hz
    rw [hz]
    simp only [Pi.zero_apply,sub_zero]
    rfl
  exact MatrixBougerol.BrownianRotationSubstitution.integral_substitution B hB F hBa hind
    (coordinate B hB F hBa hind K hKa hKc i)
    ((brownian_family B hB F hBa hind K hKa hKc hcross hjoint hGram).2.1 i)
    (coordinate_adapted B hB F hBa hind K hKa hKc i)
    (fun s t hst => coordinate_increment_indep B hB F hBa hind K hKa hKc hcross hjoint hGram i hst)
    (K i) (hKa i) (hKc i) (fun _ => 1) hb hGI L hLa hLc

end GLNSpde.SpectralChartRotation
