module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorFamily

/-! Jointly measurable compact killed kernels under exact source regularity. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- On a common Brownian basis, the literal compact killed laws form one
kernel in the initial point and observation time. -/
theorem exists_compactScalarKernelFamily_of_regular
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l u C c : ℝ) (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hI : Icc A C ⊆ I) (T : ℝ≥0) (hT : 0 < T) :
    Nonempty (CompactScalarKernelFamily a b l u T hB ℱ hBa hind) := by
  obtain ⟨S,⟨cap,hcap⟩,hstable⟩ := ScalarWeakLaw.exists_fixedAnchor_scalarStoppedFamily
    hB ℱ hBa hind hnull R A l u C c hc hAl hlu huC hI T hT
  exact ⟨CompactScalarKernelFamily.of_coordinate_stability S cap hcap hstable⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
