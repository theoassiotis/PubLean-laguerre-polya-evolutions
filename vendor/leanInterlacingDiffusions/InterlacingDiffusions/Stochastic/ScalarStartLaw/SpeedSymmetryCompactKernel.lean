module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryOccupation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactProducer

/-! The actual uncapped compact law is a jointly measurable kernel in start
and observation time. Each selected finite horizon solves the same scalar
SDE and the kernel uses its genuine uncapped common process. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ}

/-- Same-basis compact kernel families for all deterministic horizon caps. -/
def UncappedCompactScalarKernelFamily (a b : ℝ → ℝ) (l u : ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P) :=
  ∀ n, CompactScalarKernelFamily a b l u (scalarInteriorHorizon n) hB ℱ hBa hind

namespace UncappedCompactScalarKernelFamily

variable (F : UncappedCompactScalarKernelFamily a b l u hB ℱ hBa hind)

/-- The genuine fixed-compact common path and uncapped exit for one start. -/
def horizonFamily (x : Ioo l u) : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x.val :=
  ⟨fun n => (F n).stopped x, fun n => (F n).cap x, fun n => (F n).bounded x⟩

variable {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)

include R hI in
theorem measurable_law :
    Measurable (fun q : Ioo l u × ℝ≥0 => (F.horizonFamily q.1).killedLaw q.2) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have he (q : Ioo l u × ℝ≥0) : (F.horizonFamily q.1).killedLaw q.2 S =
      ⨆ n, (F n).kernel q S :=
    (F.horizonFamily q.1).killedLaw_apply_eq_iSup R q.1.property.1 q.1.property.2 hI q.2 hS
  simp_rw [he]
  exact Measurable.iSup fun n => (Measure.measurable_coe hS).comp (F n).kernel.measurable

/-- Joint start/time kernel of the actual compact law before physical exit. -/
def kernel : Kernel (Ioo l u × ℝ≥0) ℝ :=
  ⟨_, F.measurable_law R hI⟩

theorem kernel_apply (x : Ioo l u) (t : ℝ≥0) :
    F.kernel R hI (x,t) = (F.horizonFamily x).killedLaw t := rfl

theorem kernel_mass_le_one (q : Ioo l u × ℝ≥0) : F.kernel R hI q univ ≤ 1 :=
  (F.horizonFamily q.1).killedLaw_mass_le_one q.2

theorem kernel_finite : IsFiniteKernel (F.kernel R hI) :=
  ⟨⟨1, ENNReal.one_lt_top, F.kernel_mass_le_one R hI⟩⟩

theorem kernel_eq_stage_of_lt (x : Ioo l u) (t : ℝ≥0) (n : ℕ)
    (ht : t < scalarInteriorHorizon n) : F.kernel R hI (x,t) = (F n).kernel (x,t) :=
  (F.horizonFamily x).killedLaw_eq_prefix_of_lt R x.property.1 x.property.2 hI n t ht

end UncappedCompactScalarKernelFamily

/-- Construct one family of genuine uncapped compact killed marginals on a
common Brownian basis under source regularity. -/
theorem exists_uncappedCompactScalarKernelFamily_of_regular
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A l u C c : ℝ) (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hI : Icc A C ⊆ I) :
    Nonempty (UncappedCompactScalarKernelFamily a b l u hB ℱ hBa hind) :=
  ⟨fun n => (exists_compactScalarKernelFamily_of_regular hB ℱ hBa hind hnull R A l u C c hc
    hAl hlu huC hI (scalarInteriorHorizon n) (scalarInteriorHorizon_pos n)).some⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
