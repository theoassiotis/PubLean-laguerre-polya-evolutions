module

public import OrbitalBeta.Boundary.OV
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! The mixed-law part of Theorem 3.6 and mixture injectivity, with their
remaining pure-law and mixture-formula obligations explicit. No full
MixtureClassification premise (and hence no circular injectivity premise) is used. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace OrbitalBeta
open Draft Foundations

/-- Only the eventwise formula; this assumes neither injectivity nor recovery. -/
def MixtureFormula (pure : Omega → Law) (ν : ProbabilityMeasure Omega) (M : Law) : Prop :=
  ∀ E : Set Array, MeasurableSet E →
    (M : Measure Array) E = ∫⁻ ω, (pure ω : Measure Array) E ∂(ν : Measure Omega)

/-- Pure O-V recovery implies the prescribed Dirac pushforward. -/
theorem pure_boundary_pushforward (pure : Omega → Law)
    (hp : ∀ ω, ∀ᵐ a ∂(pure ω : Measure Array), OVLimit a ω) (ω : Omega) :
    Measure.map ovBoundary (pure ω : Measure Array) = Measure.dirac ω := by
  have he : ovBoundary =ᵐ[(pure ω : Measure Array)] (fun _ => ω) :=
    (hp ω).mono fun _ h => ovBoundary_eq_of_ovLimit h
  rw [Measure.map_congr he, Measure.map_const]
  simp

/-- Given the eventwise mixture formula and pure O-V recovery, the mixing
probability is exactly the pushforward of the measurable boundary map. -/
theorem mixture_boundary_pushforward (pure : Omega → Law)
    (hp : ∀ ω, ∀ᵐ a ∂(pure ω : Measure Array), OVLimit a ω)
    (ν : ProbabilityMeasure Omega) (M : Law) (hm : MixtureFormula pure ν M) :
    Measure.map ovBoundary (M : Measure Array) = (ν : Measure Omega) := by
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply measurable_ovBoundary hB, hm _ (measurable_ovBoundary hB)]
  have he : (fun ω => (pure ω : Measure Array) (ovBoundary ⁻¹' B)) =
      fun ω => (Measure.dirac ω) B := by
    funext ω
    rw [← Measure.map_apply measurable_ovBoundary hB, pure_boundary_pushforward pure hp ω]
  rw [he]
  simp_rw [Measure.dirac_apply' _ hB]
  have hi : (fun ω : Omega => B.indicator (1 : Omega → ℝ≥0∞) ω) =
      B.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    by_cases h : ω ∈ B <;> simp [h]
  rw [hi, lintegral_indicator_const hB (1 : ℝ≥0∞), one_mul]

/-- No mixture injectivity is assumed in this a.s. recovery step. -/
theorem mixture_ae_ovLimit (pure : Omega → Law)
    (hp : ∀ ω, ∀ᵐ a ∂(pure ω : Measure Array), OVLimit a ω)
    (ν : ProbabilityMeasure Omega) (M : Law) (hm : MixtureFormula pure ν M) :
    ∀ᵐ a ∂(M : Measure Array), OVLimit a (ovBoundary a) := by
  have hb : MeasurableSet {a : Array | ¬ HasOVLimit a} := measurableSet_hasOVLimit.compl
  have hz : ∀ ω, (pure ω : Measure Array) {a | ¬ HasOVLimit a} = 0 := by
    intro ω
    exact ae_iff.mp ((hp ω).mono fun a h => (⟨ω,h⟩ : HasOVLimit a))
  have hM : (M : Measure Array) {a | ¬ HasOVLimit a} = 0 := by
    rw [hm _ hb]
    simp only [hz, lintegral_zero]
  exact (ae_iff.mpr hM).mono fun a h => (hasOVLimit_iff_boundary a).mp h



theorem boundaryRecovery_of_pure (pure : Omega → Law)
    (mix : ProbabilityMeasure Omega → Law)
    (hp : ∀ ω, ∀ᵐ a ∂(pure ω : Measure Array), OVLimit a ω)
    (hm : ∀ ν, MixtureFormula pure ν (mix ν)) : BoundaryRecovery pure mix :=
  ⟨ovBoundary, measurable_ovBoundary, hp,
    fun ν => ⟨mixture_ae_ovLimit pure hp ν (mix ν) (hm ν),
      mixture_boundary_pushforward pure hp ν (mix ν) (hm ν)⟩⟩

/-- Source Theorem 1.16's injectivity follows AFTER pure recovery, using no
injectivity in any premise. Surjectivity and existence are separate obligations. -/
theorem mixture_injective_of_pure (pure : Omega → Law)
    (mix : ProbabilityMeasure Omega → Law)
    (hp : ∀ ω, ∀ᵐ a ∂(pure ω : Measure Array), OVLimit a ω)
    (hm : ∀ ν, MixtureFormula pure ν (mix ν)) : Function.Injective mix := by
  intro ν ρ he
  apply Subtype.ext
  change (ν : Measure Omega) = (ρ : Measure Omega)
  rw [← mixture_boundary_pushforward pure hp ν (mix ν) (hm ν),
    ← mixture_boundary_pushforward pure hp ρ (mix ρ) (hm ρ), he]

end OrbitalBeta
