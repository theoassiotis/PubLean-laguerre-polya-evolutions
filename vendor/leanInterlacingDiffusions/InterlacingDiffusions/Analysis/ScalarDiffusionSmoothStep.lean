module

public import InterlacingDiffusions.Analysis.ScalarDiffusionBoundedTest
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Actual smooth separating step tests, with all bounded generator/noise
cutoff data produced from (R). Their finite-lifetime traces require no stronger
source regularity and no assumed scalar endpoint law. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace InterlacingDiffusions

def scalarSmoothStep (p q y : ℝ) : ℝ := Real.smoothTransition ((y-p)/(q-p))

theorem scalarSmoothStep_contDiff (p q : ℝ) : ContDiff ℝ 2 (scalarSmoothStep p q) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem scalarSmoothStep_zero {p q y : ℝ} (hpq : p<q) (hy : y≤p) : scalarSmoothStep p q y=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_pos.mpr hpq).le)

theorem scalarSmoothStep_one {p q y : ℝ} (hpq : p<q) (hy : q≤y) : scalarSmoothStep p q y=1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hpq)).mpr (by linarith))

theorem scalarSmoothStep_locally_constant_off_segment {p q y : ℝ} (hpq : p<q)
    (hy : y ∉ Icc p q) : ∃ c : ℝ, scalarSmoothStep p q =ᶠ[𝓝 y] fun _ => c := by
  have hy' : y<p ∨ q<y := by simpa only [mem_Icc,not_and_or,not_le] using hy
  rcases hy' with h | h
  · refine ⟨0,?_⟩
    filter_upwards [isOpen_Iio.mem_nhds h] with z hz
    exact scalarSmoothStep_zero hpq hz.le
  · refine ⟨1,?_⟩
    filter_upwards [isOpen_Ioi.mem_nhds h] with z hz
    exact scalarSmoothStep_one hpq hz.le

theorem scalarSmoothStep_jets_zero_off_segment {p q y : ℝ} (hpq : p<q)
    (hy : y ∉ Icc p q) : deriv (scalarSmoothStep p q) y=0 ∧ iteratedDeriv 2 (scalarSmoothStep p q) y=0 := by
  obtain ⟨c,hc⟩ := scalarSmoothStep_locally_constant_off_segment hpq hy
  constructor
  · rw [hc.deriv_eq,deriv_const]
  · rw [hc.iteratedDeriv_eq 2]
    simp only [iteratedDeriv_const]
    norm_num

end InterlacingDiffusions

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily
open LaguerreGeneral.Internal
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- A genuine measurable finite-lifetime trace for an actual smooth step
separating any two supplied interior levels, under (R) alone. -/
theorem exists_smoothStep_finite_lifetime_trace
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) (p q : ℝ) (hpq : p<q) (hI : Icc p q ⊆ I)
    (T : ℝ≥0) :
    ∃ trace : Ω → ℝ, Measurable trace ∧ ∀ᵐ ω ∂P, ∀ L : ℝ≥0,
      L ≤ T → F.lifetime ω=(L : WithTop ℝ≥0) →
      Tendsto (fun t => scalarSmoothStep p q (F.path t ω)) (𝓝[<] L) (𝓝 (trace ω)) := by
  have hf := scalarSmoothStep_contDiff p q
  obtain ⟨C₁,C₂,h₁,h₂,H,G,hH,hG,CH,CG,hHb,hGb,hHe,hGe⟩ :=
    R.exists_bounded_generator_test p q hpq.le hI (scalarSmoothStep p q) hf
      (fun y hy => (scalarSmoothStep_jets_zero_off_segment hpq hy).1)
      (fun y hy => (scalarSmoothStep_jets_zero_off_segment hpq hy).2)
  exact F.exists_measurable_finite_lifetime_test_trace hnull R (scalarSmoothStep p q) hf
    C₁ C₂ h₁ h₂ H G hH hG CH CG hHb hGb hHe hGe T

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
