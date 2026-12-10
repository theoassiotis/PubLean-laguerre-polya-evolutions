module

public import InterlacingDiffusions.Stochastic.AdditiveReflectedProcess
public import InterlacingDiffusions.Stochastic.FullMeasureTrace
public import LaguerreEvolution.Internal.BoundedPicardStep
import Mathlib.Tactic

/-! Actual coefficient-dependent stochastic reflected Picard successors.
This constructs reflection of the actual stochastic integral of σ(Y) and drift
of b(Y), not a fixed point. The explicit null-set completeness hypothesis is
used only to preserve original-filtration adaptedness during all-path repair.
Source: arXiv:1607.07182v3 §5.1, lines5966–6021, a restricted intermediary.
The stochastic integrals use the bundled LaguerreEvolution library. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Repair on one measurable null event belonging to F0. The returned paths
are everywhere continuous and exactly initially ξ, while agreeing with the
supplied process at all times on a common full event. -/
theorem exists_continuous_adapted_initial_repair {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (Z : ℝ≥0 → Ω → ℝ) (hZa : StronglyAdapted ℱ Z)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) (hZ0 : Z 0 =ᵐ[P] ξ) :
    ∃ z : Ω → C(ℝ≥0, ℝ),
      StronglyAdapted ℱ (fun t ω => z ω t) ∧
      (∀ ω, z ω 0 = ξ ω) ∧ (∀ᵐ ω ∂P, ∀ t, z ω t = Z t ω) := by
  classical
  obtain ⟨G, hG, hfull, hprops⟩ := exists_measurable_full_set (hZc.and hZ0)
  have hGc0 : MeasurableSet[ℱ 0] Gᶜ := hnull Gᶜ hG.compl (by
    change P {ω | ω ∉ G} = 0
    exact ae_iff.mp hfull)
  have hG0 : MeasurableSet[ℱ 0] G := by simpa only [compl_compl] using hGc0.compl
  let z : Ω → C(ℝ≥0, ℝ) := fun ω => {
    toFun := fun t => if ω ∈ G then Z t ω else ξ ω
    continuous_toFun := by
      by_cases hω : ω ∈ G
      · simpa only [ite_eq_left hω] using (hprops ω hω).1
      · simpa only [ite_eq_right hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => ξ ω)) }
  refine ⟨z, ?_, ?_, ?_⟩
  · intro t
    exact StronglyMeasurable.ite (ℱ.mono (show (0 : ℝ≥0) ≤ t from zero_le) _ hG0)
      (hZa t) (hξa.mono (ℱ.mono (show (0 : ℝ≥0) ≤ t from zero_le)))
  · intro ω
    by_cases hω : ω ∈ G
    · exact (ite_eq_left hω).trans ((hprops ω hω).2)
    · exact ite_eq_right hω
  · filter_upwards [hfull] with ω hω t
    exact ite_eq_left hω

/-- Produce the actual reflected coefficient-dependent Picard successor.
This is an iteration producer, and does not identify its argument with its
output. All stochastic-integral, filtration and initial hypotheses are explicit. -/
theorem exists_bounded_reflected_picard_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (hbc : Continuous b) (hσc : Continuous σ) (Cb Cσ : ℝ≥0)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hsep : ∀ ω t, l ω t < u ω t)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (Y : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) :
    ∃ D : Ω → Reflection.GlobalData, ∃ I : ℝ≥0 → Ω → ℝ,
      (∀ ω, (D ω).lower = l ω ∧ (D ω).upper = u ω) ∧
      StronglyAdapted ℱ (additiveReflectedPath D) ∧
      StronglyAdapted ℱ (fun t ω =>
        additiveReflectedLower D ω t - additiveReflectedUpper D ω t) ∧
      (∀ ω, additiveReflectedPath D 0 ω = ξ ω) ∧
      StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
      (∀ᵐ ω ∂P, ∀ T, additiveReflectedPath D T ω = ξ ω +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω)) + I T ω +
        additiveReflectedLower D ω T - additiveReflectedUpper D ω T) ∧
      ∀ T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => σ (Y t ω)) T ∧
          (fun ω => additiveReflectedPath D T ω - additiveReflectedPath D 0 ω -
            (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω)) -
            (additiveReflectedLower D ω T - additiveReflectedUpper D ω T)) =ᵐ[P]
              itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
  obtain ⟨Z, I, hZa, hZc, _, hZ0, hIa, hIm, hIc, hI2, hIt, _, _, hZeq, _⟩ :=
    exists_bounded_picard_step hB ℱ hBa hind b σ hbc hσc Cb Cσ hb hσ ξ hξa hξ2 Y hYa hYc
  obtain ⟨z, hza, hz0, hzZ⟩ :=
    exists_continuous_adapted_initial_repair ℱ hnull ξ hξa Z hZa hZc hZ0
  let D : Ω → Reflection.GlobalData := fun ω =>
    ⟨(z ω, (l ω, u ω)), ⟨hsep ω, by rw [hz0]; exact hinitL ω,
      by rw [hz0]; exact hinitU ω⟩⟩
  have hDinput : Adapted ℱ (fun t ω => (D ω).input t) := hza.adapted
  have hDl : Adapted ℱ (fun t ω => (D ω).lower t) := hl
  have hDu : Adapted ℱ (fun t ω => (D ω).upper t) := hu
  have hx0 (ω) : additiveReflectedPath D 0 ω = ξ ω :=
    ((Reflection.globalSolution (D ω)).path_zero).trans (hz0 ω)
  have hEq : ∀ᵐ ω ∂P, ∀ T, additiveReflectedPath D T ω = ξ ω +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω)) + I T ω +
      additiveReflectedLower D ω T - additiveReflectedUpper D ω T := by
    filter_upwards [hzZ, hZeq] with ω hz he T
    change (Reflection.globalSolution (D ω)).path T = _
    rw [(Reflection.globalSolution (D ω)).decomposition]
    change z ω T + _ - _ = _
    rw [hz T, he T]
    rfl
  refine ⟨D, I, (fun _ => ⟨rfl, rfl⟩),
    (Reflection.adapted_globalMap ℱ D hDinput hDl hDu).stronglyAdapted,
    (Reflection.adapted_globalRegulatorNet ℱ D hDinput hDl hDu).stronglyAdapted,
    hx0, hIa, hIm, hIc, hI2, hEq, ?_⟩
  intro T
  obtain ⟨H, hH, hI⟩ := hIt T
  refine ⟨H, hH, ?_⟩
  filter_upwards [hEq, hI] with ω he hi
  rw [he T, hx0 ω]
  linarith only [hi]

end InterlacingDiffusions.Stochastic
