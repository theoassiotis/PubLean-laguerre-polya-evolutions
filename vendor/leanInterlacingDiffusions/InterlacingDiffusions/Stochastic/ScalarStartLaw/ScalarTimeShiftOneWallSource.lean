module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallRestart
public import InterlacingDiffusions.Stochastic.CompactScalarRegularWall

/-! The compact one-wall strong Markov law under the original endpoint
coefficient hypotheses. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ} {isLower : Bool}

private theorem compactScalarOneWall_sourceLipschitz
    (R : ScalarDiffusionRegularOn a b I)
    (hlu : l < u) (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|) :
    ∃ Lσ : ℝ≥0, LipschitzOnWith Lσ (fun x => Real.sqrt (2*a x)) (Icc l u) ∧
      LipschitzOnWith L b (Icc l u) := by
  obtain ⟨Lσ,hσ⟩ := D.exists_lipschitzOn_sqrt_two_compact R isLower hlu hdom
  exact ⟨Lσ,hσ,(D.compact_coefficients R isLower hlu hdom L hb hρ hnoise).1⟩

/-- The actual compact killed family has a measurable start-time law
under source (R), (YW), and the selected regular endpoint (BC+). -/
theorem measurable_compactScalarOneWallKernel_of_bcPlus
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I)
    (hlu : l < u) (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (F : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind
      (fun z => Real.sqrt (2*a z)) b isLower l u (fun _ => x.1)) :
    Measurable (fun p : Icc l u × ℝ≥0 => compactScalarOneWallKernel F p.1 p.2) := by
  obtain ⟨Lσ,hσ,hb⟩ := compactScalarOneWall_sourceLipschitz R hlu D hdom L hb hρ hnoise
  exact measurable_compactScalarOneWallKernel hNull hlu Lσ L hσ hb F

/-- The actual compact reflected diffusion obeys the exact killed
strong Markov identity at any finite stopping time under source (R),
(YW), and the selected regular endpoint (BC+). -/
theorem compactScalarOneWall_stoppedFuture_eq_bind_of_bcPlus
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I)
    (hlu : l < u) (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (F : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind
      (fun z => Real.sqrt (2*a z)) b isLower l u (fun _ => x.1))
    (x : Icc l u) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    Measure.map (fun ω => (F x).path ω (r ω+t))
        (P.restrict (A ∩ {ω | ((r ω+t : ℝ≥0) : WithTop ℝ≥0) <
          compactScalarOneWallLifetime isLower l u (fun s ω => (F x).path ω s) ω})) =
      (Measure.map (fun ω => projIcc l u hlu.le ((F x).path ω (r ω)))
        (P.restrict (A ∩ {ω | (r ω : WithTop ℝ≥0) <
          compactScalarOneWallLifetime isLower l u (fun s ω => (F x).path ω s) ω}))).bind
        (fun y => compactScalarOneWallKernel F y t) := by
  obtain ⟨Lσ,hσ,hb⟩ := compactScalarOneWall_sourceLipschitz R hlu D hdom L hb hρ hnoise
  exact compactScalarOneWall_stoppedFuture_eq_bind hNull hlu Lσ L hσ hb F x hr t hA

end InterlacingDiffusions.Stochastic.ScalarStartLaw
