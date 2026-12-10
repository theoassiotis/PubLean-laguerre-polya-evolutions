module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeRestart
public import InterlacingDiffusions.Stochastic.ScalarOneWallAtomlessness

/-! Scalar consequences of the actual maximal one-wall restart law. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I)
  {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

include hNull R D hb hρ hnoise in
/-- Chapman–Kolmogorov for the actual maximal killed law on the
half-closed reflecting state space. -/
theorem law_add (x : ↑(insert wall I : Set ℝ)) (s t : ℝ≥0) :
    F.law x (s+t) =
      (F.law x s).bind (fun y => F.realStartKernel hNull R D L hb hρ hnoise (y,t)) := by
  have hs := isStoppingTime_const ℱ s
  have h := F.restart_of_finite_stoppingTime hNull R D L hb hρ hnoise x
    (r := fun _ => s) hs t (A := univ) MeasurableSet.univ
  simpa only [law,univ_inter] using h

include R D hb hρ hnoise in
/-- The actual killed marginal is identical for another maximal witness
on the same driving basis, independently of its artificial exhaustion. -/
theorem law_eq_of_same_basis
    (x : ↑(insert wall I : Set ℝ)) (t : ℝ≥0) {G : ScalarOneWallExhaustion I isLower wall}
    (Y : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b G (fun _ => x.1)) :
    F.law x t =
      Measure.map (Y.path t) (P.restrict {ω | (t : WithTop ℝ≥0) < Y.lifetime ω}) := by
  let X := F.actual x
  let S : Set Ω := {ω | (t : WithTop ℝ≥0) < X.lifetime ω}
  have he := X.path_push_lifetime_unique_of_bcPlus R D L hb hρ hnoise Y
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    X.lifetime_isStoppingTime.measurable'
  have hevent : S =ᵐ[P] {ω | (t : WithTop ℝ≥0) < Y.lifetime ω} := by
    filter_upwards [he] with ω hω
    change ((t : WithTop ℝ≥0) < X.lifetime ω) = ((t : WithTop ℝ≥0) < Y.lifetime ω)
    rw [hω.1]
  have hEq : X.path t =ᵐ[P.restrict S] Y.path t := (ae_restrict_iff' hS).mpr (by
    filter_upwards [he] with ω hω hsurv
    exact (hω.2 t hsurv).1)
  change Measure.map (X.path t) (P.restrict S) = _
  rw [Measure.map_congr hEq,Measure.restrict_congr_set hevent]

include R D in
/-- All positive-time surviving transition laws are atomless, including
at the physical reflecting endpoint. -/
theorem law_singleton_eq_zero (x : ↑(insert wall I : Set ℝ)) {t : ℝ≥0}
    (ht : 0 < t) (y : ℝ) : F.law x t {y} = 0 :=
  (F.actual x).fixedTime_singleton_zero_before_lifetime_of_bcPlus R D ht y

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
