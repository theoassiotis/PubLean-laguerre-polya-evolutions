module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.KillingComparison
public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.LifetimeWeakLaw

/-! A common spatial exhaustion yields measurable actual lifetime laws.
Each start uses the tail containing it, and nested prefix comparisons
relate that path construction to the single sequence of measurable laws. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ}

theorem stage_inside {E : ScalarInteriorExhaustion I c} {x : ℝ} {n m : ℕ}
    (h : n ≤ m) (hx : x ∈ Ioo (E.lower n) (E.upper n)) :
    x ∈ Ioo (E.lower m) (E.upper m) :=
  ⟨(E.lower_antitone h).trans_lt hx.1, hx.2.trans_le (E.upper_monotone h)⟩

/-- Reindex the same compact intervals at a start lying in stage N. -/
def exhaustionAtStart (E : ScalarInteriorExhaustion I c) {x : ℝ} (N : ℕ)
    (hx : x ∈ Ioo (E.lower N) (E.upper N)) : ScalarInteriorExhaustion I x where
  lower n := E.lower (max n N)
  upper n := E.upper (max n N)
  lower_antitone := fun _ _ h => E.lower_antitone (max_le_max_right N h)
  upper_monotone := fun _ _ h => E.upper_monotone (max_le_max_right N h)
  lower_initial _ := (stage_inside (le_max_right _ _) hx).1
  upper_initial _ := (stage_inside (le_max_right _ _) hx).2
  inside n := E.inside (max n N)
  covers y hy := by
    obtain ⟨n, hn⟩ := E.covers y hy
    exact ⟨n, stage_inside (le_max_left _ _) hn⟩

variable (E : ScalarInteriorExhaustion I c)
    (G : ∀ n, CompactScalarKernelFamily a b (E.lower n) (E.upper n)
      (scalarInteriorHorizon n) hB ℱ hBa hind)

open Classical in
/-- Extend each actual compact killed marginal by zero at starts outside
that stage. The state input lies in I throughout. -/
def stageLaw (n : ℕ) (q : I × ℝ≥0) : Measure ℝ :=
  if h : q.1.val ∈ Ioo (E.lower n) (E.upper n) then
    (G n).kernel (⟨q.1.val,h⟩,q.2)
  else 0

theorem stageLaw_measurable (n : ℕ) : Measurable (stageLaw E G n) := by
  classical
  let D : Set (I × ℝ≥0) := {q | q.1.val ∈ Ioo (E.lower n) (E.upper n)}
  have hD : MeasurableSet D :=
    measurableSet_Ioo.preimage (measurable_subtype_coe.comp measurable_fst)
  let f : D → Ioo (E.lower n) (E.upper n) × ℝ≥0 :=
    fun q => (⟨q.val.1.val,q.property⟩,q.val.2)
  have hf : Measurable f := by
    have hx : Measurable (fun q : D => q.val.1.val) :=
      measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)
    exact hx.subtype_mk.prodMk (measurable_snd.comp measurable_subtype_coe)
  exact ((G n).kernel.measurable.comp hf).dite
    (g := fun _ => (0 : Measure ℝ)) measurable_const hD

/-- The common measurable stages recover the literal lifetime law of any
same-basis family on the corresponding tail. The two comparisons allow
different caps at matched spatial intervals. -/
theorem killedLaw_eq_iSup_stageLaw (R : ScalarDiffusionRegularOn a b I)
    (x : I) (N : ℕ) (hx : x.val ∈ Ioo (E.lower N) (E.upper N))
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b (exhaustionAtStart E N hx))
    (t : ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    F.killedLaw t S = ⨆ n, stageLaw E G n (x,t) S := by
  classical
  rw [F.killedLaw_apply_eq_iSup t hS]
  apply le_antisymm
  · apply iSup_le
    intro n
    let m := max n N
    have hx' : x.val ∈ Ioo (E.lower m) (E.upper m) := stage_inside (le_max_right _ _) hx
    have hle := killedLaw_mono_of_nested R le_rfl hx'.2 hx'.1 le_rfl (E.inside m)
      (scalarInteriorHorizon_pos n) (scalarInteriorHorizon_pos m)
      (scalarInteriorHorizon_monotone (le_max_left n N)) (F.prefix_data n)
      ((G m).stopped ⟨x.val,hx'⟩) (F.noise_cap n) ((G m).cap ⟨x.val,hx'⟩)
      (F.noise_bound n) ((G m).bounded ⟨x.val,hx'⟩) t
    apply (hle S).trans
    apply le_iSup_of_le m
    rw [stageLaw, dite_eq_left hx', CompactScalarKernelFamily.kernel_apply]
  · apply iSup_le
    intro n
    by_cases hn : x.val ∈ Ioo (E.lower n) (E.upper n)
    · simp only [stageLaw, dite_eq_left hn, CompactScalarKernelFamily.kernel_apply]
      apply le_iSup_of_le n
      have hnm : n ≤ max n N := le_max_left _ _
      exact killedLaw_mono_of_nested R (E.lower_antitone hnm) hn.2 hn.1
        (E.upper_monotone hnm) (E.inside (max n N))
        (scalarInteriorHorizon_pos n) (scalarInteriorHorizon_pos n) le_rfl
        ((G n).stopped ⟨x.val,hn⟩) (F.prefix_data n) ((G n).cap ⟨x.val,hn⟩)
        (F.noise_cap n) ((G n).bounded ⟨x.val,hn⟩) (F.noise_bound n) t S
    · simp [stageLaw, hn]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
