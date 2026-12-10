module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorTransport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorMaximalStability

/-! One uncut scalar path family for all strict subintervals of a common
enclosing scale strip. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

/-- A common-basis family realizing the physical equation up to every
compact exit strictly inside the scale construction's enclosing strip. -/
structure FixedAnchorRawScalarFamily
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (A C : ℝ) where
  path : Ioo A C → ℝ≥0 → Ω → ℝ
  adapted : ∀ x, StronglyAdapted ℱ (path x)
  continuous_path : ∀ x ω, Continuous (fun t => path x t ω)
  initial : ∀ x ω, path x 0 ω = x.val
  stopped : ∀ (x : Ioo A C) (l u : ℝ), A < l → l < x.val → x.val < u → u < C →
    ∀ T : ℝ≥0, 0 < T →
      ∃ S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind
          (fun z => Real.sqrt (2*a z)) b l u x.val T,
        S.path = path x ∧
        ∃ N : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (N : ℝ)
  subsequence_uniform : ∀ (xs : ℕ → Ioo A C) (x : Ioo A C),
    Tendsto xs atTop (𝓝 x) → ∀ T : ℝ≥0,
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, ∀ ε > (0 : ℝ),
        ∀ᶠ n in atTop, ∀ t ≤ T, dist (path (xs (ns n)) t ω) (path x t ω) < ε

/-- Under precisely the local regularity condition (R), a common fixed anchor
gives a whole family on the supplied Brownian basis. The uncut path is used
on every interior prefix and satisfies compact-time subsequence stability. -/
theorem exists_fixedAnchor_rawScalarFamily
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (A C c : ℝ) (hAC : A < C) (hc : c ∈ I) (hI : Icc A C ⊆ I) :
    Nonempty (FixedAnchorRawScalarFamily P B hB ℱ hBa hind a b A C) := by
  obtain ⟨M⟩ := exists_regular_scale_model R A C c hAC hI hc
  let Z (y : ℝ) := (exists_global_scalar_bounded hB ℱ hBa hind hnull
    M.noise M.L M.D M.lip M.bound y).some
  let s := scalarScalePrimitive a b c 1
  let X := fun x : Ioo A C => fun t ω => M.inverse ((Z (s x.val)).path t ω)
  refine ⟨{
    path := X
    adapted := fun x t => M.smooth.continuous.comp_stronglyMeasurable ((Z (s x.val)).adapted t)
    continuous_path := fun x ω => M.smooth.continuous.comp ((Z (s x.val)).continuous_path ω)
    initial := ?_
    stopped := ?_
    subsequence_uniform := ?_ }⟩
  · intro x ω
    change M.inverse ((Z (s x.val)).path 0 ω) = _
    rw [(Z (s x.val)).initial]
    have hm := R.scalePrimitive_strictMonoOn hc (by norm_num : (0 : ℝ) < 1)
    have hx := hI ⟨x.property.1.le, x.property.2.le⟩
    have hA := hI ⟨le_rfl, hAC.le⟩
    have hC := hI ⟨hAC.le, le_rfl⟩
    rw [(M.inverse_eq _ ⟨(hm hA hx x.property.1).le, (hm hx hC x.property.2).le⟩).self_of_nhds]
    exact R.scaleInverse_scale hc (by norm_num) hx
  · intro x l u hAl hlx hxu huC T hT
    obtain ⟨S, hPath, _, N, hN⟩ := M.toStoppedAtAnchor R A l x.val u C c hc
      hAl hlx hxu huC hI T hT (Z (s x.val))
    exact ⟨S, hPath, N, hN⟩
  · intro xs x hx T
    have hInside : Ioo A C ⊆ I := fun y hy => hI ⟨hy.1.le, hy.2.le⟩
    have hScaled : Continuous (fun y : Ioo A C => s y.val) :=
      continuousOn_iff_continuous_domRestrict.mp
        ((R.scalePrimitive_contDiffOn hc 1).continuousOn.mono hInside)
    obtain ⟨ns, hns, hU⟩ := globalScalarSolutions_exists_seq_uniform_of_start
      M.lip Z M.D M.bound ((hScaled.tendsto x).comp hx) T
    let K : ℝ≥0 := M.C₁ + 1
    have hK : 0 < (K : ℝ) := by dsimp [K]; positivity
    have hLip : LipschitzWith K M.inverse := by
      apply lipschitzWith_of_nnnorm_deriv_le (M.smooth.differentiable (by norm_num))
      intro y
      have h : ‖deriv M.inverse y‖₊ ≤ M.C₁ := by exact_mod_cast M.first_bound y
      exact h.trans le_self_add
    refine ⟨ns, hns, ?_⟩
    filter_upwards [hU] with ω hω ε hε
    filter_upwards [hω (ε / K) (div_pos hε hK)] with n hn t ht
    calc
      dist (X (xs (ns n)) t ω) (X x t ω) ≤
          K * dist ((Z (s (xs (ns n)).val)).path t ω) ((Z (s x.val)).path t ω) :=
        hLip.dist_le_mul _ _
      _ < K * (ε / K) := mul_lt_mul_of_pos_left (hn t ht) hK
      _ = ε := by field_simp

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
