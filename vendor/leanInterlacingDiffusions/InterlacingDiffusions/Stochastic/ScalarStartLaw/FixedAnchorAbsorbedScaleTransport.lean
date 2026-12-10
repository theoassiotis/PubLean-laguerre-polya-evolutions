module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedPath
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorTransport
public import InterlacingDiffusions.Kernel.CoalescingPathMergeGlobal

/-! Order-preserving transport of the genuine absorbed scale paths back to
the original physical coefficients and spatial endpoints. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private theorem priorityCoalescingPath_apply_injective {Ω : Type*}
    (f : ℝ → ℝ) (hf : Function.Injective f)
    (X Y : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) (i : ℕ)
    (he : ∀ j ≤ i, ∀ t, Y j t ω = f (X j t ω)) :
    ∀ t, priorityCoalescingPath Y T i t ω = f (priorityCoalescingPath X T i t ω) := by
  classical
  induction i with
  | zero => exact he 0 le_rfl
  | succ i ih =>
    intro t
    have hPrev := ih (fun j hj => he j (hj.trans (Nat.le_succ _)))
    simp only [priorityCoalescingPath,mergeSecondPath]
    have hEq : ω ∈ pathMeetingEvent (priorityCoalescingPath Y T i) (Y (i+1)) (min t T) ↔
        ω ∈ pathMeetingEvent (priorityCoalescingPath X T i) (X (i+1)) (min t T) := by
      simp only [pathMeetingEvent,mem_ofPred_eq,hPrev,he _ le_rfl,hf.eq_iff]
    by_cases hω : ω ∈ pathMeetingEvent (priorityCoalescingPath X T i) (X (i+1)) (min t T)
    · rw [ite_eq_left (hEq.2 hω),ite_eq_left hω]
      exact hPrev t
    · rw [ite_eq_right (fun hy => hω (hEq.1 hy)),ite_eq_right hω]
      exact he _ le_rfl t

/-- Injective changes of state preserve every actual priority collision
and commute with the coalescing path evaluation. -/
theorem coalescingPaths_apply_injective {Ω : Type*} {n : ℕ}
    (f : ℝ → ℝ) (hf : Function.Injective f) (X : Fin n → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    coalescingPaths (fun i s ω => f (X i s ω)) t ω =
      fun i => f (coalescingPaths X t ω i) := by
  ext i
  apply priorityCoalescingPath_apply_injective f hf _ _ t ω i.val _ t
  intro j hj s
  have h : j < n := hj.trans_lt i.isLt
  simp only [finiteFreePathExtension,dite_eq_left h]

end InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

private def linearTailExtension (f : ℝ → ℝ) (l u : ℝ) (h : l ≤ u) (x : ℝ) : ℝ :=
  f (projIcc l u h x) + (x-(projIcc l u h x : ℝ))

/-- A continuous strictly increasing compact readout extends to a continuous
strictly increasing surjection of the real line using linear exterior
tails. Only its restriction to the segment is used on the absorbed paths. -/
private theorem exists_ordered_extension (f : ℝ → ℝ) (hf : Continuous f) (l u : ℝ)
    (h : l ≤ u) (hm : StrictMonoOn f (Icc l u)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧ Function.Surjective g ∧ EqOn g f (Icc l u) := by
  let g := linearTailExtension f l u h
  let p := fun x => (projIcc l u h x : ℝ)
  have hp : Continuous p := continuous_subtype_val.comp (LipschitzWith.projIcc h).continuous
  have hpeq x (hx : x ∈ Icc l u) : p x = x := by
    simp only [p, projIcc_of_mem h hx]
  have heq : EqOn g f (Icc l u) := by
    intro x hx
    change f (p x)+(x-p x) = f x
    rw [hpeq x hx,sub_self,add_zero]
  refine ⟨g,(hf.comp hp).add (continuous_id.sub hp),?_,?_,heq⟩
  · intro x y hxy
    have hp_le : p x ≤ p y := monotone_projIcc h hxy.le
    have hp_dist := (LipschitzWith.projIcc h).dist_le_mul y x
    change dist (p y) (p x) ≤ (1 : ℝ) * dist y x at hp_dist
    rw [one_mul,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy.le),
      abs_of_nonneg (sub_nonneg.mpr hp_le)] at hp_dist
    have hTail : x-p x ≤ y-p y := by linarith only [hp_dist]
    change f (p x)+(x-p x) < f (p y)+(y-p y)
    rcases eq_or_lt_of_le hp_le with he | hl
    · rw [he]
      exact add_lt_add_right (sub_lt_sub_right hxy _) _
    · exact add_lt_add_of_lt_of_le (hm (projIcc l u h x).property
        (projIcc l u h y).property hl) hTail
  · intro y
    by_cases hLeft : y < f l
    · let x := l+(y-f l)
      refine ⟨x,?_⟩
      have hx : x ≤ l := by dsimp [x]; linarith only [hLeft]
      change f (p x)+(x-p x) = y
      have hProj : p x = l := by simp only [p, projIcc_of_le_left h hx]
      rw [hProj]
      dsimp [x]
      ring
    · by_cases hRight : f u < y
      · let x := u+(y-f u)
        refine ⟨x,?_⟩
        have hx : u ≤ x := by dsimp [x]; linarith only [hRight]
        change f (p x)+(x-p x) = y
        have hProj : p x = u := by simp only [p, projIcc_of_right_le h hx]
        rw [hProj]
        dsimp [x]
        ring
      · obtain ⟨x,hx,he⟩ := intermediate_value_Icc h hf.continuousOn
          ⟨le_of_not_gt hLeft,le_of_not_gt hRight⟩
        exact ⟨x,(heq hx).trans he⟩

variable {a b : ℝ → ℝ} {I : Set ℝ} {A C c l u : ℝ}
  (R : ScalarDiffusionRegularOn a b I) (M : RegularScaleModel a b I A C c)
  (hc : c ∈ I) (hI : Icc A C ⊆ I)
  (hAl : A ≤ l) (hlu : l ≤ u) (huC : u ≤ C)

include R hc hI hAl hlu huC

theorem RegularScaleModel.inverse_scale_on_segment (x : ℝ) (hx : x ∈ Icc l u) :
    M.inverse (scalarScalePrimitive a b c 1 x) = x := by
  have hAC := hAl.trans (hlu.trans huC)
  have hxA : x ∈ Icc A C := (Icc_subset_Icc hAl huC) hx
  have hm := R.scalePrimitive_strictMonoOn hc (by norm_num : (0 : ℝ) < 1)
  have hSa := hm.monotoneOn (hI ⟨le_rfl,hAC⟩) (hI hxA) hxA.1
  have hSc := hm.monotoneOn (hI hxA) (hI ⟨hAC,le_rfl⟩) hxA.2
  rw [(M.inverse_eq _ ⟨hSa,hSc⟩).self_of_nhds]
  exact R.scaleInverse_scale hc (by norm_num) (hI hxA)

/-- The actual inverse scale admits a total ordered readout agreeing on the
closed scale band, so every physical real threshold has a unique preimage. -/
theorem RegularScaleModel.exists_ordered_absorbed_readout :
    ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧ Function.Surjective g ∧
      EqOn g M.inverse (Icc (scalarScalePrimitive a b c 1 l) (scalarScalePrimitive a b c 1 u)) := by
  let s := scalarScalePrimitive a b c 1
  have hSeg : Icc l u ⊆ I := (Icc_subset_Icc hAl huC).trans hI
  have hℓ := hSeg (left_mem_Icc.mpr hlu)
  have hU := hSeg (right_mem_Icc.mpr hlu)
  have hm := R.scalePrimitive_strictMonoOn hc (by norm_num : (0 : ℝ) < 1)
  apply exists_ordered_extension M.inverse M.smooth.continuous (s l) (s u)
    (hm.monotoneOn hℓ hU hlu)
  intro x hx y hy hxy
  have hImage := R.scalePrimitive_image_segment hc (by norm_num : (0 : ℝ) < 1) hlu hSeg
  obtain ⟨x₀,hx₀,rfl⟩ := hImage.symm ▸ hx
  obtain ⟨y₀,hy₀,rfl⟩ := hImage.symm ▸ hy
  rw [M.inverse_scale_on_segment R hc hI hAl hlu huC _ hx₀,
    M.inverse_scale_on_segment R hc hI hAl hlu huC _ hy₀]
  exact (hm.lt_iff_lt (hSeg hx₀) (hSeg hy₀)).mp hxy

omit hAl hlu huC in
/-- On every physical compact prefix the order-preserving scale readout
is the actual stopped physical SDE with its exit value retained. -/
theorem RegularScaleModel.toAbsorbedAtAnchor
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    (x : ℝ) (hAl' : A < l) (hlx : l < x) (hxu : x < u) (huC' : u < C)
    (T : ℝ≥0) (hT : 0 < T)
    (Z : GlobalScalarSolution P B hB ℱ hBa hind M.noise M.lip.continuous
      (scalarScalePrimitive a b c 1 x))
    (g : ℝ → ℝ)
    (hg : EqOn g M.inverse (Icc (scalarScalePrimitive a b c 1 l) (scalarScalePrimitive a b c 1 u))) :
    ∃ S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind
        (fun z => Real.sqrt (2 * a z)) b l u x T,
      (∀ ω t, t ≤ T →
        g (compactAbsorb Z.path (scalarScalePrimitive a b c 1 l)
          (scalarScalePrimitive a b c 1 u) t ω) =
        S.path (min (scalarInteriorExit S.path l u T ω) t) ω) ∧
      ∃ D : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (D : ℝ) := by
  let s := scalarScalePrimitive a b c 1
  obtain ⟨S,hPath,hClock,D,hBound⟩ :=
    M.toStoppedAtAnchor R A l x u C c hc hAl' hlx hxu huC' hI T hT Z
  have hSeg : Icc l u ⊆ I := (Icc_subset_Icc hAl'.le huC'.le).trans hI
  have hMono := R.scalePrimitive_strictMonoOn hc (by norm_num : (0 : ℝ) < 1)
  have hℓ := hSeg (left_mem_Icc.mpr (hlx.trans hxu).le)
  have hU := hSeg (right_mem_Icc.mpr (hlx.trans hxu).le)
  have hx := hSeg ⟨hlx.le,hxu.le⟩
  refine ⟨S,?_ ,D,hBound⟩
  intro ω t ht
  have h0 : Z.path 0 ω ∈ Icc (s l) (s u) := by
    rw [Z.initial]
    exact ⟨(hMono hℓ hx hlx).le,(hMono hx hU hxu).le⟩
  have hState := compactAbsorb_mem_Icc_of_initial_mem Z.path (s l) (s u) ω
    (Z.continuous_path ω) h0 t
  rw [hg hState, compactAbsorb_eq_at_cap Z.path _ _ ht ω, ← hClock ω, hPath]

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
