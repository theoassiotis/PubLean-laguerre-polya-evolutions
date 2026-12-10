module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKMKernel

/-! Joint measurability of the strict interior chamber transitions,
including the time-zero identity. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {I : Set ℝ} {n : ℕ} (p : (I × ScalarPositiveTime) → ℝ → ℝ)

/-- The positive-time chamber kernel and the time-zero identity together
form a single kernel on the product of the live state space and all times. -/
def lifetimeKMInteriorAllTimeKernel (hI : IsOpen I) :
    Kernel (interiorStrictChamber I n × ℝ≥0) (interiorStrictChamber I n) := by
  let X := interiorStrictChamber I n
  let S : Set (X × ℝ≥0) := {q | 0 < q.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_snd
  let j (q : S) : X × ScalarPositiveTime := (q.val.1,⟨q.val.2,q.property⟩)
  have hj : Measurable j := ((measurable_fst.comp measurable_subtype_coe).prodMk
    (measurable_snd.comp measurable_subtype_coe).subtype_mk)
  have hPos := (lifetimeKMInteriorPositiveKernel (n := n) p hI).measurable.comp hj
  have hZero : Measurable (fun q : (Sᶜ : Set (X × ℝ≥0)) => (Kernel.id : Kernel X X) q.val.1) :=
    Kernel.id.measurable.comp (measurable_fst.comp measurable_subtype_coe)
  refine ⟨fun q => lifetimeKMInteriorTransition p hI q.2 q.1, ?_⟩
  have he : (fun q : X × ℝ≥0 => lifetimeKMInteriorTransition p hI q.2 q.1) =
      (fun q => if h : 0 < q.2 then lifetimeKMInteriorPositiveKernel p hI (q.1,⟨q.2,h⟩)
        else (Kernel.id : Kernel X X) q.1) := by
    funext q
    by_cases hq : 0 < q.2
    · rw [dite_eq_left hq, lifetimeKMInteriorTransition_apply_pos p hI ⟨q.2,hq⟩]
    · rw [dite_eq_right hq, lifetimeKMInteriorTransition, dite_eq_right hq]
  rw [he]
  exact hPos.dite hZero hS

@[simp] theorem lifetimeKMInteriorAllTimeKernel_apply (hI : IsOpen I)
    (q : interiorStrictChamber I n × ℝ≥0) :
    lifetimeKMInteriorAllTimeKernel p hI q = lifetimeKMInteriorTransition p hI q.2 q.1 := rfl

theorem lifetimeKMInteriorAllTimeKernel_apply_zero (hI : IsOpen I)
    (x : interiorStrictChamber I n) :
    lifetimeKMInteriorAllTimeKernel (n := n) p hI (x,0) = Measure.dirac x := by
  rw [lifetimeKMInteriorAllTimeKernel_apply, lifetimeKMInteriorTransition_zero, Kernel.id_apply]

theorem lifetimeKMInteriorAllTimeKernel_apply_pos (hI : IsOpen I)
    (x : interiorStrictChamber I n) (t : ScalarPositiveTime) :
    lifetimeKMInteriorAllTimeKernel p hI (x,t.val) = lifetimeKMInteriorPositiveKernel p hI (x,t) := by
  rw [lifetimeKMInteriorAllTimeKernel_apply, lifetimeKMInteriorTransition_apply_pos]

section PhysicalRows

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {D : Fin n → ℝ≥0 → Ξ → ℝ} {𝒢 : Filtration ℝ≥0 mΞ}
  {hD : ∀ i, IsBrownianReal (D i) Q} {hDa : ∀ i, StronglyAdapted 𝒢 (D i)}
  {hindD : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => D i t ω-D i s ω) inferInstance) (𝒢 s) Q}
  {a b : ℝ → ℝ}

/-- A literal source path started in the strict chamber is live at zero,
and its ambient time-zero law is the initial Dirac measure. -/
theorem lifetimeCollisionKilledLaw_zero_of_strict
    (x : interiorStrictChamber I n) (L : ∀ i, ScalarInteriorExhaustion I (x.val i))
    (G : ∀ i, ScalarInteriorFamily Q (D i) (hD i) 𝒢 (hDa i) (hindD i) a b (L i)) :
    lifetimeCollisionKilledLaw Q (fun t ω i => (G i).path t ω) (fun i => (G i).lifetime) 0 =
      Measure.dirac x.val := by
  let X (t : ℝ≥0) (ω : Ξ) (i : Fin n) := (G i).path t ω
  have hX : X 0 = fun _ => x.val := funext fun ω => funext fun i => (G i).path_initial ω
  have hNo : collisionEvent X 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ω ⟨r,hr,hColl⟩
    have hr0 : r = 0 := nonpos_iff_eq_zero.mp hr
    subst r
    rw [hX] at hColl
    exact hColl x.property.1.injective
  have hLive : {ω | ∀ i, (0 : WithTop ℝ≥0) < (G i).lifetime ω} = univ :=
    eq_univ_of_forall fun ω i => (G i).lifetime_pos ω
  change Measure.map (X 0) (Q.restrict ((collisionEvent X 0)ᶜ ∩
    {ω | ∀ i, (0 : WithTop ℝ≥0) < (G i).lifetime ω})) = _
  rw [hNo,hLive,hX, compl_empty, inter_self, Measure.restrict_univ, Measure.map_const, measure_univ, one_smul]

/-- The all-time live-state kernel, mapped back to ambient space, is the
actual collision- and interior-lifetime-killed law at every observation. -/
theorem lifetimeKMInteriorAllTimeKernel_map_eq_of_regular
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
    {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hNull : ∀ N : Set Ξ, Q N=0 → MeasurableSet[𝒢 0] N)
    (hPaths : iIndepFun (fun i ω r => D i r ω) Q)
    (hVector : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω i => D i t ω-D i s ω) inferInstance) (𝒢 s) Q)
    (hp : Measurable (Function.uncurry p)) (hp0 : ∀ q z, 0 ≤ p q z)
    (hRows : ∀ q, F.kernel R (q.1,q.2.val) = volume.withDensity (fun z => ENNReal.ofReal (p q z)))
    (x : interiorStrictChamber I n) (t : ℝ≥0) (L : ∀ i, ScalarInteriorExhaustion I (x.val i))
    (G : ∀ i, ScalarInteriorFamily Q (D i) (hD i) 𝒢 (hDa i) (hindD i) a b (L i)) :
    (lifetimeKMInteriorAllTimeKernel p R.isOpen (x,t)).map Subtype.val =
      lifetimeCollisionKilledLaw Q (fun r ω i => (G i).path r ω) (fun i => (G i).lifetime) t := by
  by_cases ht : t = 0
  · subst t
    rw [lifetimeKMInteriorAllTimeKernel_apply_zero, Measure.map_dirac' measurable_subtype_coe,
      lifetimeCollisionKilledLaw_zero_of_strict x L G]
  let T : ScalarPositiveTime := ⟨t,pos_iff_ne_zero.mpr ht⟩
  have hLive := (lifetimeKMPositiveKernel_properties_of_regular p F R hc hnull hp hp0 hRows (x,T)).2.2
  have hLaw := (lifetimeKMPositiveKernel_eq_of_regular p F R hc hnull hNull hPaths hVector
    hp hp0 hRows (x,T) L G).2
  rw [lifetimeKMInteriorAllTimeKernel_apply_pos p R.isOpen x T,
    lifetimeKMInteriorPositiveKernel_map p R.isOpen (x,T) hLive]
  exact hLaw

end PhysicalRows

end InterlacingDiffusions.Stochastic.ScalarStartLaw
