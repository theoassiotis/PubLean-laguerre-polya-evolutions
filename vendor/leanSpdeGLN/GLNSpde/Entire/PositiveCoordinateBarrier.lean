module

public import GLNSpde.Entire.PositiveTopBarrier
public import GLNSpde.Finite.GLGapLyapunovDrift
public import GLNSpde.Finite.StrictGLStrongPhysical

/-! The particle positivity step of the double induction in Proposition 2.5.
A preceding relative gap bounds the negative terms of the logarithmic drift,
so a scalar Wiener lower bound works uniformly in the finite rank. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace InterlacingDiffusions
open scoped Topology NNReal ENNReal

namespace GLNSpde
open Draft

private instance : PseudoMetrizableSpace UpsilonPlus :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : UpsilonPlus → PositiveData)).isInducing.pseudoMetrizableSpace

def glPositiveCoordinate (i : ℕ) : C(UpsilonPlus, ℝ) :=
  ⟨fun v => v.val.1 i, (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)⟩

/-- An adjacent margin controls all the labels preceding the lower particle. -/
def glPrecedingGapMargin (k : ℕ) (δ : ℝ) : C(UpsilonPlus, ℝ) :=
  (1 - δ) • glPositiveCoordinate k - glPositiveCoordinate (k+1)

def glCoordinateBelowWithGap (k : ℕ) (T : Time) (δ r : ℝ) : Set (Path UpsilonPlus) :=
  {p | (∃ t : Icc (0 : Time) T, (p t.val).val.1 (k+1) < r) ∧
    ∀ t ≤ T, 0 < glPrecedingGapMargin k δ (p t)}

theorem isOpen_glCoordinateBelowWithGap (k : ℕ) (T : Time) (δ r : ℝ) :
    IsOpen (glCoordinateBelowWithGap k T δ r) := by
  let A : Set (Path UpsilonPlus) := {p | ∃ t : Icc (0 : Time) T, (p t.val).val.1 (k+1) < r}
  have hA : IsOpen A := by
    dsimp [A]
    rw [ofPred_exists]
    apply isOpen_iUnion
    intro t
    exact isOpen_lt ((glPositiveCoordinate (k+1)).continuous.comp (continuous_eval_const t.val))
      continuous_const
  let B : Set (Path UpsilonPlus) := {p | ∀ t ≤ T, 0 < glPrecedingGapMargin k δ (p t)}
  have hB : IsOpen B := by
    have he : B = (fun p => (glPrecedingGapMargin k δ).comp p) ⁻¹'
        {f : Path ℝ | MapsTo f (Icc (0 : Time) T) (Ioi 0)} := by
      ext p
      change (∀ t ≤ T, 0 < glPrecedingGapMargin k δ (p t)) ↔ _
      exact ⟨fun h _ ht => h _ ht.2, fun h t ht => h ⟨by positivity, ht⟩⟩
    rw [he]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Ioi).preimage
      (ContinuousMap.continuous_postcomp _)
  exact hA.inter hB

/-- Pathwise geometric lower bound for one finite particle over any
interval where its earlier relative gaps stay at least δ. -/
theorem strictCanonicalLog_coordinate_lower_of_gaps (θ : ℝ) {N : ℕ}
    (p : StrictLogPathSpace N) (i : Fin N) (t : Time) {δ : ℝ} (hδ : 0 < δ)
    (hprev : ∀ r ≤ t, ∀ j : Fin N, j < i → δ ≤
      1 - (expReverseRow (strictLogPath p r)).val.val i /
          (expReverseRow (strictLogPath p r)).val.val j) :
    Real.exp ((strictLogPath p 0).val i.rev) *
      Real.exp (strictCanonicalLogDriver θ t p i.rev +
        ((θ - 1) / 2 - (i.val : ℝ) / δ) * (t : ℝ)) ≤
      Real.exp ((strictLogPath p t).val i.rev) := by
  let d := (θ - 1) / 2 - (i.val : ℝ) / δ
  have hD (r : Time) (hr : r ≤ t) : d ≤ glLogParticleDrift θ (strictLogPath p r).val i.rev := by
    let a := strictLogPath p r
    have h := glLogPhysicalDrift_lower_of_relativeGaps θ (expReverseRow a) i hδ (hprev r hr)
    have he : glFiniteDrift θ (expReverseRow a).val.val i /
        (expReverseRow a).val.val i - 1 / 2 = glLogParticleDrift θ a.val i.rev := by
      rw [glFiniteDrift_expReverse]
      change Real.exp (a.val i.rev) * (glLogParticleDrift θ a.val i.rev + 1/2) /
        Real.exp (a.val i.rev) - 1/2 = _
      rw [mul_comm (Real.exp _), mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
      ring
    exact h.trans_eq he
  have hc : Continuous (fun r : ℝ => glLogParticleDrift θ (strictLogPath p r.toNNReal).val i.rev) :=
    ((continuous_glLogParticleDrift_strict θ i.rev).comp (strictLogPath p).continuous).comp continuous_real_toNNReal
  have hmono := intervalIntegral.integral_mono_on t.coe_nonneg
    (intervalIntegrable_const (c := d)) (hc.intervalIntegrable (μ := volume) 0 t)
    (fun r hr => hD r.toNNReal (by
      have hrt := Real.toNNReal_le_toNNReal hr.2
      simpa only [Real.toNNReal_coe] using hrt))
  have hle : d * (t : ℝ) ≤ timeIntegral (fun r => glLogParticleDrift θ (strictLogPath p r).val i.rev) t := by
    simpa only [timeIntegral, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmono
  have h := strictCanonicalLogDriver_equation θ p i.rev t
  rw [strictCanonicalLogDriver_zero, Pi.zero_apply, sub_zero] at h
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change (strictLogPath p 0).val i.rev + (strictCanonicalLogDriver θ t p i.rev + d*(t:ℝ)) ≤ _
  linarith

theorem glFiniteEnhancedRow_coordinate {N : ℕ} (x : WPlus N) (i : Fin N) :
    (glFiniteEnhancedRow x).val.1 i.val = x.val i / (N : ℝ) := by
  change zeroPad (scaledRow x.val) i.val = _
  rw [zeroPad, dite_eq_left i.isLt]
  rfl

set_option maxHeartbeats 950000 in
/-- Reaching a small value while the preceding relative gap remains open
has a scalar Wiener upper bound independent of the upper rank. -/
theorem glFiniteEnhancedLaw_coordinate_lowerTail (θ : ℝ) {n : ℕ}
    (x : StrictWPlus (n+1)) (k : ℕ) (hk : k+1 < n+1) (T : Time) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) (r : ℝ) {c : ℝ}
    (hc : c ≤ x.val.val ⟨k+1, hk⟩ / ((n+1 : ℕ) : ℝ)) :
    (glFiniteEnhancedLaw (closedGLFiniteLaw θ x.val) : Measure (Path UpsilonPlus))
      (glCoordinateBelowWithGap k T δ r) ≤
    (interiorBridgeWienerLaw : Measure (Path ℝ))
      (glWienerBelow (θ - 2 * ((k+1 : ℕ) : ℝ) / δ) c T r) := by
  let a := (positiveLogChamberHomeomorph (n+1)).symm x
  let μ := strictLogPathMeasure θ a
  let Y (p : StrictLogPathSpace (n+1)) := expReverseLogPath (strictLogPath p)
  let B : Fin (n+1) → StrictLogPathSpace (n+1) → Path ℝ :=
    vectorBrownianPath (strictCanonicalLogDriver θ) (strictCanonicalLogDriver_continuous θ)
  let i : Fin (n+1) := ⟨k+1, hk⟩
  let j : Fin (n+1) := ⟨k, (Nat.lt_succ_self k).trans hk⟩
  have hB := strictCanonicalLogDriver_isBrownianFamily θ a
  have hb : μ.map (B i.rev) = (interiorBridgeWienerLaw : Measure (Path ℝ)) :=
    (brownianContinuousPathLaw_unique (hB.2.2.1 i.rev) (constructedLogBrownianDriver_brownian 1 0)
      (hB.1 i.rev) (measurable_constructedLogDriverPath 1 0)).trans (constructedLogDriverPath_map_wiener 0)
  have hY : Measurable Y := (measurable_expReverseLogPath _).comp strictLogPath_measurable
  rw [closedGLFiniteLaw_eq_strict]
  change ((μ.map Y).map glFiniteEnhancedPath) (glCoordinateBelowWithGap k T δ r) ≤ _
  rw [Measure.map_map continuous_glFiniteEnhancedPath.measurable hY, Measure.map_apply
    (continuous_glFiniteEnhancedPath.measurable.comp hY)
    (isOpen_glCoordinateBelowWithGap k T δ r).measurableSet,
    ← hb, Measure.map_apply (hB.1 i.rev) (isOpen_glWienerBelow _ _ _ _).measurableSet]
  have hinit : ∀ᵐ p ∂μ, strictLogPath p 0 = a := strictLogPath_initial θ a
  have hN : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  apply measure_mono_ae
  filter_upwards [hinit] with p hp
  rintro ⟨⟨t, ht⟩, hgap⟩
  have hprev (s : Time) (hs : s ≤ t.val) (l : Fin (n+1)) (hl : l < i) :
      δ ≤ 1 - (expReverseRow (strictLogPath p s)).val.val i /
        (expReverseRow (strictLogPath p s)).val.val l := by
    let z := expReverseRow (strictLogPath p s)
    have hg := hgap s (hs.trans t.property.2)
    change 0 < (1-δ) * (glFiniteEnhancedRow z.val).val.1 j.val -
      (glFiniteEnhancedRow z.val).val.1 i.val at hg
    rw [glFiniteEnhancedRow_coordinate _ j, glFiniteEnhancedRow_coordinate _ i] at hg
    have hj : z.val.val j ≤ z.val.val l := z.val.property.1 (by
      change l.val ≤ k
      change l.val < k+1 at hl
      omega)
    have hg' : z.val.val i < (1-δ) * z.val.val j := by
      rw [← mul_div_assoc, sub_pos] at hg
      exact (div_lt_div_iff_of_pos_right hN).mp hg
    have hi : z.val.val i / z.val.val l < 1-δ :=
      (div_lt_iff₀ (z.property.2 l)).mpr (hg'.trans_le
        (mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hδ₁.le)))
    linarith only [hi]
  have h := strictCanonicalLog_coordinate_lower_of_gaps θ p i t.val hδ hprev
  rw [hp] at h
  have hx : Real.exp (a.val i.rev) = x.val.val i := by
    have he : expReverseRow a = x := (positiveLogChamberHomeomorph (n+1)).apply_symm_apply x
    exact congrArg (fun z : StrictWPlus (n+1) => z.val.val i) he
  rw [hx] at h
  refine ⟨t, lt_of_le_of_lt ?_ ht⟩
  have hd : ((θ - 2 * ((k+1 : ℕ) : ℝ) / δ) - 1) / 2 =
      (θ - 1) / 2 - (i.val : ℝ) / δ := by dsimp [i]; ring
  change c * Real.exp (strictCanonicalLogDriver θ t.val p i.rev +
    ((θ - 2 * ((k+1 : ℕ) : ℝ) / δ - 1) / 2) * (t.val : ℝ)) ≤
    (glFiniteEnhancedRow ((Y p) t.val)).val.1 i.val
  rw [hd, glFiniteEnhancedRow_coordinate]
  change _ ≤ Real.exp ((strictLogPath p t.val).val i.rev) / ((n+1 : ℕ) : ℝ)
  apply (le_div_iff₀ hN).mpr
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ hN).mp hc) (Real.exp_pos _).le).trans h

set_option maxHeartbeats 1300000 in
/-- On the enhanced GL path limit, separation from the preceding particle
at all times implies positivity of this coordinate at all times, provided
it is initially positive. This is the positivity half of the rank induction. -/
theorem glEnhancedPathLimit_coordinate_pos_of_precedingGap (θ : ℝ) {X : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit (fun _ => closedGLFiniteLaw θ) X) (v : UpsilonPlus)
    (k : ℕ) (hv : 0 < v.val.1 (k+1))
    (hprev : ∀ᵐ p ∂(X v : Measure (Path UpsilonPlus)), ∀ t : Time,
      (p t).val.1 (k+1) < (p t).val.1 k) :
    ∀ᵐ p ∂(X v : Measure (Path UpsilonPlus)), ∀ t : Time, 0 < (p t).val.1 (k+1) := by
  obtain ⟨a, ha⟩ := exists_strictGLApproximation v
  obtain ⟨μ, hgraph, hμ⟩ := hX v (fun n => (a n).val) ha
  have hμ' : Tendsto (fun n => glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n).val)) atTop (𝓝 (X v)) :=
    hμ.congr fun n => (glFiniteEnhancedLaw_graph_iff _ _).mp (hgraph n)
  let c := v.val.1 (k+1) / 2
  have hc : 0 < c := half_pos hv
  have hinit : ∀ᶠ n : ℕ in atTop, c < (glFiniteEnhancedRow (a n).val).val.1 (k+1) := by
    have h := (((continuous_apply (k+1)).comp continuous_fst).tendsto v.val).comp ha
    exact h.eventually (Ioi_mem_nhds (half_lt_self hv : c < v.val.1 (k+1)))
  have hT (T : Time) (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ < 1) :
      ∀ᵐ p ∂(X v : Measure (Path UpsilonPlus)),
        (∀ s ≤ T, 0 < glPrecedingGapMargin k δ (p s)) →
          ∀ s ≤ T, 0 < (p s).val.1 (k+1) := by
    let E := {p : Path UpsilonPlus | (∃ t ≤ T, (p t).val.1 (k+1) ≤ 0) ∧
        ∀ t ≤ T, 0 < glPrecedingGapMargin k δ (p t)}
    let η := θ - 2 * ((k+1 : ℕ) : ℝ) / δ
    have hE (l : ℕ) : (X v : Measure (Path UpsilonPlus)) E ≤
        (interiorBridgeWienerLaw : Measure (Path ℝ)) (glWienerBelow η c T ((l : ℝ)+1)⁻¹) := by
      let r := ((l : ℝ) + 1)⁻¹
      have hr : 0 < r := by dsimp [r]; positivity
      have hsub : E ⊆ glCoordinateBelowWithGap k T δ r := by
        rintro p ⟨⟨t, ht, ht0⟩, hg⟩
        exact ⟨⟨⟨t, by positivity, ht⟩, ht0.trans_lt hr⟩, hg⟩
      refine (measure_mono hsub).trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ'
        (isOpen_glCoordinateBelowWithGap k T δ r)).trans ?_)
      apply liminf_le_of_le (hf := ⟨0, Eventually.of_forall fun _ => bot_le⟩)
      intro b hb
      obtain ⟨n, hn₁, hn₂, hn₃⟩ := (hb.and (hinit.and (eventually_ge_atTop (k+1)))).exists
      have hn : k+1 < n+1 := Nat.lt_succ_of_le hn₃
      have hrow : c ≤ (a n).val.val ⟨k+1, hn⟩ / ((n+1 : ℕ) : ℝ) := by
        rw [← glFiniteEnhancedRow_coordinate (a n).val ⟨k+1, hn⟩]
        exact hn₂.le
      exact hn₁.trans (glFiniteEnhancedLaw_coordinate_lowerTail θ (a n) k hn T hδ hδ₁ r hrow)
    have hz : (X v : Measure (Path UpsilonPlus)) E = 0 :=
      le_antisymm ((le_iInf hE).trans_eq (glWienerBelow_iInf_zero η c T hc)) bot_le
    have hne : ∀ᵐ p ∂(X v : Measure (Path UpsilonPlus)), p ∉ E := by
      apply ae_iff.mpr
      convert hz using 2
      ext p
      exact not_not
    exact hne.mono fun p hp hg t ht => lt_of_not_ge (fun h => hp ⟨⟨t, ht, h⟩, hg⟩)
  let δ (j : ℕ) : ℝ := ((j : ℝ) + 2)⁻¹
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδ₁ (j : ℕ) : δ j < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) j] : 1 < (j : ℝ) + 2)
  filter_upwards [hprev, ae_all_iff.mpr (fun T : ℕ => ae_all_iff.mpr fun j : ℕ => hT T (δ j) (hδ j) (hδ₁ j))]
    with p hp hsafe t
  obtain ⟨T, hTt⟩ := exists_nat_ge t
  let f (s : Time) := (p s).val.1 k - (p s).val.1 (k+1)
  have hf : Continuous f := ((glPositiveCoordinate k).continuous.comp p.continuous).sub
    ((glPositiveCoordinate (k+1)).continuous.comp p.continuous)
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_forall_le' (s := Icc (0 : Time) (T : Time))
    hf.continuousOn (a := (0 : ℝ)) (fun s _ => sub_pos.mpr (hp s))
  obtain ⟨M, hM⟩ := (isCompact_Icc.image
    (s := Icc (0 : Time) (T : Time)) ((glPositiveCoordinate k).continuous.comp p.continuous)).bddAbove
  let U := max 0 M + 1
  have hU : 0 < U := by dsimp [U]; positivity
  obtain ⟨j, hj⟩ := exists_nat_gt (U / m)
  have hsmall : δ j * U < m := by
    have hden : 0 < (j : ℝ) + 2 := by positivity
    change ((j : ℝ) + 2)⁻¹ * U < m
    rw [← div_eq_inv_mul]
    apply (div_lt_iff₀ hden).mpr
    have hj' := (div_lt_iff₀ hm).mp hj
    nlinarith only [hj', hm]
  apply hsafe T j _ t hTt
  intro s hs
  have hi : s ∈ Icc (0 : Time) (T : Time) := ⟨by positivity, hs⟩
  have hup : (p s).val.1 k ≤ U := (hM (mem_image_of_mem _ hi)).trans (by
    dsimp [U]; linarith [le_max_right 0 M])
  have ht : δ j * (p s).val.1 k < m :=
    (mul_le_mul_of_nonneg_left hup (hδ j).le).trans_lt hsmall
  have hb := hmin s hi
  change 0 < (1 - δ j) * (p s).val.1 k - (p s).val.1 (k+1)
  dsimp [f] at hb
  nlinarith only [ht, hb]

end GLNSpde
