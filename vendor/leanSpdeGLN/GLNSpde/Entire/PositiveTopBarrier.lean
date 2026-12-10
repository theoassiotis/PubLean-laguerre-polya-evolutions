module

public import GLNSpde.Entire.PositiveEnhancedLaw
public import GLNSpde.Finite.StrictGLInfinity
public import GLNSpde.Finite.LogInteriorBridgeWiener
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The top-coordinate positivity step of the double induction in
Proposition 2.5 and ISDE Theorem 4.3. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace InterlacingDiffusions
open scoped Topology NNReal ENNReal

namespace GLNSpde
open Draft

private instance : PseudoMetrizableSpace UpsilonPlus :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : UpsilonPlus → PositiveData)).isInducing.pseudoMetrizableSpace

def glTopBelow (T : Time) (r : ℝ) : Set (Path UpsilonPlus) :=
  {p : Path UpsilonPlus | ∃ t : Icc (0 : Time) T, (p t.val).val.1 0 < r}

private theorem isOpen_glTopBelow (T : Time) (r : ℝ) : IsOpen (glTopBelow T r) := by
  change IsOpen {p : Path UpsilonPlus | ∃ t : Icc (0 : Time) T, (p t.val).val.1 0 < r}
  rw [ofPred_exists]
  apply isOpen_iUnion
  intro t
  exact isOpen_lt (((continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)).comp
    (continuous_eval_const t.val)) continuous_const

def glWienerBelow (θ c : ℝ) (T : Time) (r : ℝ) : Set (Path ℝ) :=
  {b : Path ℝ | ∃ t : Icc (0 : Time) T, c * Real.exp (b t.val + ((θ - 1) / 2) * (t.val : ℝ)) < r}

theorem isOpen_glWienerBelow (θ c : ℝ) (T : Time) (r : ℝ) : IsOpen (glWienerBelow θ c T r) := by
  change IsOpen {b : Path ℝ | ∃ t : Icc (0 : Time) T, c * Real.exp (b t.val + ((θ - 1) / 2) * (t.val : ℝ)) < r}
  rw [ofPred_exists]
  apply isOpen_iUnion
  intro t
  exact isOpen_lt (continuous_const.mul (Real.continuous_exp.comp
    ((continuous_eval_const t.val).add continuous_const))) continuous_const

set_option maxHeartbeats 750000 in
/-- Dominate the lower tail of the largest normalized finite coordinate by
a single rank-independent Wiener path below a geometric threshold. -/
theorem glFiniteEnhancedLaw_largest_lowerTail (θ : ℝ) {n : ℕ}
    (x : StrictWPlus (n + 1)) (T : Time) (r : ℝ) {c : ℝ}
    (hc : c ≤ x.val.val 0 / ((n + 1 : ℕ) : ℝ)) :
    (glFiniteEnhancedLaw (closedGLFiniteLaw θ x.val) : Measure (Path UpsilonPlus)) (glTopBelow T r) ≤
      (interiorBridgeWienerLaw : Measure (Path ℝ)) (glWienerBelow θ c T r) := by
  let y := (positiveLogChamberHomeomorph (n+1)).symm x
  let μ := strictLogPathMeasure θ y
  let Y (p : StrictLogPathSpace (n + 1)) := expReverseLogPath (strictLogPath p)
  let B : Fin (n + 1) → StrictLogPathSpace (n + 1) → Path ℝ :=
    vectorBrownianPath (strictCanonicalLogDriver θ) (strictCanonicalLogDriver_continuous θ)
  let i := (0 : Fin (n + 1)).rev
  have hB := strictCanonicalLogDriver_isBrownianFamily θ y
  have hb : μ.map (B i) = (interiorBridgeWienerLaw : Measure (Path ℝ)) :=
    (brownianContinuousPathLaw_unique (hB.2.2.1 i) (constructedLogBrownianDriver_brownian 1 0)
      (hB.1 i) (measurable_constructedLogDriverPath 1 0)).trans (constructedLogDriverPath_map_wiener 0)
  have hY : Measurable Y := (measurable_expReverseLogPath _).comp strictLogPath_measurable
  rw [closedGLFiniteLaw_eq_strict]
  change ((μ.map Y).map glFiniteEnhancedPath) (glTopBelow T r) ≤ _
  rw [Measure.map_map continuous_glFiniteEnhancedPath.measurable hY, Measure.map_apply
    (continuous_glFiniteEnhancedPath.measurable.comp hY) (isOpen_glTopBelow T r).measurableSet,
    ← hb, Measure.map_apply (hB.1 i) (isOpen_glWienerBelow θ c T r).measurableSet]
  have hinit : ∀ᵐ p ∂μ, strictLogPath p 0 = y := strictLogPath_initial θ y
  apply measure_mono_ae
  filter_upwards [hinit] with p hp
  rintro ⟨t, ht⟩
  have h := strictCanonicalLog_largestPhysical_lower θ p t.val
  rw [hp] at h
  have hx : Real.exp (y.val i) = x.val.val 0 := by
    have he : expReverseRow y = x := (positiveLogChamberHomeomorph (n + 1)).apply_symm_apply x
    exact congrArg (fun z : StrictWPlus (n + 1) => z.val.val 0) he
  rw [hx] at h
  refine ⟨t, lt_of_le_of_lt ?_ ht⟩
  change c * Real.exp (strictCanonicalLogDriver θ t.val p i + ((θ - 1) / 2) * (t.val : ℝ)) ≤
    zeroPad (scaledRow ((Y p) t.val).val) 0
  rw [zeroPad, dite_eq_left (Nat.zero_lt_succ n)]
  change _ ≤ Real.exp ((strictLogPath p t.val).val i) / ((n+1 : ℕ) : ℝ)
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mpr
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hc) (Real.exp_pos _).le).trans h

theorem glWienerBelow_iInf_zero (θ c : ℝ) (T : Time) (hc : 0 < c) :
    (⨅ k : ℕ, (interiorBridgeWienerLaw : Measure (Path ℝ))
      (glWienerBelow θ c T ((k : ℝ) + 1)⁻¹)) = 0 := by
  let μ := (interiorBridgeWienerLaw : Measure (Path ℝ))
  let S (k : ℕ) := glWienerBelow θ c T ((k : ℝ) + 1)⁻¹
  have hS : Antitone S := by
    intro j k hjk p hp
    obtain ⟨t, ht⟩ := hp
    exact ⟨t, ht.trans_le (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1))⟩
  rw [show (⨅ k, μ (S k)) = _ from (hS.measure_iInter
    (fun _ => (isOpen_glWienerBelow _ _ _ _).measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩).symm]
  have he : (⋂ k, S k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    let f (t : Time) := c * Real.exp (p t + ((θ - 1) / 2) * (t : ℝ))
    have hf : Continuous f := continuous_const.mul (Real.continuous_exp.comp
      (p.continuous.add (continuous_const.mul NNReal.continuous_coe)))
    obtain ⟨m, hm, hb⟩ := isCompact_Icc.exists_forall_le' (s := Icc (0 : Time) T)
      hf.continuousOn (a := (0 : ℝ)) (fun t _ => mul_pos hc (Real.exp_pos _))
    obtain ⟨k, hk⟩ := exists_nat_gt (m⁻¹ : ℝ)
    have hkm : ((k : ℝ) + 1)⁻¹ ≤ m := by
      have hcK : m⁻¹ ≤ (k : ℝ) + 1 := by linarith
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hm) hcK
    obtain ⟨t, ht⟩ := mem_iInter.mp hp k
    exact (not_lt_of_ge ((hb t.val t.property).trans' hkm)) ht
  rw [he, measure_empty]

set_option maxHeartbeats 1000000 in
/-- Base positivity in the source double induction, conditional only on
the enhanced path limit. The largest coordinate is strictly positive at
all times on one event whenever it is initially positive. -/
theorem glEnhancedPathLimit_largest_pos (θ : ℝ) {X : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit (fun _ => closedGLFiniteLaw θ) X) (v : UpsilonPlus)
    (hv : 0 < v.val.1 0) :
    ∀ᵐ p ∂(X v : Measure (Path UpsilonPlus)), ∀ t : Time, 0 < (p t).val.1 0 := by
  obtain ⟨a, ha⟩ := exists_strictGLApproximation v
  obtain ⟨μ, hgraph, hμ⟩ := hX v (fun n => (a n).val) ha
  have hμ' : Tendsto (fun n => glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n).val)) atTop (𝓝 (X v)) :=
    hμ.congr fun n => (glFiniteEnhancedLaw_graph_iff _ _).mp (hgraph n)
  let c := v.val.1 0 / 2
  have hc : 0 < c := half_pos hv
  have h0 : Tendsto (fun n => (a n).val.val 0 / ((n+1 : ℕ) : ℝ)) atTop (𝓝 (v.val.1 0)) := by
    have h := (((continuous_apply 0).comp continuous_fst).tendsto v.val).comp ha
    convert h using 1
    · funext n
      simp only [Function.comp_def, positiveEmbedding, zeroPad, scaledRow, dite_eq_left (Nat.zero_lt_succ _)]
      rfl
    · rfl
  have he := h0.eventually (Ioi_mem_nhds (half_lt_self hv : c < v.val.1 0))
  have hT (T : Time) : ∀ᵐ p ∂(X v : Measure (Path UpsilonPlus)), ∀ t ≤ T, 0 < (p t).val.1 0 := by
    let E := {p : Path UpsilonPlus | ∃ t ≤ T, (p t).val.1 0 ≤ 0}
    have hE : ∀ k : ℕ, (X v : Measure (Path UpsilonPlus)) E ≤
        (interiorBridgeWienerLaw : Measure (Path ℝ)) (glWienerBelow θ c T ((k : ℝ)+1)⁻¹) := by
      intro k
      let r := ((k : ℝ) + 1)⁻¹
      have hr : 0 < r := by dsimp [r]; positivity
      have hsub : E ⊆ glTopBelow T r := by
        rintro p ⟨t, ht, hp⟩
        exact ⟨⟨t, by positivity, ht⟩, hp.trans_lt hr⟩
      refine (measure_mono hsub).trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ'
        (isOpen_glTopBelow T r)).trans ?_)
      apply liminf_le_of_le (hf := ⟨0, Eventually.of_forall fun _ => bot_le⟩)
      intro b hb
      obtain ⟨n, hn₁, hn₂⟩ := (hb.and he).exists
      exact hn₁.trans (glFiniteEnhancedLaw_largest_lowerTail θ (a n) T r hn₂.le)
    have hz : (X v : Measure (Path UpsilonPlus)) E = 0 := by
      exact le_antisymm ((le_iInf hE).trans_eq (glWienerBelow_iInf_zero θ c T hc)) bot_le
    have hne : ∀ᵐ p ∂(X v : Measure (Path UpsilonPlus)), p ∉ E := by
      apply ae_iff.mpr
      convert hz using 2
      ext p
      exact not_not
    exact hne.mono fun p hp t ht => lt_of_not_ge (fun h => hp ⟨t, ht, h⟩)
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => hT (k : Time))] with p hp t
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact hp k t hk

end GLNSpde
