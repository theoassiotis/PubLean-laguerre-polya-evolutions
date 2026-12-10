import ISDE.StateTopology
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Ordered particle laws are determined by their finite joint count laws
at positive rational thresholds. -/

open Filter MeasureTheory Set
open scoped ENat ENNReal Topology

namespace ISDE

/-- The number of particle labels with coordinate strictly above a threshold. -/
noncomputable def countParticlesAbove (r : ℝ) (x : WPlus) : ℕ∞ :=
  {i | r < x.val i}.encard

theorem natCast_lt_countParticlesAbove_iff (r : ℝ) (x : WPlus) (i : ℕ) :
    (i : ℕ∞) < countParticlesAbove r x ↔ r < x.val i := by
  constructor
  · intro h
    by_contra! hi
    have hsub : {j : ℕ | r < x.val j} ⊆ {j | j < i} := by
      intro j hj
      change j < i
      by_contra! hij
      exact (not_lt_of_ge ((x.property.1 hij).trans hi)) hj
    have hb := encard_le_encard hsub
    rw [Nat.encard_range] at hb
    exact (not_lt_of_ge hb) h
  · intro hi
    have hsub : {j : ℕ | j < i+1} ⊆ {j | r < x.val j} := by
      intro j hj
      have hj' : j ≤ i := Nat.lt_succ_iff.mp hj
      exact hi.trans_le (x.property.1 hj')
    have hb := encard_le_encard hsub
    rw [Nat.encard_range] at hb
    have hi' : (i : ℕ∞) < ((i+1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self i
    exact hi'.trans_le hb

theorem countParticlesAbove_lt_top_of_tendsto_zero {r : ℝ} (hr : 0 < r) {x : WPlus}
    (hx : Tendsto x.val atTop (𝓝 0)) : countParticlesAbove r x < ⊤ := by
  obtain ⟨i, hi⟩ := eventually_atTop.mp (hx.eventually (gt_mem_nhds hr))
  have hcount : countParticlesAbove r x ≤ (i : ℕ∞) :=
    le_of_not_gt (fun h => (not_lt_of_ge ((hi i le_rfl).le))
      ((natCast_lt_countParticlesAbove_iff r x i).mp h))
  exact hcount.trans_lt (WithTop.coe_lt_top i)

theorem measurable_countParticlesAbove (r : ℝ) : Measurable (countParticlesAbove r) := by
  have hlt (n : ℕ) :
      MeasurableSet {x : WPlus | (n : ℕ∞) < countParticlesAbove r x} := by
    simp_rw [natCast_lt_countParticlesAbove_iff]
    exact measurableSet_lt measurable_const ((measurable_pi_apply n).comp measurable_subtype_coe)
  rw [ENat.measurable_iff]
  intro n
  cases n with
  | zero =>
    convert (hlt 0).compl using 1
    ext x
    simp
  | succ n =>
    convert (hlt n).inter (hlt (n+1)).compl using 1
    ext x
    change countParticlesAbove r x = ((n+1 : ℕ) : ℕ∞) ↔
      (n : ℕ∞) < countParticlesAbove r x ∧
      ¬ (((n+1 : ℕ) : ℕ∞) < countParticlesAbove r x)
    cases h : countParticlesAbove r x with
    | top =>
      exact iff_of_false (ne_of_gt (WithTop.coe_lt_top (n+1)))
        (fun h => h.2 (WithTop.coe_lt_top (n+1)))
    | coe k => norm_cast; omega

private abbrev PositiveRational := {q : ℚ // 0 < q}

private noncomputable def positiveRationalCount (x : WPlus) (q : PositiveRational) : ℕ∞ :=
  countParticlesAbove (q.val : ℝ) x

private theorem measurableEmbedding_positiveRationalCount :
    MeasurableEmbedding positiveRationalCount := by
  have hm : Measurable positiveRationalCount :=
    Measurable.of_eval fun q => measurable_countParticlesAbove (q.val : ℝ)
  apply hm.measurableEmbedding
  intro x y h
  apply Subtype.ext
  funext i
  have htest (q : PositiveRational) : (q.val : ℝ) < x.val i ↔ (q.val : ℝ) < y.val i := by
    rw [← natCast_lt_countParticlesAbove_iff, ← natCast_lt_countParticlesAbove_iff]
    change (i : ℕ∞) < positiveRationalCount x q ↔ (i : ℕ∞) < positiveRationalCount y q
    rw [h]
  apply le_antisymm
  · by_contra! hxy
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hxy
    have hq : 0 < q := by exact_mod_cast (y.property.2 i).trans_lt hq₁
    exact (not_lt_of_ge hq₁.le) ((htest ⟨q, hq⟩).mp hq₂)
  · by_contra! hyx
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hyx
    have hq : 0 < q := by exact_mod_cast (x.property.2 i).trans_lt hq₁
    exact (not_lt_of_ge hq₁.le) ((htest ⟨q, hq⟩).mpr hq₂)

/-- All finite joint laws of positive rational upper-tail counts determine
the complete probability law of the labelled decreasing configuration. -/
theorem eq_of_joint_countParticlesAbove {μ ν : ProbabilityMeasure WPlus}
    (h : ∀ I : Finset {q : ℚ // 0 < q},
      μ.map (fun x (q : I) => countParticlesAbove (q.val.val : ℝ) x) =
        ν.map (fun x (q : I) => countParticlesAbove (q.val.val : ℝ) x)) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply measurableEmbedding_positiveRationalCount.map_injective
  let P (I : Finset PositiveRational) : Measure (I → ℕ∞) :=
    (ν.map (fun x (q : I) => countParticlesAbove (q.val.val : ℝ) x)).toMeasure
  have (I : Finset PositiveRational) : IsFiniteMeasure (P I) :=
    inferInstanceAs (IsFiniteMeasure
      (ν.map (fun x (q : I) => countParticlesAbove (q.val.val : ℝ) x)).toMeasure)
  have hπ (I : Finset PositiveRational) :
      Measurable (I.restrict (π := fun _ => ℕ∞)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hμ : IsProjectiveLimit (μ.toMeasure.map positiveRationalCount) P := by
    intro I
    rw [Measure.map_map (hπ I) measurableEmbedding_positiveRationalCount.measurable]
    exact congrArg ProbabilityMeasure.toMeasure (h I)
  have hν : IsProjectiveLimit (ν.toMeasure.map positiveRationalCount) P := by
    intro I
    rw [Measure.map_map (hπ I) measurableEmbedding_positiveRationalCount.measurable]
    rfl
  exact hμ.unique hν

/-- The number of labels in the half-open bounded interval `(r,R]`. -/
noncomputable def countParticlesIoc (r R : ℝ) (x : WPlus) : ℕ∞ :=
  {i | x.val i ∈ Ioc r R}.encard

theorem countParticlesIoc_eq (r R : ℝ) (x : WPlus) :
    countParticlesIoc r R x = countParticlesAbove r x - countParticlesAbove R x := by
  by_cases h : r ≤ R
  · let L : Set ℕ := {i | r < x.val i}
    let U : Set ℕ := {i | R < x.val i}
    have hUL : U ⊆ L := fun _ hi => h.trans_lt hi
    have hset : {i | x.val i ∈ Ioc r R} = L \ U := by
      ext i
      simp [L, U, not_lt]
    change {i | x.val i ∈ Ioc r R}.encard = L.encard - U.encard
    rw [hset]
    by_cases hU : U.Finite
    · exact encard_sdiff hUL hU
    · have hu := Set.Infinite.encard_eq hU
      have huAll : U = univ := by
        apply eq_univ_of_forall
        intro i
        apply (natCast_lt_countParticlesAbove_iff R x i).mp
        change (i : ℕ∞) < U.encard
        rw [hu]
        exact WithTop.coe_lt_top i
      have hL := top_unique (hu ▸ encard_le_encard hUL)
      conv_lhs => rw [huAll, sdiff_univ, encard_empty]
      rw [hu, hL, tsub_self]
  · have h' : R ≤ r := le_of_not_ge h
    have he : {i | x.val i ∈ Ioc r R} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact h ((mem_Ioc.mp hi).1.le.trans (mem_Ioc.mp hi).2)
    rw [countParticlesIoc, he, encard_empty, tsub_eq_zero_of_le]
    exact encard_le_encard fun _ hi => h'.trans_lt hi

theorem measurable_countParticlesIoc (r R : ℝ) : Measurable (countParticlesIoc r R) := by
  rw [show countParticlesIoc r R = fun x => countParticlesAbove r x - countParticlesAbove R x
    from funext (countParticlesIoc_eq r R)]
  have hs : Measurable (fun p : ℕ∞ × ℕ∞ => p.1 - p.2) := measurable_of_countable _
  exact hs.comp ((measurable_countParticlesAbove r).prodMk (measurable_countParticlesAbove R))

/-- The finite joint count laws in bounded positive intervals determine
the entire decreasing particle law. A common upper endpoint tending to
infinity recovers the corresponding vector of upper-tail counts. -/
theorem eq_of_joint_countParticlesIoc {μ ν : ProbabilityMeasure WPlus}
    (h : ∀ (I : Finset {q : ℚ // 0 < q}) (N : ℕ),
      μ.map (fun x (q : I) => countParticlesIoc (q.val.val : ℝ) (N : ℝ) x) =
        ν.map (fun x (q : I) => countParticlesIoc (q.val.val : ℝ) (N : ℝ) x)) : μ = ν := by
  apply eq_of_joint_countParticlesAbove
  intro I
  apply ProbabilityMeasure.toMeasure_injective
  ext B hB
  let g : (I → ℕ∞) → ℝ≥0∞ := B.indicator fun _ => 1
  let Y (N : ℕ) (x : WPlus) (q : I) := countParticlesIoc (q.val.val : ℝ) (N : ℝ) x
  let Ytail (x : WPlus) (q : I) := countParticlesAbove (q.val.val : ℝ) x
  have hg : Measurable g := measurable_const.indicator hB
  have hY (N : ℕ) : Measurable (Y N) :=
    Measurable.of_eval fun q => measurable_countParticlesIoc (q.val.val : ℝ) (N : ℝ)
  have hYtail : Measurable Ytail := Measurable.of_eval fun q => measurable_countParticlesAbove (q.val.val : ℝ)
  have hgLe (z : I → ℕ∞) : g z ≤ 1 := by
    by_cases hz : z ∈ B <;> simp [g, hz]
  have htail (x : WPlus) : ∀ᶠ N : ℕ in atTop, Y N x = Ytail x := by
    obtain ⟨n, hn⟩ := exists_nat_ge (x.val 0)
    filter_upwards [eventually_ge_atTop n] with N hN
    have hN' : x.val 0 ≤ (N : ℝ) := hn.trans (by exact_mod_cast hN)
    have hZero : countParticlesAbove (N : ℝ) x = 0 := by
      apply le_antisymm _ bot_le
      exact le_of_not_gt (fun hj => (not_lt.mpr hN')
        ((natCast_lt_countParticlesAbove_iff (N : ℝ) x 0).mp (by simpa using hj)))
    funext q
    simp [Y, Ytail, countParticlesIoc_eq, hZero]
  have hlim (m : ProbabilityMeasure WPlus) :
      Tendsto (fun N => (m.map (Y N)).toMeasure B) atTop
        (𝓝 ((m.map Ytail).toMeasure B)) := by
    have hMeq {Z : WPlus → I → ℕ∞} (hZ : Measurable Z) :
        (m.map Z).toMeasure B = ∫⁻ x, g (Z x) ∂m.toMeasure := by
      rw [← lintegral_map hg hZ, lintegral_indicator hB, setLIntegral_one]
      rfl
    simp_rw [hMeq (hY _), hMeq hYtail]
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun N => hg.comp (hY N))
    · exact fun N => Eventually.of_forall fun x => hgLe (Y N x)
    · simp
    · exact Eventually.of_forall fun x =>
        (tendsto_const_nhds (x := g (Ytail x))).congr'
          ((htail x).mono fun N hN => (congrArg g hN).symm)
  have hEq (N : ℕ) : (μ.map (Y N)).toMeasure B = (ν.map (Y N)).toMeasure B :=
    congrArg (fun m : ProbabilityMeasure (I → ℕ∞) => m.toMeasure B) (h I N)
  exact tendsto_nhds_unique ((hlim μ).congr hEq) (hlim ν)

end ISDE
