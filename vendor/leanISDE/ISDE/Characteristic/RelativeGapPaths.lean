import ISDE.Probability.GoodHittingLevels

/-! Coordinate and relative-gap path maps used in the nonintersection
induction of arXiv:2408.00717v2, §4.1. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace ISDE

/-- One labelled coordinate on a continuous enhanced path. -/
noncomputable def particleCoordinatePath (i : ℕ) (p : Path OmegaPlus) : Path ℝ :=
  (⟨fun a => (particles a).val i,
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)⟩ :
      C(OmegaPlus, ℝ)).comp p

theorem continuous_particleCoordinatePath (i : ℕ) : Continuous (particleCoordinatePath i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)).comp continuous_eval

@[simp] theorem particleCoordinatePath_apply (i : ℕ) (p : Path OmegaPlus) (t : Time) :
    particleCoordinatePath i p t = (particles (p t)).val i := rfl

theorem measurableSet_path_positive :
    MeasurableSet {p : Path ℝ | ∀ t, 0 < p t} := by
  let F (n : ℕ) := {p : Path ℝ | cappedDownwardHitTime (n + 1 : ℕ) 0 p = (n + 1 : ℕ)}
  have hF (n : ℕ) : MeasurableSet (F n) :=
    (measurable_cappedDownwardHitTime (n + 1 : ℕ) 0) (isClosed_singleton.measurableSet)
  have he : {p : Path ℝ | ∀ t, 0 < p t} = ⋂ n, F n := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, F]
    constructor
    · intro hp n
      apply le_antisymm (cappedDownwardHitTime_le_cap _ _ _)
      by_contra! h
      exact (not_le_of_gt (hp _)) (le_level_at_cappedDownwardHitTime _ _ _ h)
    · intro hp t
      obtain ⟨n, hn⟩ := exists_nat_gt t
      have hn' : t < ((n+1 : ℕ) : Time) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
      have he := hp n
      rw [← he] at hn'
      exact level_lt_before_cappedDownwardHitTime _ 0 _ hn'
  rw [he]
  exact MeasurableSet.iInter hF

/-- The relative gap of two scalar paths, defined by continuous division
on the set where the upper path stays positive. -/
noncomputable def relativeGapPath (p q : Path ℝ) : Path ℝ := by
  classical
  exact if h : ∀ t, 0 < p t then
    ⟨fun t => 1 - q t / p t, continuous_const.sub (q.continuous.div p.continuous (fun t => (h t).ne'))⟩
  else ContinuousMap.const _ 0

theorem relativeGapPath_apply_of_pos {p q : Path ℝ} (hp : ∀ t, 0 < p t) (t : Time) :
    relativeGapPath p q t = 1 - q t / p t := by
  simp [relativeGapPath, hp]

theorem measurable_relativeGapPath :
    Measurable (fun pq : Path ℝ × Path ℝ => relativeGapPath pq.1 pq.2) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hp : Measurable (fun pq : Path ℝ × Path ℝ => pq.1 t) :=
    (ContinuousMap.measurable_eval t).comp measurable_fst
  have hq : Measurable (fun pq : Path ℝ × Path ℝ => pq.2 t) :=
    (ContinuousMap.measurable_eval t).comp measurable_snd
  have hs : MeasurableSet {pq : Path ℝ × Path ℝ | ∀ s, 0 < pq.1 s} :=
    measurable_fst measurableSet_path_positive
  have he : (fun pq : Path ℝ × Path ℝ => relativeGapPath pq.1 pq.2 t) = fun pq =>
      if ∀ s, 0 < pq.1 s then 1 - pq.2 t / pq.1 t else 0 := by
    funext pq
    by_cases h : ∀ s, 0 < pq.1 s <;> simp [relativeGapPath, h]
  rw [he]
  exact (measurable_const.sub (hq.div hp)).ite hs measurable_const

/-- Compact-open convergence preserves relative gaps on positive paths.
On each compact prefix the limiting upper path has a positive minimum,
so reciprocal division can be treated by a continuous clipped map. -/
theorem tendsto_relativeGapPath {u v : ℕ → Path ℝ} {p q : Path ℝ}
    (hu : Tendsto u atTop (𝓝 p)) (hv : Tendsto v atTop (𝓝 q))
    (hp : ∀ t, 0 < p t) (huPos : ∀ᶠ n in atTop, ∀ t, 0 < u n t) :
    Tendsto (fun n => relativeGapPath (u n) (v n)) atTop (𝓝 (relativeGapPath p q)) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  by_cases hne : K.Nonempty
  · obtain ⟨t₀, ht₀, hmin⟩ := hK.exists_isMinOn hne p.continuous.continuousOn
    let a := p t₀ / 2
    have ha : 0 < a := half_pos (hp _)
    have hpK (t : Time) (ht : t ∈ K) : a ≤ p t := (half_le_self (hp _).le).trans (hmin ht)
    have huK : ∀ᶠ n in atTop, ∀ t ∈ K, a ≤ u n t := by
      have hU := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hu) K hK
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU a ha] with n hn t ht
      have hd := hn t ht
      rw [Real.dist_eq] at hd
      have hl : p t₀ ≤ p t := hmin ht
      have hdist := (abs_lt.mp hd).2
      dsimp [a] at *
      linarith
    let F : Path ℝ × Path ℝ → Path ℝ := fun z =>
      ⟨fun t => 1 - z.2 t / max a (z.1 t),
        continuous_const.sub (z.2.continuous.div (continuous_const.max z.1.continuous)
          (fun _ => (ha.trans_le (le_max_left _ _)).ne'))⟩
    have hF : Continuous F := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      have h₁ : Continuous (fun z : (Path ℝ × Path ℝ) × Time => z.1.1 z.2) :=
        continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have h₂ : Continuous (fun z : (Path ℝ × Path ℝ) × Time => z.1.2 z.2) :=
        continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      exact continuous_const.sub (h₂.div (continuous_const.max h₁)
        (fun _ => (ha.trans_le (le_max_left _ _)).ne'))
    have hconv := (hF.tendsto (p,q)).comp (hu.prodMk_nhds hv)
    have hconvK := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hconv) K hK
    apply (hconvK.congr ?_).congr_right ?_
    · filter_upwards [huPos, huK] with n hn hnk t ht
      change 1 - v n t / max a (u n t) = relativeGapPath (u n) (v n) t
      rw [relativeGapPath_apply_of_pos hn, max_eq_right (hnk t ht)]
    · intro t ht
      change 1 - q t / max a (p t) = relativeGapPath p q t
      rw [relativeGapPath_apply_of_pos hp, max_eq_right (hpK t ht)]
  · have he : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [he]
    exact tendstoUniformlyOn_empty

/-- The relative gap between the preceding coordinate and label `i`.
The top coordinate has no preceding coordinate, so its sensor is one. -/
noncomputable def previousRelativeGapPath (i : ℕ) (p : Path OmegaPlus) : Path ℝ :=
  if i = 0 then ContinuousMap.const _ 1
  else relativeGapPath (particleCoordinatePath (i - 1) p) (particleCoordinatePath i p)

theorem measurable_previousRelativeGapPath (i : ℕ) : Measurable (previousRelativeGapPath i) := by
  by_cases hi : i = 0
  · have he : previousRelativeGapPath i = fun _ => ContinuousMap.const _ 1 := by
      funext p
      simp [previousRelativeGapPath, hi]
    rw [he]
    exact measurable_const
  · have he : previousRelativeGapPath i = fun p =>
        relativeGapPath (particleCoordinatePath (i-1) p) (particleCoordinatePath i p) := by
      funext p
      simp [previousRelativeGapPath, hi]
    rw [he]
    exact measurable_relativeGapPath.comp
      ((continuous_particleCoordinatePath (i - 1)).measurable.prodMk
        (continuous_particleCoordinatePath i).measurable)

@[simp] theorem previousRelativeGapPath_zero (p : Path OmegaPlus) :
    previousRelativeGapPath 0 p = ContinuousMap.const _ 1 := by
  simp [previousRelativeGapPath]

theorem previousRelativeGapPath_succ (k : ℕ) (p : Path OmegaPlus) :
    previousRelativeGapPath (k+1) p = relativeGapPath (particleCoordinatePath k p)
      (particleCoordinatePath (k+1) p) := by
  simp [previousRelativeGapPath]

theorem previousRelativeGapPath_nonneg (i : ℕ) (p : Path OmegaPlus) (t : Time) :
    0 ≤ previousRelativeGapPath i p t := by
  cases i with
  | zero => simp
  | succ k =>
    rw [previousRelativeGapPath_succ]
    by_cases h : ∀ s, 0 < particleCoordinatePath k p s
    · rw [relativeGapPath_apply_of_pos h]
      exact sub_nonneg.mpr ((div_le_one (h t)).mpr ((particles (p t)).property.1 (Nat.le_succ k)))
    · unfold relativeGapPath
      rw [dite_eq_right h]
      exact le_rfl

end ISDE
