module

public import GLNSpde.Entire.PositiveCoordinateBarrier
public import GLNSpde.Finite.ClosedGLStrictSupport

/-! The initial and limit parts of the adjacent-gap estimate in
Proposition 2.5. The finite stochastic input is stated explicitly here. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology BigOperators NNReal ENNReal

namespace GLNSpde
open Draft

private instance : PseudoMetrizableSpace UpsilonPlus :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : UpsilonPlus → PositiveData)).isInducing.pseudoMetrizableSpace

/-- A cross-gap stays uniformly away from zero at the initial approximants
when the adjacent limiting gap is strictly positive. -/
theorem glCrossGapLyapunov_eventually_initial_bound (v : UpsilonPlus)
    (x : (n : ℕ) → StrictWPlus (n+1))
    (hx : Tendsto (fun n => positiveEmbedding (x n).val.val) atTop (𝓝 v.val)) (k : ℕ)
    (hk : v.val.1 (k+1) < v.val.1 k) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop, glCrossGapLyapunov (k+1) (x n).val.val ≤ C := by
  have hk0 : 0 < v.val.1 k := (v.property.1.2 (k+1)).trans_lt hk
  let m := v.val.1 k / 2
  let δ := (v.val.1 k - v.val.1 (k+1)) / (2 * v.val.1 k)
  have hm : 0 < m := half_pos hk0
  have hd : 0 < δ := div_pos (sub_pos.mpr hk) (by positivity)
  have hd₁ : δ < 1 := (div_lt_one (by positivity : 0 < 2 * v.val.1 k)).mpr
    (by linarith [v.property.1.2 (k+1)])
  have hdv : 0 < glPrecedingGapMargin k δ v := by
    change 0 < (1 - δ) * v.val.1 k - v.val.1 (k+1)
    have he : δ * v.val.1 k = (v.val.1 k - v.val.1 (k+1)) / 2 := by
      dsimp [δ]
      field_simp [hk0.ne']
    nlinarith only [he, hk]
  have hv' : Tendsto (fun n => glFiniteEnhancedRow (x n).val) atTop (𝓝 v) :=
    tendsto_subtype_rng.mpr hx
  have hmass := ((continuous_snd.comp continuous_subtype_val).tendsto v).comp hv'
  have hmass' : ∀ᶠ n : ℕ in atTop, (glFiniteEnhancedRow (x n).val).val.2 < v.val.2 + 1 :=
    hmass.eventually (Iio_mem_nhds (lt_add_one _))
  have hk' : ∀ᶠ n : ℕ in atTop, m < (glFiniteEnhancedRow (x n).val).val.1 k :=
    (((glPositiveCoordinate k).continuous.tendsto v).comp hv').eventually
      (Ioi_mem_nhds (half_lt_self hk0))
  have hd' : ∀ᶠ n : ℕ in atTop, 0 < glPrecedingGapMargin k δ (glFiniteEnhancedRow (x n).val) :=
    (((glPrecedingGapMargin k δ).continuous.tendsto v).comp hv').eventually (Ioi_mem_nhds hdv)
  have hvMass : 0 ≤ v.val.2 := (tsum_nonneg v.property.1.2).trans v.property.2.2
  let C := ((k+1 : ℕ) : ℝ) * (v.val.2 + 1) / (m * δ)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hmass', hk', hd', eventually_ge_atTop (k+1)] with n hM hhead hgap hn
  let a := (x n).val.val
  let i : Fin (n+1) := ⟨k, by omega⟩
  let j : Fin (n+1) := ⟨k+1, by omega⟩
  let R : ℝ := (n+1 : ℕ)
  have hR : 0 < R := by dsimp [R]; positivity
  have hhi : m * R ≤ a i := by
    change m < (glFiniteEnhancedRow (x n).val).val.1 i.val at hhead
    rw [glFiniteEnhancedRow_coordinate] at hhead
    exact (le_div_iff₀ hR).mp hhead.le
  have hgj : a j ≤ (1-δ) * a i := by
    change 0 < (1-δ) * (glFiniteEnhancedRow (x n).val).val.1 i.val -
      (glFiniteEnhancedRow (x n).val).val.1 j.val at hgap
    rw [glFiniteEnhancedRow_coordinate _ i, glFiniteEnhancedRow_coordinate _ j,
      ← mul_div_assoc, sub_pos] at hgap
    exact ((div_lt_div_iff_of_pos_right hR).mp hgap).le
  have hbase := glCrossGapLyapunov_le_of_mass (k+1) (x n) (mul_pos hm hR) hd
    (fun l hl => hhi.trans ((x n).property.1.antitone (by change l.val ≤ k; omega)))
    (fun l b hl hb => by
      have hl' : l ≤ i := by change l.val ≤ k; omega
      have hb' : j ≤ b := hb
      have hp : a b ≤ (1-δ)*a l := ((x n).property.1.antitone hb').trans
        (hgj.trans (mul_le_mul_of_nonneg_left ((x n).property.1.antitone hl')
          (sub_nonneg.mpr hd₁.le)))
      have hrat := (div_le_iff₀ ((x n).property.2 l)).mpr hp
      linarith only [hrat])
  have hsum : (∑ l, a l) / R = (glFiniteEnhancedRow (x n).val).val.2 := by
    change (∑ l, a l) / R = ∑ l, a l / R
    rw [Finset.sum_div]
  refine hbase.trans ?_
  change ((k+1 : ℕ) : ℝ) * (∑ l, a l) / (m * R * δ) ≤ C
  rw [show ((k+1 : ℕ) : ℝ) * (∑ l, a l) / (m * R * δ) =
      ((k+1 : ℕ) : ℝ) * ((∑ l, a l) / R) / (m * δ) by
        field_simp [hR.ne', hm.ne', hd.ne']]
  rw [hsum]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM.le (by positivity)) (mul_pos hm hd).le

/-- A small relative adjacent gap while its upper coordinate is positive.
Strict inequalities make this an open event on continuous enhanced paths. -/
def glGapSmall (k : ℕ) (T : Time) (r : ℝ) : Set (Path UpsilonPlus) :=
  {p | ∃ t : Icc (0 : Time) T,
    0 < (p t.val).val.1 k ∧ (1-r) * (p t.val).val.1 k < (p t.val).val.1 (k+1)}

theorem isOpen_glGapSmall (k : ℕ) (T : Time) (r : ℝ) :
    IsOpen (glGapSmall k T r) := by
  unfold glGapSmall
  rw [ofPred_exists]
  apply isOpen_iUnion
  intro t
  have h (j : ℕ) : Continuous (fun p : Path UpsilonPlus => (p t.val).val.1 j) :=
    (glPositiveCoordinate j).continuous.comp (continuous_eval_const t.val)
  exact (isOpen_lt continuous_const (h k)).inter (isOpen_lt (continuous_const.mul (h k)) (h (k+1)))

/-- Exact adjacent-gap consequence of a finite cross-gap stopped maximal estimate. -/
theorem glFiniteEnhancedLaw_gapSmall_le (θ : ℝ) {n : ℕ}
    (x : StrictWPlus (n+1)) (k : ℕ) (hk : k+1 < n+1) (T : Time)
    {r : ℝ} (hr : 0 < r)
    (hmax : (-Real.log r) * (closedGLFiniteLaw θ x.val : Measure (Path (WPlus (n+1)))).real
        {p | ∃ t ≤ T, -Real.log r ≤ glCrossGapLyapunov (k+1) (p t).val} ≤
        glCrossGapLyapunov (k+1) x.val.val)
    (hr₁ : r < 1) :
    (-Real.log r) * (glFiniteEnhancedLaw (closedGLFiniteLaw θ x.val) : Measure (Path UpsilonPlus)).real
        (glGapSmall k T r) ≤ glCrossGapLyapunov (k+1) x.val.val := by
  let μ := (closedGLFiniteLaw θ x.val : Measure (Path (WPlus (n+1))))
  let A : Set (Path (WPlus (n+1))) :=
    {p | ∃ t ≤ T, -Real.log r ≤ glCrossGapLyapunov (k+1) (p t).val}
  let i : Fin (n+1) := ⟨k, by omega⟩
  let j : Fin (n+1) := ⟨k+1, hk⟩
  have hmap : (glFiniteEnhancedLaw (closedGLFiniteLaw θ x.val) : Measure (Path UpsilonPlus)).real
      (glGapSmall k T r) = μ.real (glFiniteEnhancedPath ⁻¹' glGapSmall k T r) := by
    change (μ.map glFiniteEnhancedPath).real _ = _
    rw [measureReal_def, Measure.map_apply continuous_glFiniteEnhancedPath.measurable
      (isOpen_glGapSmall k T r).measurableSet]
    rfl
  have hstrict := closedGLFiniteLaw_strict_positive_everywhere θ x
  have hmass : μ.real (glFiniteEnhancedPath ⁻¹' glGapSmall k T r) ≤ μ.real A := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hstrict] with p hp
    rintro ⟨t, _, ht⟩
    let a : StrictWPlus (n+1) := ⟨p t.val, hp t.val⟩
    change (1-r) * (glFiniteEnhancedRow (p t.val)).val.1 i.val <
      (glFiniteEnhancedRow (p t.val)).val.1 j.val at ht
    rw [glFiniteEnhancedRow_coordinate _ i, glFiniteEnhancedRow_coordinate _ j, ← mul_div_assoc] at ht
    have he := (div_lt_div_iff_of_pos_right (show 0 < ((n+1 : ℕ) : ℝ) by positivity)).mp ht
    have hg : 1 - (p t.val).val j / (p t.val).val i < r := by
      have h := (lt_div_iff₀ ((hp t.val).2 i)).mpr he
      linarith only [h]
    have hpos : 0 < 1 - a.val.val j / a.val.val i :=
      sub_pos.mpr ((div_lt_one (a.property.2 i)).mpr
        (a.property.1 (show i < j from Nat.lt_succ_self k)))
    refine ⟨t.val, t.property.2, ?_⟩
    exact (neg_le_neg (Real.log_le_log hpos hg.le)).trans
      (neg_log_crossGap_le_glCrossGapLyapunov (k+1) a i j (Nat.lt_succ_self k) le_rfl)
  rw [hmap]
  exact (mul_le_mul_of_nonneg_left hmass (neg_nonneg.mpr (Real.log_neg hr hr₁).le)).trans hmax

/-- The finite cross-gap maximal inequality needed by the Proposition 2.5
induction. The assumption is on the actual finite physical laws. -/
def glFiniteCrossGapMaximal (θ : ℝ) : Prop :=
  ∀ (n : ℕ) (x : StrictWPlus (n+1)) (k : ℕ), k+1 < n+1 →
    ∀ (T : Time) (R : ℝ), 0 < R →
      R * (closedGLFiniteLaw θ x.val : Measure (Path (WPlus (n+1)))).real
        {p | ∃ t ≤ T, R ≤ glCrossGapLyapunov (k+1) (p t).val} ≤
        glCrossGapLyapunov (k+1) x.val.val

set_option maxHeartbeats 1100000 in
/-- Once the upper coordinate is positive, its next gap is strictly
positive at all times. The open events are tested in the actual enhanced
path topology. The finite maximal inequality supplies the uniform bound. -/
theorem glEnhancedPathLimit_gap_of_finiteMaximal (θ : ℝ) {X : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit (fun _ => closedGLFiniteLaw θ) X) (hmax : glFiniteCrossGapMaximal θ)
    (v : UpsilonPlus) (k : ℕ) (hinit : v.val.1 (k+1) < v.val.1 k)
    (hpos : ∀ᵐ p ∂(X v : Measure (Path UpsilonPlus)), ∀ t : Time, 0 < (p t).val.1 k) :
    ∀ᵐ p ∂(X v : Measure (Path UpsilonPlus)), ∀ t : Time, (p t).val.1 (k+1) < (p t).val.1 k := by
  obtain ⟨a, ha⟩ := exists_strictGLApproximation v
  obtain ⟨ν, hgraph, hν⟩ := hX v (fun n => (a n).val) ha
  have hν' : Tendsto (fun n => glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n).val)) atTop (𝓝 (X v)) :=
    hν.congr fun n => (glFiniteEnhancedLaw_graph_iff _ _).mp (hgraph n)
  obtain ⟨C, hC₀, hC⟩ := glCrossGapLyapunov_eventually_initial_bound v a ha k hinit
  let μ := (X v : Measure (Path UpsilonPlus))
  have hT (T : Time) : ∀ᵐ p ∂μ, ∀ t ≤ T, 0 < (p t).val.1 k → (p t).val.1 (k+1) < (p t).val.1 k := by
    let E : Set (Path UpsilonPlus) := {p | ∃ t ≤ T, 0 < (p t).val.1 k ∧ (p t).val.1 k ≤ (p t).val.1 (k+1)}
    have hE (l : ℕ) : μ E ≤ ENNReal.ofReal (C / ((l:ℝ)+1)) := by
      let R := (l:ℝ) + 1
      have hR : 0 < R := by dsimp [R]; positivity
      let r := Real.exp (-R)
      have hr : 0 < r := Real.exp_pos _
      have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hR])
      have hlog : -Real.log r = R := by simp only [r, Real.log_exp, neg_neg]
      have hsub : E ⊆ glGapSmall k T r := by
        rintro p ⟨t, ht, hp, hgap⟩
        refine ⟨⟨t, zero_le, ht⟩, hp, ?_⟩
        have hg : (1-r) * (p t).val.1 k < (p t).val.1 k :=
          (mul_lt_mul_of_pos_right (by linarith only [hr]) hp).trans_eq (one_mul _)
        exact hg.trans_le hgap
      refine (measure_mono hsub).trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν'
        (isOpen_glGapSmall k T r)).trans ?_)
      apply liminf_le_of_le (hf := ⟨0, Eventually.of_forall fun _ => bot_le⟩)
      intro b hb
      obtain ⟨n, hbn, hCn, hn⟩ := (hb.and (hC.and (eventually_ge_atTop (k+1)))).exists
      have hk : k+1 < n+1 := Nat.lt_succ_of_le hn
      have h := glFiniteEnhancedLaw_gapSmall_le θ (a n) k hk T hr
        (by rw [hlog]; exact hmax n (a n) k hk T R hR) hr₁
      rw [hlog] at h
      have hm : (glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n).val) : Measure (Path UpsilonPlus)).real
            (glGapSmall k T r) ≤ C / R :=
        (le_div_iff₀ hR).mpr (by rw [mul_comm]; exact h.trans hCn)
      refine hbn.trans ?_
      have hm' := ENNReal.ofReal_le_ofReal hm
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hm'
      exact hm'
    have hz : μ E = 0 := by
      have hreal : ∀ l : ℕ, μ.real E ≤ C / ((l:ℝ)+1) := by
        intro l
        apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE l)).trans
        rw [ENNReal.toReal_ofReal (div_nonneg hC₀ (by positivity))]
      have hz' : μ.real E = 0 := by
        apply le_antisymm _ measureReal_nonneg
        by_contra! h
        obtain ⟨l, hl⟩ := exists_nat_gt (C / μ.real E)
        have hl' := (div_lt_iff₀ h).mp hl
        have h₀ := (le_div_iff₀ (show 0 < (l:ℝ) + 1 by positivity)).mp (hreal l)
        nlinarith only [hl', h₀, h]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ E)]
      change ENNReal.ofReal (μ.real E) = _
      rw [hz', ENNReal.ofReal_zero]
    have he : ∀ᵐ p ∂μ, p ∉ E := by
      apply ae_iff.mpr
      convert hz using 2
      ext p
      exact not_not
    exact he.mono fun p hp t ht hpt => lt_of_not_ge (fun h => hp ⟨t, ht, hpt, h⟩)
  filter_upwards [hpos, ae_all_iff.mpr (fun T : ℕ => hT (T : Time))] with p hp hgap t
  obtain ⟨T, hTt⟩ := exists_nat_ge t
  exact hgap T t hTt (hp t)

/-- The two-step rank induction of Proposition 2.5. The only remaining
finite input is the stopped maximal inequality for the cross-gap barrier. -/
theorem glEnhancedPathLimit_strict_of_finiteMaximal (θ : ℝ) {X : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit (fun _ => closedGLFiniteLaw θ) X) (hmax : glFiniteCrossGapMaximal θ)
    (v : UpsilonPlus) (hv : strictPositive v.val.1) :
    ∀ᵐ p ∂(X v : Measure (Path UpsilonPlus)), ∀ t : Time, strictPositive (p t).val.1 := by
  let M := (X v : Measure (Path UpsilonPlus))
  have h (k : ℕ) : (∀ᵐ p ∂M, ∀ t : Time, 0 < (p t).val.1 k) ∧
      (∀ᵐ p ∂M, ∀ t : Time, (p t).val.1 (k+1) < (p t).val.1 k) := by
    induction k with
    | zero =>
      have hp := glEnhancedPathLimit_largest_pos θ hX v (hv.2 0)
      exact ⟨hp, glEnhancedPathLimit_gap_of_finiteMaximal θ hX hmax v 0
        (hv.1 (Nat.lt_succ_self 0)) hp⟩
    | succ k ih =>
      have hp := glEnhancedPathLimit_coordinate_pos_of_precedingGap θ hX v k (hv.2 (k+1)) ih.2
      exact ⟨hp, glEnhancedPathLimit_gap_of_finiteMaximal θ hX hmax v (k+1)
        (hv.1 (Nat.lt_succ_self (k+1))) hp⟩
  filter_upwards [ae_all_iff.mpr (fun k => (h k).1), ae_all_iff.mpr (fun k => (h k).2)]
    with p hp hg t
  exact ⟨strictAnti_nat_of_succ_lt (fun k => hg k t), fun k => hp k t⟩

end GLNSpde
