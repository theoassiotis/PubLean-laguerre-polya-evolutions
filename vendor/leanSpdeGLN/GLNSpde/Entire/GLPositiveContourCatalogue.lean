import GLNSpde.Entire.GLPositiveContourMargins
import GLNSpde.Entire.HuaPickrellMovingContourClocksAssembly
import GLNSpde.Entire.PositiveGLISDENonintersection

/-! A countable moving contour catalogue for the positive GL path.
The raw chronological selection and compact-horizon argument use the
same catalogue clocks as the signed Cauchy branch. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped BigOperators NNReal Topology

namespace GLNSpde
open Draft

/-- The diagonal uses one rational contour for both factors. Off the
diagonal, enumerate all ordered pairs of rational contours. -/
def glPositiveContours (i j k : ℕ) : GLPositiveRationalContour × GLPositiveRationalContour :=
  if i = j then
    let C := huaPickrellContourEnumeration GLPositiveRationalContour k
    (C, C)
  else
    huaPickrellContourEnumeration (GLPositiveRationalContour × GLPositiveRationalContour) k

theorem glPositiveContours_diagonal (i k : ℕ) :
    (glPositiveContours i i k).1 = (glPositiveContours i i k).2 := by
  simp [glPositiveContours]

private def glPositiveContourSize (i j k : ℕ) : ℝ :=
  let CD := glPositiveContours i j k
  (‖glPositiveContourCenter CD.1‖ + |glPositiveContourRadius CD.1|) +
    (‖glPositiveContourCenter CD.2‖ + |glPositiveContourRadius CD.2|)

private theorem glPositiveContourSize_nonneg (i j k : ℕ) :
    0 ≤ glPositiveContourSize i j k := by
  unfold glPositiveContourSize
  positivity

/-- A deterministic spectral ball covers both circles in every chart
of the finite prefix, with one extra unit for an open collar. -/
def glPositiveContourSpectralRadius (i j K : ℕ) : ℝ≥0 :=
  ⟨1 + ∑ k ∈ Finset.range (K + 1), glPositiveContourSize i j k,
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => glPositiveContourSize_nonneg i j k)⟩

theorem glPositiveContourSpectralRadius_bounds (i j : ℕ) {K k : ℕ} (hk : k ≤ K) :
    let CD := glPositiveContours i j k
    (‖glPositiveContourCenter CD.1‖ + |glPositiveContourRadius CD.1| + 1 ≤
      (glPositiveContourSpectralRadius i j K : ℝ)) ∧
    (‖glPositiveContourCenter CD.2‖ + |glPositiveContourRadius CD.2| + 1 ≤
      (glPositiveContourSpectralRadius i j K : ℝ)) := by
  intro CD
  have hsum : glPositiveContourSize i j k ≤ ∑ l ∈ Finset.range (K+1), glPositiveContourSize i j l :=
    Finset.single_le_sum (fun l _ => glPositiveContourSize_nonneg i j l)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  change (‖glPositiveContourCenter CD.1‖ + |glPositiveContourRadius CD.1|) +
    (‖glPositiveContourCenter CD.2‖ + |glPositiveContourRadius CD.2|) ≤ _ at hsum
  change _ ≤ 1 + ∑ l ∈ Finset.range (K+1), glPositiveContourSize i j l ∧
    _ ≤ 1 + ∑ l ∈ Finset.range (K+1), glPositiveContourSize i j l
  constructor <;> linarith only [hsum, norm_nonneg (glPositiveContourCenter CD.1),
    norm_nonneg (glPositiveContourCenter CD.2), abs_nonneg (glPositiveContourRadius CD.1),
    abs_nonneg (glPositiveContourRadius CD.2)]

private def glPositiveContourFloor (C : GLPositiveRationalContour) : C(LPPlus, ℝ) :=
  ⟨fun f => huaPickrellContourFloor (glPositiveContourCenter C) (glPositiveContourRadius C) f.val,
    (continuous_huaPickrellContourFloor _ _).comp continuous_subtype_val⟩

private theorem glPositiveContourFloor_pos_of_clearance {f : LPPlus}
    (hf : strictPositive (positiveCanonicalHomeomorph.symm f).val.1) (i : ℕ)
    (C : GLPositiveRationalContour) (hC : 0 < glPositiveDiskClearance i C f) :
    0 < glPositiveContourFloor C f := by
  apply (huaPickrellContourFloor_pos_iff f.val).mpr
  intro z hz
  rw [abs_of_pos (glPositiveContourRadius_pos C)] at hz
  let p : Path LPPlus := ContinuousMap.const Time f
  exact glPositiveDiskIsolatesZero_sphere_ne_zero (p := p) (t := 0) hf
    (glPositiveDiskIsolatesZero_of_contourMargin hf C hC) z hz

private def glPositiveContourMargin (i : ℕ) (C : GLPositiveRationalContour) : C(LPPlus, ℝ) :=
  ⟨fun f => min (glPositiveDiskClearance i C f) (glPositiveContourFloor C f),
    (glPositiveDiskClearance i C).continuous.min (glPositiveContourFloor C).continuous⟩

private def glPositiveContourSeparation (i j : ℕ)
    (CD : GLPositiveRationalContour × GLPositiveRationalContour) : ℝ :=
  if i = j then 1 else
    dist (glPositiveContourCenter CD.1) (glPositiveContourCenter CD.2) -
      (glPositiveContourRadius CD.1 + glPositiveContourRadius CD.2)

/-- Each chart records clearance at both marked roots, the minimum
modulus on both circles, and separation of distinct contours. -/
def glPositiveContourCatalogue (i j k : ℕ) : C(LPPlus, ℝ) :=
  let CD := glPositiveContours i j k
  ⟨fun f => min (glPositiveContourMargin i CD.1 f)
    (min (glPositiveContourMargin j CD.2 f) (glPositiveContourSeparation i j CD)),
    (glPositiveContourMargin i CD.1).continuous.min
      ((glPositiveContourMargin j CD.2).continuous.min continuous_const)⟩

/-- Every strict positive state admits a chart of positive common
clearance. Distinct labels admit disjoint closed disks. -/
theorem exists_glPositiveContourCatalogue_pos {f : LPPlus}
    (hf : strictPositive (positiveCanonicalHomeomorph.symm f).val.1) (i j : ℕ) :
    ∃ k, 0 < glPositiveContourCatalogue i j k f := by
  by_cases h : i = j
  · subst j
    obtain ⟨C, hC, _⟩ := exists_glPositiveContourMargin_pos_close hf i (η := 1) zero_lt_one
    obtain ⟨k, hk⟩ := surjective_huaPickrellContourEnumeration GLPositiveRationalContour C
    have hPair : glPositiveContours i i k = (C, C) := by
      simp [glPositiveContours, hk]
    have hMargin : 0 < glPositiveContourMargin i C f :=
      lt_min hC (glPositiveContourFloor_pos_of_clearance hf i C hC)
    refine ⟨k, ?_⟩
    change 0 < min (glPositiveContourMargin i (glPositiveContours i i k).1 f)
      (min (glPositiveContourMargin i (glPositiveContours i i k).2 f)
        (glPositiveContourSeparation i i (glPositiveContours i i k)))
    rw [hPair, show glPositiveContourSeparation i i (C, C) = 1 by simp [glPositiveContourSeparation]]
    exact lt_min hMargin (lt_min hMargin zero_lt_one)
  · let X (k : ℕ) : ℂ := (glReciprocalZero (positiveCanonicalHomeomorph.symm f) k : ℝ)
    let d : ℝ := dist (X i) (X j)
    have hd : 0 < d := dist_pos.mpr (fun he => h
      ((strictMono_glReciprocalZero _ hf).injective (Complex.ofReal_injective he)))
    obtain ⟨C, hC, hCloseC⟩ := exists_glPositiveContourMargin_pos_close hf i
      (η := d / 4) (by positivity)
    obtain ⟨D, hD, hCloseD⟩ := exists_glPositiveContourMargin_pos_close hf j
      (η := d / 4) (by positivity)
    obtain ⟨k, hk⟩ := surjective_huaPickrellContourEnumeration
      (GLPositiveRationalContour × GLPositiveRationalContour) (C, D)
    have hPair : glPositiveContours i j k = (C, D) := by
      simp [glPositiveContours, h, hk]
    have hMarginC : 0 < glPositiveContourMargin i C f :=
      lt_min hC (glPositiveContourFloor_pos_of_clearance hf i C hC)
    have hMarginD : 0 < glPositiveContourMargin j D f :=
      lt_min hD (glPositiveContourFloor_pos_of_clearance hf j D hD)
    have hsep : 0 < glPositiveContourSeparation i j (C, D) := by
      have h₁ := dist_triangle (X i) (glPositiveContourCenter C) (X j)
      have h₂ := dist_triangle (glPositiveContourCenter C) (glPositiveContourCenter D) (X j)
      rw [dist_comm (glPositiveContourCenter D) (X j)] at h₂
      change dist (X i) (glPositiveContourCenter C) + glPositiveContourRadius C < d / 4 at hCloseC
      change dist (X j) (glPositiveContourCenter D) + glPositiveContourRadius D < d / 4 at hCloseD
      change 0 < if i = j then 1 else _
      rw [ite_eq_right h]
      change 0 < dist (glPositiveContourCenter C) (glPositiveContourCenter D) -
        (glPositiveContourRadius C + glPositiveContourRadius D)
      change 0 < dist (X i) (X j) at hd
      dsimp only [d] at hCloseC hCloseD
      linarith only [hd, hCloseC, hCloseD, h₁, h₂]
    refine ⟨k, ?_⟩
    change 0 < min (glPositiveContourMargin i (glPositiveContours i j k).1 f)
      (min (glPositiveContourMargin j (glPositiveContours i j k).2 f)
        (glPositiveContourSeparation i j (glPositiveContours i j k)))
    rw [hPair]
    exact lt_min hMarginC (lt_min hMarginD hsep)

/-- On an active selected closed window, both disks isolate their roots
and both full circles have a uniform denominator floor. -/
theorem glPositiveSelectedContourWindow
    {p : Path LPPlus} (i j N n : ℕ) (T : Time) {u : Time}
    (hp : strictPositive (positiveCanonicalHomeomorph.symm (p u)).val.1) :
    let m := glPositiveContourCatalogue i j
    let ε := huaPickrellContourTolerance N
    let τ (k : ℕ) := huaPickrellLocalContourSwitchTimes m N ε T k p
    let CD := glPositiveContours i j (huaPickrellContourSwitchIndex m N ε T n p)
    let c₁ := glPositiveContourCenter CD.1
    let c₂ := glPositiveContourCenter CD.2
    let r₁ := glPositiveContourRadius CD.1
    let r₂ := glPositiveContourRadius CD.2
    τ n < τ (n+1) → u ∈ Icc (τ n) (τ (n+1)) →
      glPositiveDiskIsolatesZero p i u c₁ r₁ ∧ glPositiveDiskIsolatesZero p j u c₂ r₂ ∧
      (∀ z ∈ sphere c₁ r₁, ε ≤ ‖(p u).val.val z‖) ∧
      (∀ w ∈ sphere c₂ r₂, ε ≤ ‖(p u).val.val w‖) ∧
      (i ≠ j → Disjoint (closedBall c₁ r₁) (closedBall c₂ r₂)) := by
  intro m ε τ CD c₁ c₂ r₁ r₂ hAct hu
  have hM := huaPickrellLocalContourSwitches_margin_through m N
    (huaPickrellContourTolerance_pos N) T p n hAct hu
  change ε ≤ min (glPositiveContourMargin i CD.1 (p u))
    (min (glPositiveContourMargin j CD.2 (p u)) (glPositiveContourSeparation i j CD)) at hM
  have hε : 0 < ε := huaPickrellContourTolerance_pos N
  have hm₁ : ε ≤ glPositiveContourMargin i CD.1 (p u) := hM.trans (min_le_left _ _)
  have hm₂ : ε ≤ glPositiveContourMargin j CD.2 (p u) :=
    hM.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hSep : 0 < glPositiveContourSeparation i j CD :=
    hε.trans_le (hM.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨glPositiveDiskIsolatesZero_of_contourMargin hp CD.1
    (hε.trans_le (hm₁.trans (min_le_left _ _))),
    glPositiveDiskIsolatesZero_of_contourMargin hp CD.2
    (hε.trans_le (hm₂.trans (min_le_left _ _))), ?_, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ sphere c₁ |r₁| := by
      rw [abs_of_pos (glPositiveContourRadius_pos CD.1)]
      exact hz
    exact hm₁.trans ((min_le_right _ _).trans (huaPickrellContourFloor_le (p u).val hz'))
  · intro w hw
    have hw' : w ∈ sphere c₂ |r₂| := by
      rw [abs_of_pos (glPositiveContourRadius_pos CD.2)]
      exact hw
    exact hm₂.trans ((min_le_right _ _).trans (huaPickrellContourFloor_le (p u).val hw'))
  · intro hij
    change 0 < (if i = j then 1 else dist c₁ c₂ - (r₁ + r₂)) at hSep
    rw [ite_eq_right hij, sub_pos] at hSep
    apply disjoint_left.mpr
    intro z hz₁ hz₂
    have htri := dist_triangle c₁ z c₂
    rw [dist_comm c₁ z] at htri
    linarith only [hSep, htri, mem_closedBall.mp hz₁, mem_closedBall.mp hz₂]

/-- A finite prefix eventually covers any compact time interval on a
strict positive entire-function path. -/
theorem tendsto_glPositiveContourCatalogueExit_of_strict (p : Path LPPlus)
    (hp : ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1) (i j : ℕ) :
    Tendsto (fun N => huaPickrellCatalogueExit (glPositiveContourCatalogue i j) N
      (huaPickrellContourTolerance N) (N : Time) p) atTop atTop := by
  let m := glPositiveContourCatalogue i j
  rw [Filter.tendsto_atTop]
  intro t
  obtain ⟨K, hK⟩ := exists_huaPickrellGoodMarginCatalogue (margins := m) (T := t)
    (p := p) (fun u _ => exists_glPositiveContourCatalogue_pos (hp u) i j)
  obtain ⟨L, hL⟩ := exists_nat_ge t
  filter_upwards [eventually_ge_atTop (max K L)] with N hN
  have hNK : K ≤ N := (le_max_left _ _).trans hN
  have htN : t ≤ (N : Time) := hL.trans (by exact_mod_cast (le_max_right K L).trans hN)
  have hGood : p ∈ huaPickrellGoodMarginCatalogue m (2 * huaPickrellContourTolerance N) N t :=
    monotone_huaPickrellGoodMarginCatalogue m t hNK hK
  calc
    t = huaPickrellCatalogueExit m N (huaPickrellContourTolerance N) t p :=
      (huaPickrellCatalogueExit_eq_of_good m N (huaPickrellContourTolerance N) t p hGood).symm
    _ ≤ _ := huaPickrellCatalogueExit_mono m le_rfl le_rfl htN p

/-- Proposition 2.5 transported to the positive entire-function path. -/
theorem ae_glPositiveCanonicalPath_strict (θ : ℝ) (v : UpsilonPlus)
    (hv : strictPositive v.val.1) :
    ∀ᵐ p ∂(positiveCanonicalPathLaw (glBoundaryPathFamily θ v)).toMeasure,
      ∀ t, strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1 := by
  rw [positiveCanonicalPathLaw, ProbabilityMeasure.toMeasure_map,
    positiveCanonicalPathHomeomorph.measurableEmbedding.ae_map_iff]
  filter_upwards [proposition25_strict θ v hv] with p hp t
  change strictPositive (positiveCanonicalHomeomorph.symm (positiveCanonicalHomeomorph (p t))).val.1
  simpa only [Homeomorph.symm_apply_apply] using hp t

/-- The joint selected contour catalogue exhausts every finite time
almost surely on the actual strict-start GL limiting law. -/
theorem ae_tendsto_glPositiveContourCatalogueExit (θ : ℝ) (v : UpsilonPlus)
    (hv : strictPositive v.val.1) :
    ∀ᵐ p ∂(positiveCanonicalPathLaw (glBoundaryPathFamily θ v)).toMeasure, ∀ i j,
      Tendsto (fun N => huaPickrellCatalogueExit (glPositiveContourCatalogue i j) N
        (huaPickrellContourTolerance N) (N : Time) p) atTop atTop :=
  (ae_glPositiveCanonicalPath_strict θ v hv).mono fun p hp i j =>
    tendsto_glPositiveContourCatalogueExit_of_strict p hp i j

end GLNSpde
