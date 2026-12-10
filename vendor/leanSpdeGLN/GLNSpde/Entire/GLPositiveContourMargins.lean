import GLNSpde.Entire.GLPositiveZeroWindows
import GLNSpde.Entire.HuaPickrellMovingContourClocksMargins
import GLNSpde.Entire.HuaPickrellContourStopping

/-! Continuous contour clearances for positive reciprocal zeros in the
moving-contour proof of Proposition 2.20. The clearances are computed
from the particle coordinates so they are continuous on all of LPPlus. -/

noncomputable section

open Set Metric
open scoped Topology

namespace GLNSpde
open Draft

abbrev GLPositiveRationalContour := HuaPickrellRationalContour

/-- All positive contours use the positive real half-line. -/
def glPositiveContourCenter (C : GLPositiveRationalContour) : ℂ :=
  ((C.val.1 : ℝ) : ℂ)

def glPositiveContourRadius (C : GLPositiveRationalContour) : ℝ := C.val.2

theorem glPositiveContourRadius_pos (C : GLPositiveRationalContour) :
    0 < glPositiveContourRadius C :=
  huaPickrellContourRadius_pos C

private theorem glPositiveContourRadius_lt_center (C : GLPositiveRationalContour) :
    glPositiveContourRadius C < (C.val.1 : ℝ) := by
  change (C.val.2 : ℝ) < (C.val.1 : ℝ)
  exact_mod_cast C.property.2

private def glContourLeft (C : GLPositiveRationalContour) : ℝ :=
  (C.val.1 : ℝ) - glPositiveContourRadius C

private def glContourRight (C : GLPositiveRationalContour) : ℝ :=
  (C.val.1 : ℝ) + glPositiveContourRadius C

private theorem glContourLeft_pos (C : GLPositiveRationalContour) : 0 < glContourLeft C :=
  sub_pos.mpr (glPositiveContourRadius_lt_center C)

private theorem glContourRight_pos (C : GLPositiveRationalContour) : 0 < glContourRight C :=
  add_pos ((glPositiveContourRadius_pos C).trans (glPositiveContourRadius_lt_center C))
    (glPositiveContourRadius_pos C)

private def glContourParticle (f : LPPlus) (i : ℕ) : ℝ :=
  (positiveCanonicalHomeomorph.symm f).val.1 i

private theorem continuous_glContourParticle (i : ℕ) :
    Continuous (fun f => glContourParticle f i) :=
  (continuous_apply i).comp ((continuous_fst.comp continuous_subtype_val).comp
    positiveCanonicalHomeomorph.symm.continuous)

private def glContourLowerNeighborMargin (i : ℕ) (C : GLPositiveRationalContour) (f : LPPlus) :
    ℝ :=
  if i = 0 then 1 else glContourParticle f (i - 1) - (glContourLeft C)⁻¹

/-- The selected positive root lies inside its circle and the adjacent
roots lie outside, as certified by continuous margins in particle units. -/
def glPositiveDiskClearance (i : ℕ) (C : GLPositiveRationalContour) : C(LPPlus, ℝ) :=
  ⟨fun f => min (glContourParticle f i - (glContourRight C)⁻¹)
    (min ((glContourLeft C)⁻¹ - glContourParticle f i)
      (min (glContourLowerNeighborMargin i C f)
        ((glContourRight C)⁻¹ - glContourParticle f (i + 1)))), by
    have hL : Continuous (glContourLowerNeighborMargin i C) := by
      change Continuous (fun f : LPPlus =>
        if i = 0 then (1 : ℝ) else glContourParticle f (i - 1) - (glContourLeft C)⁻¹)
      by_cases hi : i = 0
      · simpa only [ite_eq_left hi] using
          (continuous_const : Continuous (fun _ : LPPlus => (1 : ℝ)))
      · simp only [ite_eq_right hi]
        exact Continuous.fun_sub (continuous_glContourParticle (i-1)) continuous_const
    exact ((continuous_glContourParticle i).sub continuous_const).min
      ((continuous_const.sub (continuous_glContourParticle i)).min
        (hL.min (continuous_const.sub (continuous_glContourParticle (i+1)))))⟩

private theorem glPositiveDiskClearance_pos_iff {f : LPPlus}
    (hf : strictPositive (positiveCanonicalHomeomorph.symm f).val.1)
    (i : ℕ) (C : GLPositiveRationalContour) :
    let x := glReciprocalZero (positiveCanonicalHomeomorph.symm f)
    0 < glPositiveDiskClearance i C f ↔
      x i < glContourRight C ∧ glContourLeft C < x i ∧
        (i = 0 ∨ x (i-1) < glContourLeft C) ∧ glContourRight C < x (i+1) := by
  intro x
  have hx (k : ℕ) : 0 < x k := glReciprocalZero_pos _ hf k
  have he (k : ℕ) : glContourParticle f k = (x k)⁻¹ := by
    simp only [x, glReciprocalZero, glContourParticle, inv_inv]
  change 0 < min (glContourParticle f i - (glContourRight C)⁻¹)
    (min ((glContourLeft C)⁻¹ - glContourParticle f i)
      (min (glContourLowerNeighborMargin i C f)
        ((glContourRight C)⁻¹ - glContourParticle f (i+1)))) ↔ _
  simp only [lt_min_iff, sub_pos, he, glContourLowerNeighborMargin]
  rw [inv_lt_inv₀ (glContourRight_pos C) (hx i),
    inv_lt_inv₀ (hx i) (glContourLeft_pos C),
    inv_lt_inv₀ (hx (i+1)) (glContourRight_pos C)]
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    simp only [zero_lt_one, true_or, true_and, hi]
  · rw [ite_eq_right hi, sub_pos, inv_lt_inv₀ (glContourLeft_pos C) (hx (i-1))]
    simp only [hi, false_or]

private theorem dist_glPositiveContourCenter (x : ℝ) (C : GLPositiveRationalContour) :
    dist (x : ℂ) (glPositiveContourCenter C) = |x - (C.val.1 : ℝ)| := by
  rw [glPositiveContourCenter, Complex.isometry_ofReal.dist_eq, Real.dist_eq]

theorem glPositiveContour_excludes_origin (C : GLPositiveRationalContour) :
    (0 : ℂ) ∉ closedBall (glPositiveContourCenter C) (glPositiveContourRadius C) := by
  rw [mem_closedBall, show (0 : ℂ) = ((0 : ℝ) : ℂ) from Complex.ofReal_zero.symm,
    dist_glPositiveContourCenter, zero_sub, abs_neg,
    abs_of_pos ((glPositiveContourRadius_pos C).trans (glPositiveContourRadius_lt_center C))]
  exact (glPositiveContourRadius_lt_center C).not_ge

/-- Positive clearance isolates exactly the chosen root on the strict
positive carrier, including exclusion of all other roots from the boundary. -/
theorem glPositiveDiskIsolatesZero_of_contourMargin {p : Path LPPlus} {i : ℕ} {t : Time}
    (hp : strictPositive (positiveCanonicalHomeomorph.symm (p t)).val.1)
    (C : GLPositiveRationalContour) (hC : 0 < glPositiveDiskClearance i C (p t)) :
    glPositiveDiskIsolatesZero p i t (glPositiveContourCenter C) (glPositiveContourRadius C) := by
  let x := glReciprocalZero (positiveCanonicalHomeomorph.symm (p t))
  have hM := (glPositiveDiskClearance_pos_iff hp i C).mp hC
  have hmono : StrictMono x := strictMono_glReciprocalZero _ hp
  have hdist (j : ℕ) : dist (glReciprocalZeroOnPath p j t : ℂ) (glPositiveContourCenter C) =
      |x j - (C.val.1 : ℝ)| :=
    dist_glPositiveContourCenter _ C
  refine ⟨?_, ?_⟩
  · rw [mem_ball, hdist]
    exact abs_lt.mpr ⟨by dsimp [glContourLeft] at hM; linarith only [hM.2.1],
      by dsimp [glContourRight] at hM; linarith only [hM.1]⟩
  · intro j hji hj
    have hle := mem_closedBall.mp hj
    rw [hdist] at hle
    rcases lt_or_gt_of_ne hji with hji | hij
    · have hi : i ≠ 0 := by omega
      have hlt := (hmono.monotone (show j ≤ i-1 from by omega)).trans_lt
        (hM.2.2.1.resolve_left hi)
      have hlt' : x j < (C.val.1 : ℝ) - glPositiveContourRadius C := hlt
      linarith only [neg_le_of_abs_le hle, hlt']
    · have hlt := hM.2.2.2.trans_le (hmono.monotone (Nat.succ_le_iff.mpr hij))
      have hlt' : (C.val.1 : ℝ) + glPositiveContourRadius C < x j := hlt
      linarith only [le_of_abs_le hle, hlt']

/-- At a strict positive state, one can choose a rational contour of
positive clearance with its closed disk arbitrarily close to the root. -/
theorem exists_glPositiveContourMargin_pos_close {f : LPPlus}
    (hf : strictPositive (positiveCanonicalHomeomorph.symm f).val.1)
    (i : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : GLPositiveRationalContour, 0 < glPositiveDiskClearance i C f ∧
      dist (glReciprocalZero (positiveCanonicalHomeomorph.symm f) i : ℂ)
        (glPositiveContourCenter C) + glPositiveContourRadius C < η := by
  let x := glReciprocalZero (positiveCanonicalHomeomorph.symm f)
  let l : ℝ := if i = 0 then 0 else x (i-1)
  have hx (k : ℕ) : 0 < x k := glReciprocalZero_pos _ hf k
  have hmono : StrictMono x := strictMono_glReciprocalZero _ hf
  have hl0 : 0 ≤ l := by
    by_cases hi : i = 0
    · simp [l, hi]
    · simpa only [l, ite_eq_right hi] using (hx (i-1)).le
  have hl : l < x i := by
    by_cases hi : i = 0
    · simpa only [l, ite_eq_left hi] using hx i
    · simpa only [l, ite_eq_right hi] using hmono (show i-1 < i by omega)
  have hu : x i < x (i+1) := hmono (Nat.lt_succ_self i)
  let ε := min (x i - l) (min (x (i+1) - x i) η)
  have hε : 0 < ε := lt_min (sub_pos.mpr hl) (lt_min (sub_pos.mpr hu) hη)
  have hεl : ε ≤ x i - l := min_le_left _ _
  have hεu : ε ≤ x (i+1) - x i := (min_le_right _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c, hc₁, hc₂⟩ := exists_rat_btwn (show x i - ε / 4 < x i + ε / 4 by linarith)
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hr : (0 : ℝ) < (r : ℝ) := (by positivity : 0 < ε / 4).trans hr₁
  have hcl : l < (c : ℝ) - (r : ℝ) := by linarith
  have hcu : (c : ℝ) + (r : ℝ) < x (i+1) := by linarith
  have hrc : (r : ℝ) < (c : ℝ) := by linarith
  let C : GLPositiveRationalContour := ⟨(c, r), by
    change (0 : ℚ) < r ∧ r < c
    exact ⟨by exact_mod_cast hr, by exact_mod_cast hrc⟩⟩
  refine ⟨C, (glPositiveDiskClearance_pos_iff hf i C).mpr ?_, ?_⟩
  · change x i < (c : ℝ) + (r : ℝ) ∧ (c : ℝ) - (r : ℝ) < x i ∧
      (i = 0 ∨ x (i-1) < (c : ℝ) - (r : ℝ)) ∧ (c : ℝ) + (r : ℝ) < x (i+1)
    refine ⟨by linarith, by linarith, ?_, hcu⟩
    by_cases hi : i = 0
    · exact Or.inl hi
    · exact Or.inr (by simpa only [l, ite_eq_right hi] using hcl)
  · rw [dist_glPositiveContourCenter]
    change |x i - (c : ℝ)| + (r : ℝ) < η
    have hab : |x i - (c : ℝ)| < ε / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

end GLNSpde
