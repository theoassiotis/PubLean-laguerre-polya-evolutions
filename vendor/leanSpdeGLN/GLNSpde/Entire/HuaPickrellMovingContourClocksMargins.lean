import GLNSpde.Entire.HuaPickrellZeroWindows

/-! Continuous isolating-circle margins in the actual canonical
reciprocal coordinates. These margins are continuous on the entire
ambient LP state space, including paths outside Assumption 1.7. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal Topology

namespace GLNSpde
open Draft

/-- The center is measured on the reflected positive half-line. -/
abbrev HuaPickrellRationalContour := {q : ℚ × ℚ // 0 < q.2 ∧ q.2 < q.1}

instance : Nonempty HuaPickrellRationalContour :=
  ⟨⟨(2, 1), by norm_num⟩⟩

private def hpContourRank : ZeroIndex → ℕ := Sum.elim id id

private def hpContourSign : ZeroIndex → ℝ := Sum.elim (fun _ => -1) (fun _ => 1)

private def hpContourSide (i : ZeroIndex) (n : ℕ) : ZeroIndex :=
  i.elim (fun _ => .inl n) (fun _ => .inr n)

private theorem hpContourSide_rank (i : ZeroIndex) : hpContourSide i (hpContourRank i) = i := by
  cases i <;> rfl

/-- Reflect the real rational center back onto the marked side. -/
def huaPickrellContourCenter (i : ZeroIndex) (C : HuaPickrellRationalContour) : ℂ :=
  (hpContourSign i * (C.val.1 : ℝ) : ℝ)

def huaPickrellContourRadius (C : HuaPickrellRationalContour) : ℝ := C.val.2

theorem huaPickrellContourRadius_pos (C : HuaPickrellRationalContour) :
    0 < huaPickrellContourRadius C := by
  change 0 < (C.val.2 : ℝ)
  exact_mod_cast C.property.1

private theorem huaPickrellContourRadius_lt_center (C : HuaPickrellRationalContour) :
    huaPickrellContourRadius C < (C.val.1 : ℝ) := by
  change (C.val.2 : ℝ) < (C.val.1 : ℝ)
  exact_mod_cast C.property.2

theorem huaPickrellContour_excludes_origin (i : ZeroIndex) (C : HuaPickrellRationalContour) :
    (0 : ℂ) ∉ closedBall (huaPickrellContourCenter i C) (huaPickrellContourRadius C) := by
  rw [mem_closedBall, dist_zero_left]
  have hc : 0 < (C.val.1 : ℝ) := (huaPickrellContourRadius_pos C).trans (huaPickrellContourRadius_lt_center C)
  have hn : ‖huaPickrellContourCenter i C‖ = (C.val.1 : ℝ) := by
    cases i <;> simp [huaPickrellContourCenter, hpContourSign, abs_of_pos hc]
  rw [hn]
  exact (huaPickrellContourRadius_lt_center C).not_ge

private def hpContourReflectedParticle (i : ZeroIndex) (n : ℕ) (f : LP (1 / 2)) : ℝ :=
  hpContourSign i * signedParticle (signedCanonicalHomeomorph.symm f) (hpContourSide i n)

private theorem continuous_hpContourReflectedParticle (i : ZeroIndex) (n : ℕ) :
    Continuous (hpContourReflectedParticle i n) :=
  (((continuous_apply (hpContourSide i n)).comp continuous_signedParticle).comp
    signedCanonicalHomeomorph.symm.continuous).const_mul _

private def hpContourReflectedRoot (roots : ZeroIndex → ℝ) (i : ZeroIndex) (n : ℕ) : ℝ :=
  hpContourSign i * roots (hpContourSide i n)

private theorem hpContourReflectedRoot_pos {f : LP (1 / 2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.1 roots) (i : ZeroIndex) (n : ℕ) :
    0 < hpContourReflectedRoot roots i n := by
  cases i with
  | inl i => simpa [hpContourReflectedRoot, hpContourSign, hpContourSide] using h.2.1 n
  | inr i => simpa [hpContourReflectedRoot, hpContourSign, hpContourSide] using h.2.2.2.1 n

private theorem strictMono_hpContourReflectedRoot {f : LP (1 / 2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.1 roots) (i : ZeroIndex) :
    StrictMono (hpContourReflectedRoot roots i) := by
  intro n m hnm
  cases i with
  | inl i => simpa [hpContourReflectedRoot, hpContourSign, hpContourSide] using neg_lt_neg (h.1 hnm)
  | inr i => simpa [hpContourReflectedRoot, hpContourSign, hpContourSide] using h.2.2.1 hnm

private theorem hpContourReflectedParticle_eq_inv {f : LP (1 / 2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.1 roots) (i : ZeroIndex) (n : ℕ) :
    hpContourReflectedParticle i n f = (hpContourReflectedRoot roots i n)⁻¹ := by
  unfold hpContourReflectedParticle hpContourReflectedRoot
  rw [signedParticle_eq_inv_labelsSignedZeros h]
  cases i <;> simp [hpContourSign]

/-- The label is inside the circle and its two adjacent labels are
outside. Positive reciprocal coordinates express all four strict
inequalities by a single continuous margin. -/
def huaPickrellDiskClearance (i : ZeroIndex) (C : HuaPickrellRationalContour) :
    C(LP (1 / 2), ℝ) := by
  let k := hpContourRank i
  let l : ℝ := (C.val.1 : ℝ) - huaPickrellContourRadius C
  let u : ℝ := (C.val.1 : ℝ) + huaPickrellContourRadius C
  let y := hpContourReflectedParticle i
  let L (f : LP (1 / 2)) : ℝ := if k = 0 then 1 else y (k-1) f - l⁻¹
  exact ⟨fun f => min (y k f - u⁻¹) (min (l⁻¹ - y k f) (min (L f) (u⁻¹ - y (k+1) f))), by
    have hY (n : ℕ) := continuous_hpContourReflectedParticle i n
    have hL : Continuous L := by
      by_cases hk : k = 0
      · simpa only [L, ite_eq_left hk] using (continuous_const : Continuous (fun _ : LP (1 / 2) => (1 : ℝ)))
      · simp only [L, ite_eq_right hk]
        exact (hY (k-1)).sub continuous_const
    exact ((hY k).sub continuous_const).min
      ((continuous_const.sub (hY k)).min (hL.min (continuous_const.sub (hY (k+1)))))⟩

private theorem huaPickrellContourMargin_pos_iff {f : LP (1 / 2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.1 roots) (i : ZeroIndex) (C : HuaPickrellRationalContour) :
    let k := hpContourRank i
    let l : ℝ := (C.val.1 : ℝ) - huaPickrellContourRadius C
    let u : ℝ := (C.val.1 : ℝ) + huaPickrellContourRadius C
    let r := hpContourReflectedRoot roots i
    0 < huaPickrellDiskClearance i C f ↔
      r k < u ∧ l < r k ∧ (k = 0 ∨ r (k-1) < l) ∧ u < r (k+1) := by
  let k := hpContourRank i
  let l : ℝ := (C.val.1 : ℝ) - huaPickrellContourRadius C
  let u : ℝ := (C.val.1 : ℝ) + huaPickrellContourRadius C
  let r := hpContourReflectedRoot roots i
  have hl : 0 < l := sub_pos.mpr (huaPickrellContourRadius_lt_center C)
  have hu : 0 < u := add_pos ((huaPickrellContourRadius_pos C).trans
    (huaPickrellContourRadius_lt_center C)) (huaPickrellContourRadius_pos C)
  have hr (n : ℕ) : 0 < r n := hpContourReflectedRoot_pos h i n
  change 0 < min (hpContourReflectedParticle i k f - u⁻¹) (min
    (l⁻¹ - hpContourReflectedParticle i k f) (min
      (if k = 0 then 1 else hpContourReflectedParticle i (k-1) f - l⁻¹)
      (u⁻¹ - hpContourReflectedParticle i (k+1) f))) ↔
    r k < u ∧ l < r k ∧ (k = 0 ∨ r (k-1) < l) ∧ u < r (k+1)
  simp only [lt_min_iff, sub_pos, hpContourReflectedParticle_eq_inv h]
  change (u⁻¹ < (r k)⁻¹ ∧ (r k)⁻¹ < l⁻¹ ∧
      0 < (if k = 0 then 1 else (r (k-1))⁻¹ - l⁻¹) ∧ (r (k+1))⁻¹ < u⁻¹) ↔ _
  rw [inv_lt_inv₀ hu (hr k), inv_lt_inv₀ (hr k) hl, inv_lt_inv₀ (hr (k+1)) hu]
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
    simp only [zero_lt_one, true_and, hk, true_or]
  · rw [ite_eq_right hk, sub_pos, inv_lt_inv₀ hl (hr (k-1))]
    simp only [hk, false_or]

private theorem huaPickrellContour_dist_eq (roots : ZeroIndex → ℝ)
    (i j : ZeroIndex) (C : HuaPickrellRationalContour) :
    dist (roots j : ℂ) (huaPickrellContourCenter i C) =
      |hpContourSign i * roots j - (C.val.1 : ℝ)| := by
  rw [huaPickrellContourCenter, Complex.isometry_ofReal.dist_eq, Real.dist_eq]
  cases i with
  | inl i =>
    rw [show roots j - hpContourSign (.inl i) * (C.val.1 : ℝ) =
      -(hpContourSign (.inl i) * roots j - (C.val.1 : ℝ)) by simp [hpContourSign]; ring, abs_neg]
  | inr i => simp [hpContourSign]

/-- A positive continuous margin is a certificate that the chosen
closed disk isolates the marked simple zero. -/
theorem huaPickrellDiskIsolatesZero_of_contourMargin {p : Path (LP (1 / 2))}
    {roots : Time → ZeroIndex → ℝ} {t : Time}
    (h : labelsSignedZeros (p t).1 (roots t)) (i : ZeroIndex)
    (C : HuaPickrellRationalContour) (hC : 0 < huaPickrellDiskClearance i C (p t)) :
    huaPickrellDiskIsolatesZero p roots i t (huaPickrellContourCenter i C) (huaPickrellContourRadius C) := by
  let k := hpContourRank i
  let r := hpContourReflectedRoot (roots t) i
  have hM := (huaPickrellContourMargin_pos_iff h i C).mp hC
  have hrad := huaPickrellContourRadius_lt_center C
  have hmono : StrictMono r := strictMono_hpContourReflectedRoot h i
  have hdist (j : ℕ) :
      dist (roots t (hpContourSide i j) : ℂ) (huaPickrellContourCenter i C) =
        |r j - (C.val.1 : ℝ)| := huaPickrellContour_dist_eq (roots t) i (hpContourSide i j) C
  have hInside : (roots t i : ℂ) ∈ ball (huaPickrellContourCenter i C) (huaPickrellContourRadius C) := by
    have he : roots t i = roots t (hpContourSide i (hpContourRank i)) :=
      congrArg (roots t) (hpContourSide_rank i).symm
    rw [mem_ball, he, hdist]
    apply abs_lt.mpr
    refine ⟨?_, ?_⟩
    · linarith only [hM.2.1]
    · linarith only [hM.1]
  refine ⟨hInside, (h.2.2.2.2.1 _).2 ⟨i, rfl⟩, h.2.2.2.2.2 i, ?_⟩
  intro z hz hz' hZero
  obtain ⟨j, rfl⟩ := (h.2.2.2.2.1 z).mp hZero
  have hne : j ≠ i := fun he => hz' (by rw [he])
  have hCases : (∃ n, j = hpContourSide i n) ∨ hpContourSign i * roots t j < 0 := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact Or.inl ⟨j, rfl⟩
      | inr j => exact Or.inr (by simpa [hpContourSign] using neg_lt_zero.mpr (h.2.2.2.1 j))
    | inr i =>
      cases j with
      | inl j => exact Or.inr (by simpa [hpContourSign] using h.2.1 j)
      | inr j => exact Or.inl ⟨j, rfl⟩
  have hzle := mem_closedBall.mp hz
  rcases hCases with ⟨n, rfl⟩ | hOther
  · rw [hdist] at hzle
    have hn : n ≠ k := fun he => hne (he ▸ hpContourSide_rank i)
    rcases lt_or_gt_of_ne hn with hnk | hkn
    · have hk' : k ≠ 0 := by omega
      have hle := hmono.monotone (show n ≤ k-1 from by omega)
      have hlt := hle.trans_lt (hM.2.2.1.resolve_left hk')
      rw [abs_of_neg (by linarith only [hlt, huaPickrellContourRadius_pos C])] at hzle
      linarith only [hzle, hlt]
    · have hle := hmono.monotone (Nat.succ_le_iff.mpr hkn)
      have hlt := hM.2.2.2.trans_le hle
      rw [abs_of_pos (by linarith only [hlt, huaPickrellContourRadius_pos C])] at hzle
      linarith only [hzle, hlt]
  · rw [huaPickrellContour_dist_eq] at hzle
    rw [abs_of_neg (by linarith only [hOther, hrad, huaPickrellContourRadius_pos C])] at hzle
    linarith only [hOther, hrad, hzle]


/-- Each simple signed label has a rational contour with positive
margin, arbitrarily close to its root in the closed-disk radius bound. -/
theorem exists_huaPickrellContourMargin_pos_close
    {f : LP (1 / 2)} {roots : ZeroIndex → ℝ} (h : labelsSignedZeros f.1 roots)
    (i : ZeroIndex) {η : ℝ} (hη : 0 < η) :
    ∃ C : HuaPickrellRationalContour, 0 < huaPickrellDiskClearance i C f ∧
      dist (roots i : ℂ) (huaPickrellContourCenter i C) + huaPickrellContourRadius C < η := by
  let k := hpContourRank i
  let u := hpContourReflectedRoot roots i
  let L : ℝ := if k = 0 then 0 else u (k-1)
  have hmono := strictMono_hpContourReflectedRoot h i
  have hu (j : ℕ) : 0 < u j := hpContourReflectedRoot_pos h i j
  have hL0 : 0 ≤ L := by
    by_cases hk : k = 0
    · simp [L, hk]
    · simpa [L, hk] using (hu (k-1)).le
  have hL : L < u k := by
    by_cases hk : k = 0
    · simpa [L, hk] using hu k
    · simpa [L, hk] using hmono (show k-1 < k by omega)
  have hU : u k < u (k+1) := hmono (Nat.lt_succ_self k)
  let ε := min (u k - L) (min (u (k+1) - u k) η)
  have hε : 0 < ε := lt_min (sub_pos.mpr hL) (lt_min (sub_pos.mpr hU) hη)
  have hεL : ε ≤ u k - L := min_le_left _ _
  have hεU : ε ≤ u (k+1) - u k := (min_le_right _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c, hc₁, hc₂⟩ := exists_rat_btwn (show u k - ε / 4 < u k + ε / 4 by linarith)
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hr : (0 : ℝ) < (r : ℝ) := (by positivity : (0 : ℝ) < ε / 4).trans hr₁
  have hcl : L < (c : ℝ) - (r : ℝ) := by linarith
  have hcu : (c : ℝ) + (r : ℝ) < u (k+1) := by linarith
  have hrc : (r : ℝ) < (c : ℝ) := by linarith
  let C : HuaPickrellRationalContour := ⟨(c, r), by
    change (0 : ℚ) < r ∧ r < c
    exact ⟨by exact_mod_cast hr, by exact_mod_cast hrc⟩⟩
  refine ⟨C, (huaPickrellContourMargin_pos_iff h i C).2 ?_, ?_⟩
  · change u k < (c : ℝ) + (r : ℝ) ∧ (c : ℝ) - (r : ℝ) < u k ∧
      (k = 0 ∨ u (k-1) < (c : ℝ) - (r : ℝ)) ∧ (c : ℝ) + (r : ℝ) < u (k+1)
    refine ⟨by linarith, by linarith, ?_, hcu⟩
    by_cases hk : k = 0
    · exact Or.inl hk
    · exact Or.inr (by simpa only [L, ite_eq_right hk] using hcl)
  · rw [huaPickrellContour_dist_eq]
    have he : hpContourSign i * roots i = u k := by
      change _ = hpContourSign i * roots (hpContourSide i (hpContourRank i))
      rw [hpContourSide_rank]
    rw [he]
    change |u k - (c : ℝ)| + (r : ℝ) < η
    have hab : |u k - (c : ℝ)| < ε / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

/-- A common positive margin for two isolating contours with disjoint
closed disks. The positivity of the third term gives disjointness. -/
def huaPickrellContourPairMargin (i j : ZeroIndex) (CD : HuaPickrellRationalContour × HuaPickrellRationalContour) :
    C(LP (1 / 2), ℝ) :=
  ⟨fun f => min (huaPickrellDiskClearance i CD.1 f)
    (min (huaPickrellDiskClearance j CD.2 f)
      (dist (huaPickrellContourCenter i CD.1) (huaPickrellContourCenter j CD.2) -
        huaPickrellContourRadius CD.1 - huaPickrellContourRadius CD.2)),
    (huaPickrellDiskClearance i CD.1).continuous.min
      ((huaPickrellDiskClearance j CD.2).continuous.min continuous_const)⟩

theorem huaPickrellContourPairMargin_pos_iff (i j : ZeroIndex)
    (CD : HuaPickrellRationalContour × HuaPickrellRationalContour) (f : LP (1 / 2)) :
    0 < huaPickrellContourPairMargin i j CD f ↔
      0 < huaPickrellDiskClearance i CD.1 f ∧ 0 < huaPickrellDiskClearance j CD.2 f ∧
      huaPickrellContourRadius CD.1 + huaPickrellContourRadius CD.2 <
        dist (huaPickrellContourCenter i CD.1) (huaPickrellContourCenter j CD.2) := by
  change 0 < min _ (min _ _) ↔ _
  simp only [lt_min_iff, sub_sub, sub_pos]

theorem injective_hpContourRoots {f : LP (1 / 2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.1 roots) : Function.Injective roots := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (h.1.injective hij)
    | inr j => exact False.elim ((h.2.1 i).not_ge (hij ▸ (h.2.2.2.1 j).le))
  | inr i =>
    cases j with
    | inl j => exact False.elim ((h.2.1 j).not_ge (hij ▸ (h.2.2.2.1 i).le))
    | inr j => exact congrArg Sum.inr (h.2.2.1.injective hij)

/-- At any state satisfying Assumption 1.7, any two distinct labels
admit rational contours with a positive common margin. -/
theorem exists_huaPickrellContourPairMargin_pos {f : LP (1 / 2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.1 roots) {i j : ZeroIndex} (hij : i ≠ j) :
    ∃ CD : HuaPickrellRationalContour × HuaPickrellRationalContour,
      0 < huaPickrellContourPairMargin i j CD f := by
  let d : ℝ := dist (roots i : ℂ) (roots j : ℂ)
  have hd : 0 < d := dist_pos.mpr fun he => hij
    (injective_hpContourRoots h (Complex.ofReal_injective he))
  obtain ⟨C, hC, hCloseC⟩ := exists_huaPickrellContourMargin_pos_close h i (η := d / 4) (by positivity)
  obtain ⟨D, hD, hCloseD⟩ := exists_huaPickrellContourMargin_pos_close h j (η := d / 4) (by positivity)
  refine ⟨(C, D), (huaPickrellContourPairMargin_pos_iff i j (C, D) f).2 ⟨hC, hD, ?_⟩⟩
  have h₁ := dist_triangle (roots i : ℂ) (huaPickrellContourCenter i C) (roots j : ℂ)
  have h₂ := dist_triangle (huaPickrellContourCenter i C) (huaPickrellContourCenter j D) (roots j : ℂ)
  rw [dist_comm (huaPickrellContourCenter j D)] at h₂
  change _ < dist (huaPickrellContourCenter i C) (huaPickrellContourCenter j D)
  linarith only [hd, hCloseC, hCloseD, h₁, h₂]

theorem huaPickrellDisjointClosedBalls_of_contourPairMargin
    (i j : ZeroIndex) (CD : HuaPickrellRationalContour × HuaPickrellRationalContour) (f : LP (1 / 2))
    (h : 0 < huaPickrellContourPairMargin i j CD f) :
    Disjoint (closedBall (huaPickrellContourCenter i CD.1) (huaPickrellContourRadius CD.1))
      (closedBall (huaPickrellContourCenter j CD.2) (huaPickrellContourRadius CD.2)) := by
  obtain ⟨_, _, hdisj⟩ := (huaPickrellContourPairMargin_pos_iff i j CD f).mp h
  apply Set.disjoint_left.mpr
  intro z hi hj
  have htri := dist_triangle (huaPickrellContourCenter i CD.1) z (huaPickrellContourCenter j CD.2)
  rw [dist_comm (huaPickrellContourCenter i CD.1) z] at htri
  linarith only [hdisj, htri, mem_closedBall.mp hi, mem_closedBall.mp hj]

end GLNSpde
