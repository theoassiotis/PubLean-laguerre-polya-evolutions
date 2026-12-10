import GLNSpde.Entire.HuaPickrellReciprocalGraph

/-! A fixed circle can isolate the marked zero on a neighborhood of each
time in Assumption 1.7. The construction uses the checked canonical path
representation and the two ordered half-lines. -/

noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace GLNSpde
open Draft

/-- Every prescribed simple ordered zero label varies continuously. -/
theorem continuous_huaPickrellRoots_of_labelsSignedZeros {p : Path (LP (1/2))}
    {roots : Time → ZeroIndex → ℝ} (h : ∀ t, labelsSignedZeros (p t).1 (roots t)) :
    Continuous roots := by
  apply continuous_pi
  intro i
  let y (t : Time) := ((huaPickrellReciprocalGraphPath p) t).2 i
  have hy : Continuous y := (continuous_apply i).comp
    (continuous_snd.comp (huaPickrellReciprocalGraphPath p).continuous)
  have hEq (t : Time) : y t = (roots t i)⁻¹ := signedParticle_eq_inv_labelsSignedZeros (h t) i
  have hne (t : Time) : y t ≠ 0 := by
    rw [hEq]
    rcases h t with ⟨_, hN, _, hP, _, _⟩
    cases i with
    | inl j => exact inv_ne_zero (hN j).ne
    | inr j => exact inv_ne_zero (hP j).ne'
  have hg : (fun t => (y t)⁻¹) = fun t => roots t i := by
    funext t
    rw [hEq, inv_inv]
  exact hg ▸ hy.inv₀ hne

theorem eventually_isolatingInterval_of_positive_strictMono
    {q : Time → ℕ → ℝ} (hC : ∀ i, Continuous (fun t => q t i))
    (hMono : ∀ t, StrictMono (q t)) (hPos : ∀ t i, 0 < q t i) (t₀ : Time) (i : ℕ) :
    ∃ r > 0, r < q t₀ i ∧
      ∀ᶠ t in 𝓝 t₀, |q t i - q t₀ i| < r ∧ ∀ j ≠ i, r < |q t j - q t₀ i| := by
  let L (t : Time) := if i = 0 then 0 else q t (i - 1)
  let R (t : Time) := q t (i + 1)
  let c := q t₀ i
  have hL : L t₀ < c := by
    by_cases hi : i = 0
    · simpa [L, c, hi] using hPos t₀ i
    · simpa [L, c, hi] using (hMono t₀) (show i - 1 < i by omega)
  have hR : c < R t₀ := hMono t₀ (Nat.lt_succ_self i)
  let r := min c (min (c - L t₀) (R t₀ - c)) / 2
  have hGap : 0 < min c (min (c - L t₀) (R t₀ - c)) :=
    lt_min (hPos t₀ i) (lt_min (sub_pos.mpr hL) (sub_pos.mpr hR))
  have hr : 0 < r := half_pos hGap
  have hrB (b : ℝ) (hb : min c (min (c - L t₀) (R t₀ - c)) ≤ b) : r < b :=
    (half_lt_self hGap).trans_le hb
  have hrc : r < c := hrB _ (min_le_left _ _)
  have hrL : L t₀ < c - r := by
    have h := hrB _ ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hrR : c + r < R t₀ := by
    have h := hrB _ ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hLC : Continuous L := by
    by_cases hi : i = 0
    · simpa [L, hi] using (continuous_const : Continuous (fun _ : Time => (0 : ℝ)))
    · simpa [L, hi] using hC (i - 1)
  have hNear := ((continuous_abs.comp ((hC i).sub continuous_const)).continuousAt.tendsto :
      Tendsto (fun t => |q t i - c|) (𝓝 t₀) (𝓝 |q t₀ i - c|)).eventually_lt_const
        (show |q t₀ i - c| < r from by simpa [c] using hr)
  refine ⟨r, hr, hrc, ?_⟩
  filter_upwards [hLC.continuousAt.tendsto.eventually_lt_const hrL,
    (hC (i + 1)).continuousAt.tendsto.eventually_const_lt hrR, hNear] with t htl htr ht
  refine ⟨ht, ?_⟩
  intro j hj
  rcases lt_or_gt_of_ne hj with hji | hij
  · have h0 : i ≠ 0 := by omega
    have hle : q t j ≤ L t := by
      rw [show L t = q t (i-1) from ite_eq_right h0]
      exact (hMono t).monotone (by omega)
    rw [abs_of_neg (by linarith)]
    linarith
  · have hle : R t ≤ q t j := (hMono t).monotone (by omega)
    rw [abs_of_pos (by linarith)]
    linarith

private theorem eventually_isolatingIntervals_of_labels {p : Path (LP (1/2))}
    {roots : Time → ZeroIndex → ℝ} (h : ∀ t, labelsSignedZeros (p t).1 (roots t))
    (t₀ : Time) (i : ZeroIndex) :
    ∃ r > 0, ∀ᶠ t in 𝓝 t₀,
      |roots t i - roots t₀ i| < r ∧ ∀ j ≠ i, r < |roots t j - roots t₀ i| := by
  have hC (i : ZeroIndex) : Continuous (fun t => roots t i) :=
    (continuous_apply i).comp (continuous_huaPickrellRoots_of_labelsSignedZeros h)
  have hPos (t : Time) (j : ℕ) : 0 < roots t (.inr j) := (h t).2.2.2.1 j
  have hNeg (t : Time) (j : ℕ) : roots t (.inl j) < 0 := (h t).2.1 j
  cases i with
  | inl i =>
    let q (t : Time) (j : ℕ) := -roots t (.inl j)
    obtain ⟨r, hr, hrc, he⟩ := eventually_isolatingInterval_of_positive_strictMono
      (q := q) (fun j => (hC (.inl j)).neg)
      (fun t _ _ hlt => neg_lt_neg ((h t).1 hlt))
      (fun t j => neg_pos.mpr (hNeg t j)) t₀ i
    refine ⟨r, hr, ?_⟩
    filter_upwards [he] with t ht
    have hAbs (j : ℕ) : |roots t (.inl j) - roots t₀ (.inl i)| = |q t j - q t₀ i| := by
      rw [show q t j - q t₀ i = -(roots t (.inl j) - roots t₀ (.inl i)) from by
        dsimp [q]; ring, abs_neg]
    refine ⟨by rw [hAbs]; exact ht.1, ?_⟩
    intro j hj
    cases j with
    | inl j =>
      rw [hAbs]
      exact ht.2 j (fun e => hj (congrArg Sum.inl e))
    | inr j =>
      rw [abs_of_pos (by linarith [hPos t j, hNeg t₀ i])]
      change r < -roots t₀ (.inl i) at hrc
      linarith [hPos t j]
  | inr i =>
    obtain ⟨r, hr, hrc, he⟩ := eventually_isolatingInterval_of_positive_strictMono
      (fun j => hC (.inr j)) (fun t => (h t).2.2.1) hPos t₀ i
    refine ⟨r, hr, ?_⟩
    filter_upwards [he] with t ht
    refine ⟨ht.1, ?_⟩
    intro j hj
    cases j with
    | inl j =>
      rw [abs_of_neg (by linarith [hNeg t j, hPos t₀ i])]
      linarith [hNeg t j]
    | inr j => exact ht.2 j (fun e => hj (congrArg Sum.inr e))

/-- A single circle isolates the marked simple zero on a neighborhood of
a deterministic time. Both signs and the first rank on either side are covered. -/
theorem eventually_isolatingCircle_of_labelsSignedZeros {p : Path (LP (1/2))}
    {roots : Time → ZeroIndex → ℝ} (h : ∀ t, labelsSignedZeros (p t).1 (roots t))
    (t₀ : Time) (i : ZeroIndex) :
    ∃ r > 0, ∀ᶠ t in 𝓝 t₀,
      let c : ℂ := roots t₀ i
      let u : ℂ := roots t i
      u ∈ ball c r ∧ (p t).1.1 u = 0 ∧ deriv (p t).1.1 u ≠ 0 ∧
        ∀ z ∈ closedBall c r, z ≠ u → (p t).1.1 z ≠ 0 := by
  obtain ⟨r, hr, he⟩ := eventually_isolatingIntervals_of_labels h t₀ i
  refine ⟨r, hr, ?_⟩
  filter_upwards [he] with t ht
  rcases h t with ⟨_, _, _, _, hZero, hSimple⟩
  refine ⟨?_, (hZero _).2 ⟨i, rfl⟩, hSimple i, ?_⟩
  · simpa only [mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq] using ht.1
  · intro z hz hne hZ
    obtain ⟨j, rfl⟩ := (hZero z).1 hZ
    have hj : j ≠ i := fun he => hne (by rw [he])
    exact (ht.2 j hj).not_ge (by
      simpa only [mem_closedBall, Complex.isometry_ofReal.dist_eq, Real.dist_eq] using hz)

end GLNSpde
