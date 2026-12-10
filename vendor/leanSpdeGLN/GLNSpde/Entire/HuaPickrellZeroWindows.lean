import GLNSpde.Entire.HuaPickrellFixedContour
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Deterministic compact-time contour windows for the signed zero
labels in Proposition 1.8 of arXiv:2605.06429v1. -/

noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace GLNSpde
open Draft

/-- A fixed disk contains the marked simple zero in its interior and
every other point of the closed disk has nonzero entire-function value. -/
def huaPickrellDiskIsolatesZero (p : Path (LP (1/2)))
    (roots : Time → ZeroIndex → ℝ) (i : ZeroIndex) (t : Time) (center : ℂ)
    (radius : ℝ) : Prop :=
  let u : ℂ := roots t i
  u ∈ ball center radius ∧ (p t).1.1 u = 0 ∧ deriv (p t).1.1 u ≠ 0 ∧
    ∀ z ∈ closedBall center radius, z ≠ u → (p t).1.1 z ≠ 0

/-- A continuous nonzero real spectral mark stays in a sufficiently
small rational disk. Its closed disk stays inside the originally chosen
ball and avoids the origin. -/
theorem eventually_mem_rationalDisk_of_continuousAt_ne_zero (x : Time → ℝ) (s : Time)
    (hC : ContinuousAt x s) (hx : x s ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∃ c r : ℚ, 0 < r ∧ (0 : ℂ) ∉ closedBall ((c : ℝ) : ℂ) (r : ℝ) ∧
      closedBall ((c : ℝ) : ℂ) (r : ℝ) ⊆ closedBall (x s : ℂ) R ∧
      ∀ᶠ t in 𝓝 s, (x t : ℂ) ∈ ball ((c : ℝ) : ℂ) (r : ℝ) := by
  let X₀ := x s
  let ε := min R |X₀|
  have hε : 0 < ε := lt_min hR (abs_pos.mpr hx)
  have hεR : ε ≤ R := min_le_left _ _
  have hεx : ε ≤ |X₀| := min_le_right _ _
  obtain ⟨c, hc₁, hc₂⟩ := exists_rat_btwn
    (show X₀ - ε / 4 < X₀ + ε / 4 by linarith)
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn
    (show ε / 4 < ε / 2 by linarith)
  let C : ℂ := (c : ℝ)
  let X : ℂ := X₀
  have hDist : dist X C < ε / 4 := by
    change dist (X₀ : ℂ) ((c : ℝ) : ℂ) < ε / 4
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hDist' : dist C X < ε / 4 := by rwa [dist_comm]
  have hX0 : dist (0 : ℂ) X = |X₀| := by
    change dist ((0 : ℝ) : ℂ) (X₀ : ℂ) = |X₀|
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, zero_sub, abs_neg]
  have hNoOrigin : (0 : ℂ) ∉ closedBall C (r : ℝ) := by
    intro hz
    have hTri := dist_triangle (0 : ℂ) C X
    rw [hX0] at hTri
    have hz' := mem_closedBall.mp hz
    linarith
  have hSub : closedBall C (r : ℝ) ⊆ closedBall X R := by
    intro z hz
    apply mem_closedBall.mpr
    have hTri := dist_triangle z C X
    have hz' := mem_closedBall.mp hz
    linarith
  have hRoot : ContinuousAt (fun t : Time => (x t : ℂ)) s :=
    Complex.continuous_ofReal.continuousAt.comp hC
  have hAt : (x s : ℂ) ∈ ball C (r : ℝ) := mem_ball.mpr (hDist.trans hr₁)
  have hNear : ∀ᶠ t in 𝓝 s, (x t : ℂ) ∈ ball C (r : ℝ) :=
    hRoot (isOpen_ball.mem_nhds hAt)
  exact ⟨c, r, by exact_mod_cast ((by positivity : 0 ≤ ε / 4).trans_lt hr₁), hNoOrigin, hSub, hNear⟩

/-- Near every time there is a rational real center and rational radius
with a fixed disk isolating the marked zero and excluding the origin. -/
theorem eventually_huaPickrellRationalDiskIsolatesZero {p : Path (LP (1/2))}
    {roots : Time → ZeroIndex → ℝ} (h : ∀ t, labelsSignedZeros (p t).1 (roots t))
    (i : ZeroIndex) (s : Time) :
    ∃ c r : ℚ, 0 < r ∧ (0 : ℂ) ∉ closedBall ((c : ℝ) : ℂ) (r : ℝ) ∧
      ∀ᶠ t in 𝓝 s, huaPickrellDiskIsolatesZero p roots i t ((c : ℝ) : ℂ) (r : ℝ) := by
  obtain ⟨R, hR, hIso⟩ := eventually_isolatingCircle_of_labelsSignedZeros h s i
  have hx : roots s i ≠ 0 := by
    rcases h s with ⟨_, hNeg, _, hPos, _, _⟩
    cases i with
    | inl j => exact (hNeg j).ne
    | inr j => exact (hPos j).ne'
  have hc : Continuous (fun t => roots t i) := (continuous_apply i).comp (continuous_huaPickrellRoots_of_labelsSignedZeros h)
  obtain ⟨c,r,hr,hOrigin,hSub,hNear⟩ := eventually_mem_rationalDisk_of_continuousAt_ne_zero
    (fun t => roots t i) s hc.continuousAt hx hR
  refine ⟨c,r,hr,hOrigin,?_⟩
  filter_upwards [hIso, hNear] with t ht hInside
  exact ⟨hInside, ht.2.1, ht.2.2.1, fun z hz hne => ht.2.2.2 z (hSub hz) hne⟩

/-- The endpoints of the uniform time partition into `N` intervals. -/
def huaPickrellZeroWindowGrid (T : Time) (N j : ℕ) : Time :=
  T * (j : Time) / (N : Time)

/-- A closed interval in the deterministic uniform time partition. -/
def huaPickrellZeroWindow (T : Time) (N : ℕ) (j : Fin N) : Set Time :=
  Icc (huaPickrellZeroWindowGrid T N j.val) (huaPickrellZeroWindowGrid T N (j.val + 1))

@[simp] theorem huaPickrellZeroWindowGrid_zero (T : Time) (N : ℕ) :
    huaPickrellZeroWindowGrid T N 0 = 0 := by
  simp [huaPickrellZeroWindowGrid]

/-- At positive horizons the grid times are strictly increasing. -/
theorem strictMono_huaPickrellZeroWindowGrid {T : Time} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    StrictMono (huaPickrellZeroWindowGrid T N) := by
  intro a b hab
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (by exact_mod_cast hab) hT) (by exact_mod_cast hN)

private theorem monotone_huaPickrellZeroWindowGrid (T : Time) (N : ℕ) :
    Monotone (huaPickrellZeroWindowGrid T N) := by
  intro a b hab
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) bot_le) bot_le

private theorem finUnion_consecutiveIcc (g : ℕ → Time) (hg : Monotone g) (n : ℕ) :
    (⋃ j : Fin (n+1), Icc (g j.val) (g (j.val+1))) = Icc (g 0) (g (n+1)) := by
  induction n with
  | zero =>
    ext t
    constructor
    · intro ht
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      have h : j.val = 0 := by omega
      simpa only [h] using hj
    · intro ht
      exact mem_iUnion.mpr ⟨0, ht⟩
  | succ n ih =>
    rw [Set.iUnion_fin_add_one_eq_iUnion_castSucc]
    change ((⋃ j : Fin (n+1), Icc (g j.val) (g (j.val+1))) ∪
      Icc (g (n+1)) (g (n+1+1))) = Icc (g 0) (g (n+1+1))
    rw [ih]
    exact Icc_union_Icc_eq_Icc (hg (Nat.zero_le _)) (hg (Nat.le_succ _))

/-- The endpoint with index `N` is the prescribed horizon. -/
theorem huaPickrellZeroWindowGrid_last (T : Time) {N : ℕ} (hN : 0 < N) :
    huaPickrellZeroWindowGrid T N N = T := by
  unfold huaPickrellZeroWindowGrid
  exact mul_div_cancel_right₀ _ (by exact_mod_cast hN.ne')

/-- The grid covers every point of the compact time prefix, including
both endpoints and the degenerate prefix at time zero. -/
theorem iUnion_huaPickrellZeroWindow (T : Time) {N : ℕ} (hN : 0 < N) :
    (⋃ j : Fin N, huaPickrellZeroWindow T N j) = Icc 0 T := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [show (⋃ j : Fin (n+1), huaPickrellZeroWindow T (n+1) j) =
      ⋃ j : Fin (n+1), Icc (huaPickrellZeroWindowGrid T (n+1) j.val)
        (huaPickrellZeroWindowGrid T (n+1) (j.val+1)) from rfl,
    finUnion_consecutiveIcc _ (monotone_huaPickrellZeroWindowGrid _ _),
    huaPickrellZeroWindowGrid_last T hN]
  rw [huaPickrellZeroWindowGrid_zero]

private theorem dist_huaPickrellZeroWindow_le_mesh {T : Time} {N : ℕ}
    {j : Fin N} {t : Time} (ht : t ∈ huaPickrellZeroWindow T N j) :
    dist t (huaPickrellZeroWindowGrid T N j.val) ≤ (T : ℝ) / (N : ℝ) := by
  have hLeft : (huaPickrellZeroWindowGrid T N j.val : ℝ) ≤ (t : ℝ) :=
    NNReal.coe_le_coe.mpr ht.1
  have hRight : (t : ℝ) ≤ (huaPickrellZeroWindowGrid T N (j.val + 1) : ℝ) :=
    NNReal.coe_le_coe.mpr ht.2
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hLeft)]
  calc
    _ ≤ (huaPickrellZeroWindowGrid T N (j.val + 1) : ℝ) -
        (huaPickrellZeroWindowGrid T N j.val : ℝ) := sub_le_sub_right hRight _
    _ = _ := by
      simp only [huaPickrellZeroWindowGrid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_add, NNReal.coe_one, Nat.cast_add, Nat.cast_one]
      ring

/-- Uniform deterministic time windows turn a local fixed choice into a
finite choice on each closed interval of a compact prefix. -/
theorem exists_uniformTimeWindows_of_eventually {A : Type*} (P : Time → A → Prop)
    (h : ∀ s : Time, ∃ a : A, ∀ᶠ t in 𝓝 s, P t a) (T : Time) :
    ∃ N : ℕ, 0 < N ∧ (⋃ j : Fin N, huaPickrellZeroWindow T N j) = Icc 0 T ∧
      ∃ a : Fin N → A, ∀ j : Fin N, ∀ t ∈ huaPickrellZeroWindow T N j, P t (a j) := by
  choose a ha using h
  let U (s : Time) := {t | P t (a s)}
  have hCover : Icc (0 : Time) T ⊆ ⋃ s : Time, interior (U s) := by
    intro s _
    exact mem_iUnion.mpr ⟨s, mem_interior_iff_mem_nhds.mpr (ha s)⟩
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun s : Time => isOpen_interior (s := U s)) hCover
  obtain ⟨N, hNδ⟩ := exists_nat_gt ((T : ℝ) / δ)
  have hNreal : 0 < (N : ℝ) := (by positivity : 0 ≤ (T : ℝ) / δ).trans_lt hNδ
  have hN : 0 < N := by exact_mod_cast hNreal
  have hMesh : (T : ℝ) / (N : ℝ) < δ := by
    apply (div_lt_iff₀ hNreal).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hNδ
  have hLeft (j : Fin N) : huaPickrellZeroWindowGrid T N j.val ∈ Icc 0 T := by
    refine ⟨bot_le, ?_⟩
    exact ((monotone_huaPickrellZeroWindowGrid T N) j.isLt.le).trans_eq
      (huaPickrellZeroWindowGrid_last T hN)
  choose s hs using fun j : Fin N => hLeb _ (hLeft j)
  refine ⟨N, hN, iUnion_huaPickrellZeroWindow T hN, a ∘ s, fun j t ht => ?_⟩
  have hMem : t ∈ U (s j) := interior_subset (hs j (mem_ball.mpr
    ((dist_huaPickrellZeroWindow_le_mesh ht).trans_lt hMesh)))
  exact hMem

/-- The rational-circle version keeps the center and radius constant on
both endpoints of each compact time window. -/
theorem exists_rationalDiskWindows (P : Time → ℂ → ℝ → Prop)
    (h : ∀ s : Time, ∃ c r : ℚ, 0 < r ∧ (0 : ℂ) ∉ closedBall ((c : ℝ) : ℂ) (r : ℝ) ∧
      ∀ᶠ t in 𝓝 s, P t ((c : ℝ) : ℂ) (r : ℝ)) (T : Time) :
    ∃ N : ℕ, 0 < N ∧ (⋃ j : Fin N, huaPickrellZeroWindow T N j) = Icc 0 T ∧
      ∃ c r : Fin N → ℚ, ∀ j : Fin N,
        0 < r j ∧ (0 : ℂ) ∉ closedBall ((c j : ℝ) : ℂ) (r j : ℝ) ∧
        ∀ t ∈ huaPickrellZeroWindow T N j, P t ((c j : ℝ) : ℂ) (r j : ℝ) := by
  let Q (t : Time) (u : ℚ × ℚ) : Prop := 0 < u.2 ∧ (0 : ℂ) ∉ closedBall ((u.1 : ℝ) : ℂ) (u.2 : ℝ) ∧
    P t ((u.1 : ℝ) : ℂ) (u.2 : ℝ)
  have hQ (s : Time) : ∃ u, ∀ᶠ t in 𝓝 s, Q t u := by
    obtain ⟨c,r,hr,hOrigin,hLocal⟩ := h s
    exact ⟨(c,r), hLocal.mono fun _ ht => ⟨hr,hOrigin,ht⟩⟩
  obtain ⟨N,hN,hCover,u,hu⟩ := exists_uniformTimeWindows_of_eventually Q hQ T
  refine ⟨N,hN,hCover,(fun j => (u j).1),(fun j => (u j).2),?_⟩
  intro j
  have hLeft : huaPickrellZeroWindowGrid T N j.val ∈ huaPickrellZeroWindow T N j :=
    ⟨le_rfl, monotone_huaPickrellZeroWindowGrid T N (Nat.le_succ _)⟩
  exact ⟨(hu j _ hLeft).1, (hu j _ hLeft).2.1, fun t ht => (hu j t ht).2.2⟩

/-- Assumption 1.7 yields finitely many deterministic windows and one
fixed rational circle per window. The entire closed window, including
both times at every grid boundary, admits the same isolating circle. -/
theorem exists_huaPickrellZeroWindows {p : Path (LP (1/2))}
    {roots : Time → ZeroIndex → ℝ} (h : obeysAssumption17 p roots)
    (i : ZeroIndex) (T : Time) :
    ∃ N : ℕ, 0 < N ∧ (⋃ j : Fin N, huaPickrellZeroWindow T N j) = Icc 0 T ∧
      ∃ c r : Fin N → ℚ, ∀ j : Fin N,
        0 < r j ∧ (0 : ℂ) ∉ closedBall ((c j : ℝ) : ℂ) (r j : ℝ) ∧
        ∀ t ∈ huaPickrellZeroWindow T N j,
          huaPickrellDiskIsolatesZero p roots i t ((c j : ℝ) : ℂ) (r j : ℝ) :=
  exists_rationalDiskWindows (fun t c r => huaPickrellDiskIsolatesZero p roots i t c r)
    (eventually_huaPickrellRationalDiskIsolatesZero h.1 i) T

end GLNSpde
