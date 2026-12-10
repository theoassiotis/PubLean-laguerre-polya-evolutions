import GLNSpde.Entire.HuaPickrellMovingContourClocksLocal
import GLNSpde.Entire.HuaPickrellMovingContourClocksMargins
import GLNSpde.Entire.HuaPickrellMarkedWeakTests
import GLNSpde.Entire.HuaPickrellContourStopping

/-! Rational isolating contours for one marked reciprocal zero or two
simultaneously marked zeros in §3.3 of arXiv:2605.06429v1. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal Topology

namespace GLNSpde
open Draft

def huaPickrellContourEnumeration (A : Type) [Countable A] [Nonempty A] : ℕ → A :=
  (exists_surjective_nat A).choose

theorem surjective_huaPickrellContourEnumeration (A : Type) [Countable A] [Nonempty A] :
    Function.Surjective (huaPickrellContourEnumeration A) :=
  (exists_surjective_nat A).choose_spec

private def huaPickrellContourFloorObservable (i : ZeroIndex) (C : HuaPickrellRationalContour) :
    C(LP (1 / 2), ℝ) :=
  ⟨fun f => huaPickrellContourFloor (huaPickrellContourCenter i C) (huaPickrellContourRadius C) f.1,
    (continuous_huaPickrellContourFloor _ _).comp continuous_subtype_val⟩

private theorem huaPickrellContourFloorObservable_pos_of_isolates
    {p : Path (LP (1 / 2))} {roots : Time → ZeroIndex → ℝ} {i : ZeroIndex}
    {t : Time} {C : HuaPickrellRationalContour}
    (h : huaPickrellDiskIsolatesZero p roots i t (huaPickrellContourCenter i C)
      (huaPickrellContourRadius C)) : 0 < huaPickrellContourFloorObservable i C (p t) := by
  apply (huaPickrellContourFloor_pos_iff (f := (p t).1)).mpr
  intro z hz
  rw [abs_of_pos (huaPickrellContourRadius_pos C)] at hz
  exact h.2.2.2 z (mem_closedBall.mpr (mem_sphere.mp hz).le) (fun he =>
    (mem_sphere.mp hz).not_lt (he ▸ mem_ball.mp h.1))

/-- A single catalogue chart keeps both geometric clearance and a
quantitative nonzero denominator on the complete contour. -/
def huaPickrellSingleContourCatalogue (i : ZeroIndex) (n : ℕ) : C(LP (1 / 2), ℝ) :=
  let C := huaPickrellContourEnumeration HuaPickrellRationalContour n
  ⟨fun f => min (huaPickrellDiskClearance i C f) (huaPickrellContourFloorObservable i C f),
    (huaPickrellDiskClearance i C).continuous.min (huaPickrellContourFloorObservable i C).continuous⟩

def huaPickrellPairContourCatalogue (i j : ZeroIndex) (n : ℕ) : C(LP (1 / 2), ℝ) :=
  let CD := huaPickrellContourEnumeration (HuaPickrellRationalContour × HuaPickrellRationalContour) n
  ⟨fun f => min (huaPickrellContourPairMargin i j CD f)
      (min (huaPickrellContourFloorObservable i CD.1 f) (huaPickrellContourFloorObservable j CD.2 f)),
    (huaPickrellContourPairMargin i j CD).continuous.min
      ((huaPickrellContourFloorObservable i CD.1).continuous.min
        (huaPickrellContourFloorObservable j CD.2).continuous)⟩

/-- The catalogue for a single label eventually covers each compact
horizon on every path satisfying Assumption 1.7. -/
theorem exists_huaPickrellSingleContourCatalogue_good {p : Path (LP (1 / 2))}
    {roots : Time → ZeroIndex → ℝ} (h : obeysAssumption17 p roots) (i : ZeroIndex) (T : Time) :
    ∃ N, p ∈ huaPickrellGoodMarginCatalogue (huaPickrellSingleContourCatalogue i)
      (2 * huaPickrellContourTolerance N) N T := by
  apply exists_huaPickrellGoodMarginCatalogue
  intro t _
  obtain ⟨C, hC, _⟩ := exists_huaPickrellContourMargin_pos_close (h.1 t) i
    (η := 1) (by norm_num)
  obtain ⟨n, rfl⟩ := surjective_huaPickrellContourEnumeration _ C
  exact ⟨n, lt_min hC (huaPickrellContourFloorObservable_pos_of_isolates
    (huaPickrellDiskIsolatesZero_of_contourMargin (h.1 t) i _ hC))⟩

/-- A common increasing catalogue covers both labelled contours while
keeping the two closed disks disjoint. -/
theorem exists_huaPickrellPairContourCatalogue_good {p : Path (LP (1 / 2))}
    {roots : Time → ZeroIndex → ℝ} (h : obeysAssumption17 p roots)
    {i j : ZeroIndex} (hij : i ≠ j) (T : Time) :
    ∃ N, p ∈ huaPickrellGoodMarginCatalogue (huaPickrellPairContourCatalogue i j)
      (2 * huaPickrellContourTolerance N) N T := by
  apply exists_huaPickrellGoodMarginCatalogue
  intro t _
  obtain ⟨CD, hCD⟩ := exists_huaPickrellContourPairMargin_pos (h.1 t) hij
  obtain ⟨n, rfl⟩ := surjective_huaPickrellContourEnumeration _ CD
  obtain ⟨hi, hj, _⟩ := (huaPickrellContourPairMargin_pos_iff i j _ (p t)).mp hCD
  exact ⟨n, lt_min hCD (lt_min (huaPickrellContourFloorObservable_pos_of_isolates
    (huaPickrellDiskIsolatesZero_of_contourMargin (h.1 t) i _ hi))
    (huaPickrellContourFloorObservable_pos_of_isolates
      (huaPickrellDiskIsolatesZero_of_contourMargin (h.1 t) j _ hj)))⟩

/-- Every active single contour keeps its labelled simple zero on the
entire closed localized interval, including both adjacent switch times. -/
theorem huaPickrellSingleLocalContourSwitch_isolates
    {p : Path (LP (1 / 2))} {roots : Time → ZeroIndex → ℝ}
    {i : ZeroIndex} {T : Time} {N n : ℕ} {u : Time}
    (h : labelsSignedZeros (p u).1 (roots u)) :
    let m := huaPickrellSingleContourCatalogue i
    let ε := huaPickrellContourTolerance N
    let τ (n : ℕ) := huaPickrellLocalContourSwitchTimes m N ε T n p
    let C := huaPickrellContourEnumeration HuaPickrellRationalContour
      (huaPickrellContourSwitchIndex m N ε T n p)
    τ n < τ (n+1) → u ∈ Icc (τ n) (τ (n+1)) →
      huaPickrellDiskIsolatesZero p roots i u (huaPickrellContourCenter i C) (huaPickrellContourRadius C) := by
  dsimp only
  intro hActive hu
  apply huaPickrellDiskIsolatesZero_of_contourMargin h
  have hh := huaPickrellLocalContourSwitches_margin_through (huaPickrellSingleContourCatalogue i)
    N (huaPickrellContourTolerance_pos N) T p n hActive hu
  exact (huaPickrellContourTolerance_pos N).trans_le (hh.trans (min_le_left _ _))

/-- Both active contours continue to isolate their marked simple zeros
on the full closed localized interval. Their closed disks are disjoint. -/
theorem huaPickrellPairLocalContourSwitch_isolates
    {p : Path (LP (1 / 2))} {roots : Time → ZeroIndex → ℝ}
    {i j : ZeroIndex} {T : Time} {N n : ℕ} {u : Time}
    (h : labelsSignedZeros (p u).1 (roots u)) :
    let m := huaPickrellPairContourCatalogue i j
    let ε := huaPickrellContourTolerance N
    let τ (n : ℕ) := huaPickrellLocalContourSwitchTimes m N ε T n p
    let CD := huaPickrellContourEnumeration (HuaPickrellRationalContour × HuaPickrellRationalContour)
      (huaPickrellContourSwitchIndex m N ε T n p)
    τ n < τ (n+1) → u ∈ Icc (τ n) (τ (n+1)) →
      huaPickrellDiskIsolatesZero p roots i u (huaPickrellContourCenter i CD.1) (huaPickrellContourRadius CD.1) ∧
      huaPickrellDiskIsolatesZero p roots j u (huaPickrellContourCenter j CD.2) (huaPickrellContourRadius CD.2) ∧
      Disjoint (closedBall (huaPickrellContourCenter i CD.1) (huaPickrellContourRadius CD.1))
        (closedBall (huaPickrellContourCenter j CD.2) (huaPickrellContourRadius CD.2)) := by
  dsimp only
  intro hActive hu
  let m := huaPickrellPairContourCatalogue i j
  let CD := huaPickrellContourEnumeration (HuaPickrellRationalContour × HuaPickrellRationalContour)
    (huaPickrellContourSwitchIndex m N (huaPickrellContourTolerance N) T n p)
  have hh := huaPickrellLocalContourSwitches_margin_through m N
    (huaPickrellContourTolerance_pos N) T p n hActive hu
  have hm : 0 < huaPickrellContourPairMargin i j CD (p u) :=
    (huaPickrellContourTolerance_pos N).trans_le (hh.trans (min_le_left _ _))
  obtain ⟨hi, hj, _⟩ := (huaPickrellContourPairMargin_pos_iff i j CD (p u)).mp hm
  exact ⟨huaPickrellDiskIsolatesZero_of_contourMargin h i CD.1 hi,
    huaPickrellDiskIsolatesZero_of_contourMargin h j CD.2 hj,
    huaPickrellDisjointClosedBalls_of_contourPairMargin i j CD (p u) hm⟩

/-- Every active single contour has the deterministic modulus bound
through the right endpoint, uniformly over its spectral parameter. -/
theorem huaPickrellSingleLocalContourSwitch_floor
    {p : Path (LP (1 / 2))} {i : ZeroIndex} {T : Time} {N n : ℕ} {u : Time} :
    let m := huaPickrellSingleContourCatalogue i
    let ε := huaPickrellContourTolerance N
    let τ (n : ℕ) := huaPickrellLocalContourSwitchTimes m N ε T n p
    let C := huaPickrellContourEnumeration HuaPickrellRationalContour
      (huaPickrellContourSwitchIndex m N ε T n p)
    τ n < τ (n+1) → u ∈ Icc (τ n) (τ (n+1)) →
      ∀ z ∈ sphere (huaPickrellContourCenter i C) (huaPickrellContourRadius C), ε ≤ ‖(p u).1.1 z‖ := by
  dsimp only
  intro hActive hu z hz
  have hh := huaPickrellLocalContourSwitches_margin_through (huaPickrellSingleContourCatalogue i)
    N (huaPickrellContourTolerance_pos N) T p n hActive hu
  rw [← abs_of_pos (huaPickrellContourRadius_pos _)] at hz
  exact hh.trans ((min_le_right _ _).trans (huaPickrellContourFloor_le (p u).1 hz))

theorem huaPickrellPairLocalContourSwitch_floor
    {p : Path (LP (1 / 2))} {i j : ZeroIndex} {T : Time} {N n : ℕ} {u : Time} :
    let m := huaPickrellPairContourCatalogue i j
    let ε := huaPickrellContourTolerance N
    let τ (n : ℕ) := huaPickrellLocalContourSwitchTimes m N ε T n p
    let CD := huaPickrellContourEnumeration (HuaPickrellRationalContour × HuaPickrellRationalContour)
      (huaPickrellContourSwitchIndex m N ε T n p)
    τ n < τ (n+1) → u ∈ Icc (τ n) (τ (n+1)) →
      (∀ z ∈ sphere (huaPickrellContourCenter i CD.1) (huaPickrellContourRadius CD.1), ε ≤ ‖(p u).1.1 z‖) ∧
      (∀ w ∈ sphere (huaPickrellContourCenter j CD.2) (huaPickrellContourRadius CD.2), ε ≤ ‖(p u).1.1 w‖) := by
  dsimp only
  intro hActive hu
  have hh := huaPickrellLocalContourSwitches_margin_through (huaPickrellPairContourCatalogue i j)
    N (huaPickrellContourTolerance_pos N) T p n hActive hu
  constructor
  · intro z hz
    rw [← abs_of_pos (huaPickrellContourRadius_pos _)] at hz
    exact hh.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (huaPickrellContourFloor_le (p u).1 hz)))
  · intro w hw
    rw [← abs_of_pos (huaPickrellContourRadius_pos _)] at hw
    exact hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (huaPickrellContourFloor_le (p u).1 hw)))

private theorem eventually_huaPickrellCatalogueExit_eq_of_exists_good
    (m : ℕ → C(LP (1 / 2), ℝ)) (T : Time) (p : Path (LP (1 / 2)))
    (h : ∃ N, p ∈ huaPickrellGoodMarginCatalogue m (2 * huaPickrellContourTolerance N) N T) :
    ∀ᶠ N in atTop, huaPickrellCatalogueExit m N (huaPickrellContourTolerance N) T p = T := by
  obtain ⟨N, hN⟩ := h
  filter_upwards [eventually_ge_atTop N] with n hn
  exact huaPickrellCatalogueExit_eq_of_good m n (huaPickrellContourTolerance n) T p
    ((monotone_huaPickrellGoodMarginCatalogue m T hn) hN)

/-- Under Assumption 1.7 the localized clocks reach the deterministic
horizon eventually in the increasing single and paired catalogues. -/
theorem ae_huaPickrellCatalogueExit_eventually_eq_horizon
    (μ : PathLaw (LP (1 / 2))) (hμ : assumption17 μ) :
    ∀ᵐ p ∂μ.toMeasure, ∀ T : Time,
      (∀ i, ∀ᶠ N in atTop, huaPickrellCatalogueExit (huaPickrellSingleContourCatalogue i) N
        (huaPickrellContourTolerance N) T p = T) ∧
      (∀ i j, i ≠ j → ∀ᶠ N in atTop, huaPickrellCatalogueExit (huaPickrellPairContourCatalogue i j) N
        (huaPickrellContourTolerance N) T p = T) := by
  obtain ⟨roots, h⟩ := hμ
  filter_upwards [h] with p hp
  intro T
  exact ⟨fun i => eventually_huaPickrellCatalogueExit_eq_of_exists_good _ T p
      (exists_huaPickrellSingleContourCatalogue_good hp i T),
    fun i j hij => eventually_huaPickrellCatalogueExit_eq_of_exists_good _ T p
      (exists_huaPickrellPairContourCatalogue_good hp hij T)⟩

/-- Increase the candidate count and time horizon while decreasing the
positive clearance threshold. -/
def huaPickrellGrowingCatalogueClocks (m : ℕ → C(LP (1 / 2), ℝ))
    (N : ℕ) (p : Path (LP (1 / 2))) : Time :=
  huaPickrellCatalogueExit m N (huaPickrellContourTolerance N) (N : Time) p

theorem isStoppingTime_huaPickrellGrowingCatalogueClocks (m : ℕ → C(LP (1 / 2), ℝ)) (N : ℕ) :
    IsStoppingTime pathFiltration (fun p => (huaPickrellGrowingCatalogueClocks m N p : WithTop Time)) :=
  isStoppingTime_huaPickrellCatalogueExit m N (huaPickrellContourTolerance N) (N : Time)

theorem monotone_huaPickrellGrowingCatalogueClocks (m : ℕ → C(LP (1 / 2), ℝ))
    (p : Path (LP (1 / 2))) : Monotone (fun N => huaPickrellGrowingCatalogueClocks m N p) := by
  intro N N' hN
  exact huaPickrellCatalogueExit_mono m hN (antitone_huaPickrellContourTolerance hN)
    (by exact_mod_cast hN) p

private theorem tendsto_huaPickrellGrowingCatalogueClocks_of_compact_good
    (m : ℕ → C(LP (1 / 2), ℝ)) (p : Path (LP (1 / 2)))
    (h : ∀ T, ∃ N, p ∈ huaPickrellGoodMarginCatalogue m (2 * huaPickrellContourTolerance N) N T) :
    Tendsto (fun N => huaPickrellGrowingCatalogueClocks m N p) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro t
  obtain ⟨K, hK⟩ := exists_nat_ge t
  filter_upwards [eventually_huaPickrellCatalogueExit_eq_of_exists_good m t p (h t),
    eventually_ge_atTop K] with N hN hKN
  have htN : t ≤ (N : Time) := hK.trans (by exact_mod_cast hKN)
  calc
    t = huaPickrellCatalogueExit m N (huaPickrellContourTolerance N) t p := hN.symm
    _ ≤ huaPickrellGrowingCatalogueClocks m N p :=
      huaPickrellCatalogueExit_mono m le_rfl le_rfl htN p

/-- The single and paired moving-contour clocks exhaust all finite
times almost surely under Assumption 1.7. Monotonicity and stopping
time measurability hold on the ambient canonical path space. -/
theorem ae_tendsto_huaPickrellGrowingCatalogueClocks
    (μ : PathLaw (LP (1 / 2))) (hμ : assumption17 μ) :
    ∀ᵐ p ∂μ.toMeasure,
      (∀ i, Tendsto (fun N => huaPickrellGrowingCatalogueClocks (huaPickrellSingleContourCatalogue i) N p)
        atTop atTop) ∧
      (∀ i j, i ≠ j → Tendsto (fun N => huaPickrellGrowingCatalogueClocks
        (huaPickrellPairContourCatalogue i j) N p) atTop atTop) := by
  obtain ⟨roots, h⟩ := hμ
  filter_upwards [h] with p hp
  exact ⟨fun i => tendsto_huaPickrellGrowingCatalogueClocks_of_compact_good _ p
      (exists_huaPickrellSingleContourCatalogue_good hp i),
    fun i j hij => tendsto_huaPickrellGrowingCatalogueClocks_of_compact_good _ p
      (exists_huaPickrellPairContourCatalogue_good hp hij)⟩

end GLNSpde
