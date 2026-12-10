module

public import InterlacingDiffusions.Analysis.BrownianBlockHeat
public import InterlacingDiffusions.Analysis.BrownianEqualBlockBoundary
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Global smooth time extensions of the actual Brownian block formulas for
applying global smooth Itô test-function interfaces on positive working bands.
The extensions agree literally with the actual kernels above the positive
cutoff band. They assert no modification or law identification of the kernels. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal Topology ContDiff BigOperators

namespace InterlacingDiffusions

/-- A smooth positive time floor, equal to time above the cutoff band. -/
def smoothPositiveFloor (ε t : ℝ) : ℝ :=
  ε + Real.smoothTransition ((t - ε) / ε) * (t - ε)

/-- Actual unequal block formula composed with the smooth positive time floor. -/
def brownianBlockHeatExtension {n : ℕ} (ε t : ℝ)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) : ℝ :=
  brownianBlockHeat (smoothPositiveFloor ε t) x xp y z

/-- Actual equal block formula composed with the smooth positive time floor. -/
def brownianEqualBlockHeatExtension {n : ℕ} (ε t : ℝ) (x xp y z : Fin n → ℝ) : ℝ :=
  brownianEqualBlockHeat (smoothPositiveFloor ε t) x xp y z

/-- The floor is globally smooth for every fixed real parameter. -/
theorem contDiff_smoothPositiveFloor (ε : ℝ) : ContDiff ℝ ∞ (smoothPositiveFloor ε) := by
  unfold smoothPositiveFloor
  fun_prop

/-- A positive floor parameter gives an actual positive lower bound everywhere. -/
theorem le_smoothPositiveFloor {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ε ≤ smoothPositiveFloor ε t := by
  by_cases ht : t ≤ ε
  · have harg : (t - ε) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hε.le
    simp [smoothPositiveFloor, Real.smoothTransition.zero_of_nonpos harg]
  · have hprod : 0 ≤ Real.smoothTransition ((t - ε) / ε) * (t - ε) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (le_of_not_ge ht))
    exact le_add_of_nonneg_right hprod

theorem smoothPositiveFloor_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 < smoothPositiveFloor ε t := hε.trans_le (le_smoothPositiveFloor hε t)

/-- Literal agreement of the floor with time above the transition band. -/
theorem smoothPositiveFloor_eq {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 2 * ε ≤ t) :
    smoothPositiveFloor ε t = t := by
  have harg : 1 ≤ (t - ε) / ε := (le_div_iff₀ hε).mpr (by linarith)
  rw [smoothPositiveFloor, Real.smoothTransition.one_of_one_le harg]
  ring

private theorem contDiff_comp_smoothPositiveFloor {nx ny : ℕ}
    {F : BrownianHeatParameters nx ny → ℝ}
    (hF : ContDiffOn ℝ ∞ F (positiveBrownianHeatParameters nx ny))
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun q : BrownianHeatParameters nx ny =>
      F (smoothPositiveFloor ε q.1, q.2)) := by
  have hmap : ContDiff ℝ ∞ (fun q : BrownianHeatParameters nx ny =>
      (smoothPositiveFloor ε q.1, q.2)) :=
    ((contDiff_smoothPositiveFloor ε).comp contDiff_fst).prodMk contDiff_snd
  exact contDiffOn_univ.mp (hF.comp hmap.contDiffOn
    (fun q _ => smoothPositiveFloor_pos hε q.1))

/-- Full global C∞ extension in time and every initial/terminal array. -/
theorem contDiff_brownianBlockHeatExtension (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun q : BrownianHeatParameters (n + 1) n =>
      brownianBlockHeatExtension ε q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  contDiff_comp_smoothPositiveFloor (contDiffOn_brownianBlockHeat n) hε

/-- Full global C∞ extension of the equal-level signed block formula. -/
theorem contDiff_brownianEqualBlockHeatExtension (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun q : BrownianHeatParameters n n =>
      brownianEqualBlockHeatExtension ε q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  contDiff_comp_smoothPositiveFloor (contDiffOn_brownianEqualBlockHeat n) hε

/-- The extension literally equals the actual unequal kernel on the working band. -/
theorem brownianBlockHeatExtension_eq {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 2 * ε ≤ t) (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) :
    brownianBlockHeatExtension ε t x xp y z = brownianBlockHeat t x xp y z := by
  rw [brownianBlockHeatExtension, smoothPositiveFloor_eq hε ht]

/-- The extension literally equals the actual equal kernel on the working band. -/
theorem brownianEqualBlockHeatExtension_eq {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 2 * ε ≤ t) (x xp y z : Fin n → ℝ) :
    brownianEqualBlockHeatExtension ε t x xp y z = brownianEqualBlockHeat t x xp y z := by
  rw [brownianEqualBlockHeatExtension, smoothPositiveFloor_eq hε ht]

/-- Genuine reflecting contact derivative of the global unequal extension. -/
theorem hasDerivAt_brownianBlockHeatExtension_reflecting {n : ℕ} {ε : ℝ}
    (hε : 0 < ε) (t : ℝ) (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ)
    (i : Fin (n + 1)) (j : Fin n) (hxy : x i = y j) :
    HasDerivAt (fun r => brownianBlockHeatExtension ε t (Function.update x i r) xp y z) 0 (x i) :=
  hasDerivAt_brownianBlockDensity_reflecting x xp y z
    (ne_of_gt (Real.toNNReal_pos.mpr (smoothPositiveFloor_pos hε t))) i j hxy

/-- Genuine reflecting contact derivative of the global equal extension. -/
theorem hasDerivAt_brownianEqualBlockHeatExtension_reflecting {n : ℕ} {ε : ℝ}
    (hε : 0 < ε) (t : ℝ) (x xp y z : Fin n → ℝ)
    (i j : Fin n) (hxy : x i = y j) :
    HasDerivAt (fun r => brownianEqualBlockHeatExtension ε t (Function.update x i r) xp y z) 0 (x i) :=
  hasDerivAt_brownianEqualBlockDensity_reflecting x xp y z
    (ne_of_gt (Real.toNNReal_pos.mpr (smoothPositiveFloor_pos hε t))) i j hxy

/-- A Y collision still kills the actual unequal extension at every real time. -/
theorem brownianBlockHeatExtension_y_collision {n : ℕ} (ε t : ℝ)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) (hcollision : y i = y j) :
    brownianBlockHeatExtension ε t x xp y z = 0 :=
  brownianBlockDensity_y_collision _ x xp y z i j hij hcollision

/-- A Y collision still kills the actual equal extension at every real time. -/
theorem brownianEqualBlockHeatExtension_y_collision {n : ℕ} (ε t : ℝ)
    (x xp y z : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) (hcollision : y i = y j) :
    brownianEqualBlockHeatExtension ε t x xp y z = 0 :=
  brownianEqualBlockDensity_y_collision _ x xp y z i j hij hcollision

/-- Genuine backward heat derivative of the global extension on the open
positive working band, obtained from actual local equality with the kernel. -/
theorem hasDerivAt_brownianBlockHeatExtension_heat {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 2 * ε < t) (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) :
    HasDerivAt (fun s => brownianBlockHeatExtension ε s x xp y z) ((1 / 2 : ℝ) * ((∑ i : Fin (n + 1), deriv (deriv (fun r => brownianBlockHeatExtension ε t (Function.update x i r) xp y z)) (x i)) +
         ∑ j : Fin n, deriv (deriv (fun r => brownianBlockHeatExtension ε t x xp (Function.update y j r) z)) (y j))) t := by
  have hpos : 0 < t := by linarith
  have he : (fun s => brownianBlockHeatExtension ε s x xp y z) =ᶠ[𝓝 t]
      (fun s => brownianBlockHeat s x xp y z) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact brownianBlockHeatExtension_eq hε hs.le x xp y z
  have h := (hasDerivAt_brownianBlockHeat_heat hpos x xp y z).congr_of_eventuallyEq he
  simpa only [brownianBlockHeatExtension_eq hε ht.le] using h

/-- Actual backward heat equation of the extension on its working band. -/
theorem brownianBlockHeatExtension_heat {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 2 * ε < t) (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) :
    deriv (fun s => brownianBlockHeatExtension ε s x xp y z) t = (1 / 2 : ℝ) * ((∑ i : Fin (n + 1), deriv (deriv (fun r => brownianBlockHeatExtension ε t (Function.update x i r) xp y z)) (x i)) +
         ∑ j : Fin n, deriv (deriv (fun r => brownianBlockHeatExtension ε t x xp (Function.update y j r) z)) (y j)) :=
  (hasDerivAt_brownianBlockHeatExtension_heat hε ht x xp y z).deriv

/-- The actual ambient source derivative of the extension vanishes at contact. -/
theorem deriv_brownianBlockHeatExtension_reflecting {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (t : ℝ) (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) (i : Fin (n + 1)) (j : Fin n) (hxy : x i = y j) :
    deriv (fun r => brownianBlockHeatExtension ε t (Function.update x i r) xp y z) (x i) = 0 :=
  (hasDerivAt_brownianBlockHeatExtension_reflecting hε t x xp y z i j hxy).deriv

/-- Genuine backward heat derivative of the global extension on the open
positive working band, obtained from actual local equality with the kernel. -/
theorem hasDerivAt_brownianEqualBlockHeatExtension_heat {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 2 * ε < t) (x xp : Fin n → ℝ) (y z : Fin n → ℝ) :
    HasDerivAt (fun s => brownianEqualBlockHeatExtension ε s x xp y z) ((1 / 2 : ℝ) * ((∑ i : Fin n, deriv (deriv (fun r => brownianEqualBlockHeatExtension ε t (Function.update x i r) xp y z)) (x i)) +
         ∑ j : Fin n, deriv (deriv (fun r => brownianEqualBlockHeatExtension ε t x xp (Function.update y j r) z)) (y j))) t := by
  have hpos : 0 < t := by linarith
  have he : (fun s => brownianEqualBlockHeatExtension ε s x xp y z) =ᶠ[𝓝 t]
      (fun s => brownianEqualBlockHeat s x xp y z) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact brownianEqualBlockHeatExtension_eq hε hs.le x xp y z
  have h := (hasDerivAt_brownianEqualBlockHeat_heat hpos x xp y z).congr_of_eventuallyEq he
  simpa only [brownianEqualBlockHeatExtension_eq hε ht.le] using h

/-- Actual backward heat equation of the extension on its working band. -/
theorem brownianEqualBlockHeatExtension_heat {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 2 * ε < t) (x xp : Fin n → ℝ) (y z : Fin n → ℝ) :
    deriv (fun s => brownianEqualBlockHeatExtension ε s x xp y z) t = (1 / 2 : ℝ) * ((∑ i : Fin n, deriv (deriv (fun r => brownianEqualBlockHeatExtension ε t (Function.update x i r) xp y z)) (x i)) +
         ∑ j : Fin n, deriv (deriv (fun r => brownianEqualBlockHeatExtension ε t x xp (Function.update y j r) z)) (y j)) :=
  (hasDerivAt_brownianEqualBlockHeatExtension_heat hε ht x xp y z).deriv

/-- The actual ambient source derivative of the extension vanishes at contact. -/
theorem deriv_brownianEqualBlockHeatExtension_reflecting {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (t : ℝ) (x xp : Fin n → ℝ) (y z : Fin n → ℝ) (i : Fin n) (j : Fin n) (hxy : x i = y j) :
    deriv (fun r => brownianEqualBlockHeatExtension ε t (Function.update x i r) xp y z) (x i) = 0 :=
  (hasDerivAt_brownianEqualBlockHeatExtension_reflecting hε t x xp y z i j hxy).deriv

end InterlacingDiffusions
