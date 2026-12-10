module
public import LaguerreEvolution.Internal.VectorItoDerivatives
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic

/-! Actual finite-dimensional C² cutoffs with bounded coordinate derivatives.
Reuse provenance: Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679,
BumpFunction.FiniteDimension (actual finite-dimensional smooth bump),
FDeriv.Const (actual derivative support), and compact-support norm bounds.
Coordinate derivatives use bundled LaguerreEvolution.Internal.VectorItoDerivatives. 
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped NNReal Topology BigOperators
namespace InterlacingDiffusions.Analysis

/-- An actual smooth finite-dimensional bump with a positive margin around
its prescribed closed norm ball. No nonempty coordinate assumption is needed. -/
def vectorC2Bump {ι : Type*} [Fintype ι] (R : ℝ≥0) :
    ContDiffBump (0 : ι → ℝ) :=
  ⟨(R : ℝ) + 1, (R : ℝ) + 2, by positivity, by linarith⟩

/-- The actual cutoff, formed from the finite-dimensional smooth bump. -/
def vectorC2Cutoff {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ)
    (R : ℝ≥0) : (ι → ℝ) → ℝ :=
  fun x => vectorC2Bump (ι := ι) R x * f x

open LaguerreGeneral.Internal

/-- Compact support and C² regularity give actual uniform coordinate first
and second derivative bounds, also when the coordinate type is empty. -/
theorem vector_C2_compactSupport_derivative_bounds {ι : Type*}
    [Fintype ι] [DecidableEq ι] (g : (ι → ℝ) → ℝ)
    (hgc : ContDiff ℝ 2 g) (hgs : HasCompactSupport g) :
    ∃ C₁ C₂ : ℝ≥0,
      (∀ x i, ‖vectorPartial g i x‖ ≤ (C₁ : ℝ)) ∧
        ∀ x i j, ‖vectorSecondPartial g i j x‖ ≤ (C₂ : ℝ) := by
  classical
  have hds : HasCompactSupport (fderiv ℝ g) := HasCompactSupport.fderiv ℝ hgs
  have hdds : HasCompactSupport (fderiv ℝ (fderiv ℝ g)) := HasCompactSupport.fderiv ℝ hds
  have h₁s (i : ι) : HasCompactSupport (vectorPartial g i) :=
    HasCompactSupport.fderiv_apply ℝ hgs (Pi.single i 1)
  have h₂s (i j : ι) : HasCompactSupport (vectorSecondPartial g i j) := by
    unfold vectorSecondPartial
    exact hdds.comp_left (g := fun A : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ =>
        A (Pi.single i 1) (Pi.single j 1)) (by simp)
  have hc₁ (i : ι) := (vectorPartial_continuous g hgc i).bounded_above_of_compact_support (h₁s i)
  have hc₂ (p : ι × ι) := (vectorSecondPartial_continuous g hgc p.1 p.2).bounded_above_of_compact_support (h₂s p.1 p.2)
  choose C₁ hC₁ using hc₁
  choose C₂ hC₂ using hc₂
  let D₁ : ι → ℝ≥0 := fun i => ⟨max (C₁ i) 0, le_max_right _ _⟩
  let D₂ : (ι × ι) → ℝ≥0 := fun p => ⟨max (C₂ p) 0, le_max_right _ _⟩
  refine ⟨∑ i, D₁ i, ∑ p, D₂ p, ?_, ?_⟩
  · intro x i
    have hi : D₁ i ≤ ∑ j, D₁ j :=
      Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ i)
    exact (hC₁ i x).trans ((le_max_left _ _).trans (by exact_mod_cast hi))
  · intro x i j
    have hij : D₂ (i, j) ≤ ∑ p, D₂ p :=
      Finset.single_le_sum (fun p _ => by positivity) (Finset.mem_univ (i, j))
    exact (hC₂ (i, j) x).trans ((le_max_left _ _).trans (by exact_mod_cast hij))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem vectorC2Cutoff_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (R : ℝ≥0) :
    ContDiff ℝ 2 (vectorC2Cutoff f R) ∧ HasCompactSupport (vectorC2Cutoff f R) ∧
      (∃ C₁ C₂ : ℝ≥0,
        (∀ x i, ‖vectorPartial (vectorC2Cutoff f R) i x‖ ≤ (C₁ : ℝ)) ∧
          ∀ x i j, ‖vectorSecondPartial (vectorC2Cutoff f R) i j x‖ ≤ (C₂ : ℝ)) ∧
      ∀ x, ‖x‖ ≤ (R : ℝ) →
        vectorC2Cutoff f R x = f x ∧
          (∀ i, vectorPartial (vectorC2Cutoff f R) i x = vectorPartial f i x) ∧
            ∀ i j, vectorSecondPartial (vectorC2Cutoff f R) i j x = vectorSecondPartial f i j x
 := by
  let g := vectorC2Cutoff f R
  have hgc : ContDiff ℝ 2 g := (vectorC2Bump (ι := ι) R).contDiff.mul hf
  have hgs : HasCompactSupport g := (vectorC2Bump (ι := ι) R).hasCompactSupport.mul_right
  refine ⟨hgc, hgs, vector_C2_compactSupport_derivative_bounds g hgc hgs, ?_⟩
  intro x hx
  have hxb : x ∈ Metric.ball (0 : ι → ℝ) (vectorC2Bump (ι := ι) R).rIn := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖x‖ < (R : ℝ) + 1
    linarith only [hx]
  have heq : g =ᶠ[𝓝 x] f := by
    filter_upwards [(vectorC2Bump (ι := ι) R).eventuallyEq_one_of_mem_ball hxb] with y hy
    change vectorC2Bump (ι := ι) R y * f y = f y
    change vectorC2Bump (ι := ι) R y = (1 : ℝ) at hy
    rw [hy, one_mul]
  have hdeq : fderiv ℝ g =ᶠ[𝓝 x] fderiv ℝ f := heq.fderiv
  have hd : fderiv ℝ g x = fderiv ℝ f x := heq.fderiv_eq
  have hdd : fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ f) x := hdeq.fderiv_eq
  refine ⟨heq.self_of_nhds, ?_, ?_⟩
  · intro i
    change fderiv ℝ g x (Pi.single i 1) = fderiv ℝ f x (Pi.single i 1)
    rw [hd]
  · intro i j
    change fderiv ℝ (fderiv ℝ g) x (Pi.single i 1) (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)
    rw [hdd]


/-- The explicit cutoff construction supplies bounded coordinate first/second
jets and exact agreement on any prescribed closed norm ball. -/
theorem exists_vector_C2_bounded_cutoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (R : ℝ≥0) :
    ∃ g : (ι → ℝ) → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      (∃ C₁ C₂ : ℝ≥0,
        (∀ x i, ‖vectorPartial g i x‖ ≤ (C₁ : ℝ)) ∧
          ∀ x i j, ‖vectorSecondPartial g i j x‖ ≤ (C₂ : ℝ)) ∧
      ∀ x, ‖x‖ ≤ (R : ℝ) → g x = f x ∧
        (∀ i, vectorPartial g i x = vectorPartial f i x) ∧
          ∀ i j, vectorSecondPartial g i j x = vectorSecondPartial f i j x :=
  ⟨vectorC2Cutoff f R, vectorC2Cutoff_spec f hf R⟩

end InterlacingDiffusions.Analysis
