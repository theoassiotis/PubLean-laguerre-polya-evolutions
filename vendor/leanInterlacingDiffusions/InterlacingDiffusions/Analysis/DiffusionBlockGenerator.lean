module

public import InterlacingDiffusions.Analysis.DiffusionBlockBoundary
public import InterlacingDiffusions.Analysis.RowDiffusionGenerator

/-! General scalar block entries and their determinant generator adapter.
All entry regularity and scalar PDEs are named hypotheses. These conditional
analytic identities do not establish (R), initial limits, endpoint behavior,
positivity, or a transition law. Source: arXiv:1607.07182v3 §5.2 pp53–54. -/

@[expose] public section
noncomputable section
open Matrix Filter
open scoped Topology BigOperators
namespace InterlacingDiffusions

/-- The four actual entry rows, with real time and fixed terminal coordinates.
Each source coordinate affects precisely its own row. -/
def diffusionBlockRows {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ) :
    (Fin nx ⊕ Fin ny) → ℝ → ℝ → (Fin nx ⊕ Fin ny) → ℝ
  | Sum.inl _, t, a, Sum.inl j => p t a (xp j)
  | Sum.inl i, t, a, Sum.inr j => mhat (yp j) * (F t a (yp j) - b i j)
  | Sum.inr _, t, a, Sum.inl j => -(mhat a)⁻¹ * deriv (fun u => p t u (xp j)) a
  | Sum.inr _, t, a, Sum.inr j => phat t a (yp j)

/-- Actual four-block determinant, with real time as a free scalar argument. -/
def diffusionBlockHeatDet {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ) (t : ℝ)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ) : ℝ :=
  diffusionBlockDensity b (p t) (F t) (phat t) mhat x xp y yp

/-- Assign independent scalar coefficients to the two row levels. No primal/
dual relation is assumed by this elementary coefficient assignment. -/
def diffusionBlockRowCoefficient {nx ny : ℕ} (a ahat : ℝ → ℝ) :
    (Fin nx ⊕ Fin ny) → ℝ → ℝ :=
  Sum.elim (fun _ => a) (fun _ => ahat)

/-- Entrywise equality with the row determinant used by the general generator
lemma. It preserves both the speed factors and the fixed indicator constants. -/
theorem diffusionBlockHeatDet_eq_rowKernelDet {nx ny : ℕ}
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ → ℝ)
    (mhat : ℝ → ℝ) (t : ℝ) (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ) :
    diffusionBlockHeatDet b p F phat mhat t x xp y yp =
      rowKernelDet (diffusionBlockRows b p F phat mhat xp yp) t (Sum.elim x y) := by
  unfold diffusionBlockHeatDet diffusionBlockDensity rowKernelDet
  apply congrArg Matrix.det
  ext i j
  cases i <;> cases j <;> rfl

private theorem diffusion_sum_elim_update_left {nx ny : ℕ}
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) (i : Fin nx) (r : ℝ) :
    Sum.elim (Function.update x i r) y = Function.update (Sum.elim x y) (Sum.inl i) r := by
  ext a
  cases a with
  | inl a => by_cases ha : a = i <;> simp [ha]
  | inr a => simp

private theorem diffusion_sum_elim_update_right {nx ny : ℕ}
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) (i : Fin ny) (r : ℝ) :
    Sum.elim x (Function.update y i r) = Function.update (Sum.elim x y) (Sum.inr i) r := by
  ext a
  cases a with
  | inl a => simp
  | inr a => by_cases ha : a = i <;> simp [ha]

/-- Local scalar entry diffusion equations assemble into the genuine time
derivative of the actual block determinant. The independent coefficients only
represent a source diffusion and its dual when that identification is supplied
separately. Scalar equations and regularity remain explicit premises. -/
theorem hasDerivAt_diffusionBlockHeatDet_diffusion {nx ny : ℕ}
    (b : Matrix (Fin nx) (Fin ny) ℝ) (p F phat : ℝ → ℝ → ℝ → ℝ)
    (mhat a drift ahat drifthat : ℝ → ℝ) (t : ℝ)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hfirst : ∀ i, ∀ᶠ r in 𝓝 (Sum.elim x y i), ∀ k,
      DifferentiableAt ℝ (fun u => diffusionBlockRows b p F phat mhat xp yp i t u k) r)
    (hsecond : ∀ i k, DifferentiableAt ℝ
      (deriv (fun u => diffusionBlockRows b p F phat mhat xp yp i t u k))
      (Sum.elim x y i))
    (htime : ∀ i k, HasDerivAt
      (fun s => diffusionBlockRows b p F phat mhat xp yp i s (Sum.elim x y i) k)
      (diffusionBlockRowCoefficient a ahat i (Sum.elim x y i) *
        deriv (deriv (fun u => diffusionBlockRows b p F phat mhat xp yp i t u k)) (Sum.elim x y i) +
       diffusionBlockRowCoefficient drift drifthat i (Sum.elim x y i) *
        deriv (fun u => diffusionBlockRows b p F phat mhat xp yp i t u k) (Sum.elim x y i)) t) :
    HasDerivAt (fun s => diffusionBlockHeatDet b p F phat mhat s x xp y yp)
      ((∑ i : Fin nx,
        (a (x i) * deriv (deriv (fun r => diffusionBlockHeatDet b p F phat mhat t
          (Function.update x i r) xp y yp)) (x i) +
         drift (x i) * deriv (fun r => diffusionBlockHeatDet b p F phat mhat t
          (Function.update x i r) xp y yp) (x i))) +
       ∑ j : Fin ny,
        (ahat (y j) * deriv (deriv (fun r => diffusionBlockHeatDet b p F phat mhat t
          x xp (Function.update y j r) yp)) (y j) +
         drifthat (y j) * deriv (fun r => diffusionBlockHeatDet b p F phat mhat t
          x xp (Function.update y j r) yp) (y j))) t := by
  have h := hasDerivAt_rowKernelDet_diffusion_local
    (diffusionBlockRows b p F phat mhat xp yp)
    (diffusionBlockRowCoefficient a ahat) (diffusionBlockRowCoefficient drift drifthat)
    t (Sum.elim x y) hfirst hsecond htime
  convert h using 1
  · exact funext (fun _ => diffusionBlockHeatDet_eq_rowKernelDet b p F phat mhat _ x xp y yp)
  · rw [Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [diffusionBlockHeatDet_eq_rowKernelDet, diffusion_sum_elim_update_left,
        diffusionBlockRowCoefficient, Sum.elim_inl]
    · apply Finset.sum_congr rfl
      intro j _
      simp only [diffusionBlockHeatDet_eq_rowKernelDet, diffusion_sum_elim_update_right,
        diffusionBlockRowCoefficient, Sum.elim_inr]

/-- Conditional backward diffusion identity for the literal unequal-level
block formula, with its source indicator `≤` retained exactly. -/
theorem BlockFormula.hasDerivAt_unequalDensity_diffusion {n : ℕ}
    (p F phat : ℝ → ℝ → ℝ → ℝ)
    (mhat a drift ahat drifthat : ℝ → ℝ) (t : ℝ)
    (x xp : Fin (n + 1) → ℝ) (y yp : Fin n → ℝ)
    (hfirst : ∀ i, ∀ᶠ r in 𝓝 (Sum.elim x y i), ∀ k,
      DifferentiableAt ℝ (fun u => diffusionBlockRows (fun i j => if i.val ≤ j.val then 1 else 0) p F phat mhat xp yp i t u k) r)
    (hsecond : ∀ i k, DifferentiableAt ℝ
      (deriv (fun u => diffusionBlockRows (fun i j => if i.val ≤ j.val then 1 else 0) p F phat mhat xp yp i t u k))
      (Sum.elim x y i))
    (htime : ∀ i k, HasDerivAt
      (fun s => diffusionBlockRows (fun i j => if i.val ≤ j.val then 1 else 0) p F phat mhat xp yp i s (Sum.elim x y i) k)
      (diffusionBlockRowCoefficient a ahat i (Sum.elim x y i) *
        deriv (deriv (fun u => diffusionBlockRows (fun i j => if i.val ≤ j.val then 1 else 0) p F phat mhat xp yp i t u k)) (Sum.elim x y i) +
       diffusionBlockRowCoefficient drift drifthat i (Sum.elim x y i) *
        deriv (fun u => diffusionBlockRows (fun i j => if i.val ≤ j.val then 1 else 0) p F phat mhat xp yp i t u k) (Sum.elim x y i)) t) :
    HasDerivAt (fun s => BlockFormula.unequalDensity (p s) (F s) (phat s) mhat x xp y yp)
      ((∑ i : Fin (n + 1),
        (a (x i) * deriv (deriv (fun r => BlockFormula.unequalDensity (p t) (F t) (phat t) mhat
          (Function.update x i r) xp y yp)) (x i) +
         drift (x i) * deriv (fun r => BlockFormula.unequalDensity (p t) (F t) (phat t) mhat
          (Function.update x i r) xp y yp) (x i))) +
       ∑ j : Fin n,
        (ahat (y j) * deriv (deriv (fun r => BlockFormula.unequalDensity (p t) (F t) (phat t) mhat
          x xp (Function.update y j r) yp)) (y j) +
         drifthat (y j) * deriv (fun r => BlockFormula.unequalDensity (p t) (F t) (phat t) mhat
          x xp (Function.update y j r) yp) (y j))) t := by
  simpa only [BlockFormula.unequalDensity_eq_diffusionBlockDensity,
    diffusionBlockHeatDet] using
    hasDerivAt_diffusionBlockHeatDet_diffusion (fun i j => if i.val ≤ j.val then 1 else 0)
      p F phat mhat a drift ahat drifthat t x xp y yp hfirst hsecond htime

/-- Conditional backward diffusion identity for the literal equal-level
block formula, with its source indicator `<` retained exactly. -/
theorem BlockFormula.hasDerivAt_equalDensity_diffusion {n : ℕ}
    (p F phat : ℝ → ℝ → ℝ → ℝ)
    (mhat a drift ahat drifthat : ℝ → ℝ) (t : ℝ)
    (x xp : Fin n → ℝ) (y yp : Fin n → ℝ)
    (hfirst : ∀ i, ∀ᶠ r in 𝓝 (Sum.elim x y i), ∀ k,
      DifferentiableAt ℝ (fun u => diffusionBlockRows (fun i j => if i.val < j.val then 1 else 0) p F phat mhat xp yp i t u k) r)
    (hsecond : ∀ i k, DifferentiableAt ℝ
      (deriv (fun u => diffusionBlockRows (fun i j => if i.val < j.val then 1 else 0) p F phat mhat xp yp i t u k))
      (Sum.elim x y i))
    (htime : ∀ i k, HasDerivAt
      (fun s => diffusionBlockRows (fun i j => if i.val < j.val then 1 else 0) p F phat mhat xp yp i s (Sum.elim x y i) k)
      (diffusionBlockRowCoefficient a ahat i (Sum.elim x y i) *
        deriv (deriv (fun u => diffusionBlockRows (fun i j => if i.val < j.val then 1 else 0) p F phat mhat xp yp i t u k)) (Sum.elim x y i) +
       diffusionBlockRowCoefficient drift drifthat i (Sum.elim x y i) *
        deriv (fun u => diffusionBlockRows (fun i j => if i.val < j.val then 1 else 0) p F phat mhat xp yp i t u k) (Sum.elim x y i)) t) :
    HasDerivAt (fun s => BlockFormula.equalDensity (p s) (F s) (phat s) mhat x xp y yp)
      ((∑ i : Fin n,
        (a (x i) * deriv (deriv (fun r => BlockFormula.equalDensity (p t) (F t) (phat t) mhat
          (Function.update x i r) xp y yp)) (x i) +
         drift (x i) * deriv (fun r => BlockFormula.equalDensity (p t) (F t) (phat t) mhat
          (Function.update x i r) xp y yp) (x i))) +
       ∑ j : Fin n,
        (ahat (y j) * deriv (deriv (fun r => BlockFormula.equalDensity (p t) (F t) (phat t) mhat
          x xp (Function.update y j r) yp)) (y j) +
         drifthat (y j) * deriv (fun r => BlockFormula.equalDensity (p t) (F t) (phat t) mhat
          x xp (Function.update y j r) yp) (y j))) t := by
  simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity,
    diffusionBlockHeatDet] using
    hasDerivAt_diffusionBlockHeatDet_diffusion (fun i j => if i.val < j.val then 1 else 0)
      p F phat mhat a drift ahat drifthat t x xp y yp hfirst hsecond htime

end InterlacingDiffusions
