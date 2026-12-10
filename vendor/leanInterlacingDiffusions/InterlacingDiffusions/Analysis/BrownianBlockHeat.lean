module

public import InterlacingDiffusions.Analysis.GaussianHeat
public import InterlacingDiffusions.Analysis.BrownianBlockBoundary
public import InterlacingDiffusions.Analysis.BrownianEqualBlockProjection
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.Instances.Matrix

/-! Positive-time backward heat equations for the actual signed Brownian block
formulas. The assertions are analytic identities of the determinants and do not
identify them as transition laws or establish their initial limit. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal Topology ContDiff BigOperators

namespace InterlacingDiffusions

/-- Actual unequal-level signed block formula with real elapsed time. -/
def brownianBlockHeat {n : ℕ} (t : ℝ)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) : ℝ :=
  brownianBlockDensity t.toNNReal x xp y z

/-- Actual equal-level signed block formula with real elapsed time. -/
def brownianEqualBlockHeat {n : ℕ} (t : ℝ) (x xp y z : Fin n → ℝ) : ℝ :=
  brownianEqualBlockDensity t.toNNReal x xp y z

/-- A determinant whose row `i` depends only on source coordinate `w i`. -/
def rowKernelDet {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → ℝ → ℝ → I → ℝ) (t : ℝ) (w : I → ℝ) : ℝ :=
  Matrix.det (fun i j => K i t (w i) j)

/-- Genuine time differentiation of a determinant as the sum of its
single-row derivative replacements. Empty row types are included. -/
theorem hasDerivAt_det_rows {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℝ) (A' : Matrix I I ℝ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) :
    HasDerivAt (fun s => (A s).det) (∑ i, ((A t).updateRow i (A' i)).det) t := by
  let F : ContinuousMultilinearMap ℝ (fun _ : I => I → ℝ) ℝ :=
    { toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
      cont := continuous_id.matrix_det }
  have hi (i : I) : HasDerivAt (fun s => A s i) (A' i) t := hasDerivAt_pi.mpr (hA i)
  have h := (HasFDerivAt.multilinear_comp F (fun i => (hi i).hasFDerivAt)).hasDerivAt
  convert h using 1
  · rfl
  · simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.toContinuousLinearMap_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [F, Matrix.det, Matrix.updateRow]
    rfl

/-- Genuine second source-coordinate derivative for a row-dependent determinant. -/
theorem deriv_deriv_rowKernelDet_update {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → ℝ → ℝ → I → ℝ) (t : ℝ) (w : I → ℝ) (i : I)
    (hfirst : ∀ r j, DifferentiableAt ℝ (fun a => K i t a j) r)
    (hsecond : ∀ r j, DifferentiableAt ℝ (deriv (fun a => K i t a j)) r) :
    deriv (deriv (fun r => rowKernelDet K t (Function.update w i r))) (w i) =
      (Matrix.updateRow (fun a b => K a t (w a) b) i
        (fun j => deriv (deriv (fun a => K i t a j)) (w i))).det := by
  let M : Matrix I I ℝ := fun a b => K a t (w a) b
  let R : ℝ → I → ℝ := fun r j => K i t r j
  let R1 : ℝ → I → ℝ := fun r j => deriv (fun a => K i t a j) r
  let R2 : I → ℝ := fun j => deriv (deriv (fun a => K i t a j)) (w i)
  have hmatrix (r : ℝ) : (fun a b => K a t ((Function.update w i r) a) b : Matrix I I ℝ) =
      M.updateRow i (R r) := by
    ext a b
    by_cases ha : a = i
    · subst a; simp [M, R, Matrix.updateRow]
    · simp [M, R, Matrix.updateRow, ha]
  have hfirstdet (r : ℝ) :
      HasDerivAt (fun u => rowKernelDet K t (Function.update w i u))
        (M.updateRow i (R1 r)).det r := by
    have h := hasDerivAt_det_updateRow M i R (R1 r) r (fun j => (hfirst r j).hasDerivAt)
    convert h using 1
    funext u
    exact congrArg Matrix.det (hmatrix u)
  have hsecondDet := hasDerivAt_det_updateRow M i R1 R2 (w i)
    (fun j => (hsecond (w i) j).hasDerivAt)
  have he : deriv (fun u => rowKernelDet K t (Function.update w i u)) =
      (fun r => (M.updateRow i (R1 r)).det) := funext (fun r => (hfirstdet r).deriv)
  rw [he]
  exact hsecondDet.deriv

/-- Rowwise genuine heat derivatives assemble into the genuine determinant
backward heat derivative. All hypotheses concern the individual actual entries. -/
theorem hasDerivAt_rowKernelDet_heat {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → ℝ → ℝ → I → ℝ) (t : ℝ) (w : I → ℝ)
    (hfirst : ∀ i r j, DifferentiableAt ℝ (fun a => K i t a j) r)
    (hsecond : ∀ i r j, DifferentiableAt ℝ (deriv (fun a => K i t a j)) r)
    (htime : ∀ i j, HasDerivAt (fun s => K i s (w i) j)
      ((1 / 2 : ℝ) * deriv (deriv (fun a => K i t a j)) (w i)) t) :
    HasDerivAt (fun s => rowKernelDet K s w)
      ((1 / 2 : ℝ) * ∑ i, deriv (deriv (fun r => rowKernelDet K t (Function.update w i r))) (w i)) t := by
  have h := hasDerivAt_det_rows (fun s i j => K i s (w i) j)
    (fun i j => (1 / 2 : ℝ) * deriv (deriv (fun a => K i t a j)) (w i)) t htime
  convert h using 1
  · rfl
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [deriv_deriv_rowKernelDet_update K t w i (hfirst i) (hsecond i)]
    exact (Matrix.det_updateRow_smul (fun a b => K a t (w a) b) i (1 / 2 : ℝ)
      (fun j => deriv (deriv (fun a => K i t a j)) (w i))).symm

/-- Actual Brownian entry rows, with fixed terminal data and fixed cumulative
indicator constants. Each source coordinate enters exactly its own row. -/
def brownianHeatRows {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ)
    (xp : Fin nx → ℝ) (z : Fin ny → ℝ) :
    (Fin nx ⊕ Fin ny) → ℝ → ℝ → (Fin nx ⊕ Fin ny) → ℝ
  | Sum.inl _, t, a, Sum.inl j => gaussianHeatPDF t a (xp j)
  | Sum.inl i, t, a, Sum.inr j => gaussianHeatCDF t a (z j) - b i j
  | Sum.inr _, t, a, Sum.inl j => gaussianHeatC t a (xp j)
  | Sum.inr _, t, a, Sum.inr j => gaussianHeatPDF t a (z j)

/-- The actual Brownian row determinant with arbitrary fixed indicator constants. -/
def brownianHeatDet {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ)
    (t : ℝ) (x xp : Fin nx → ℝ) (y z : Fin ny → ℝ) : ℝ :=
  rowKernelDet (brownianHeatRows b xp z) t (Sum.elim x y)

private theorem brownianHeatRows_differentiable {nx ny : ℕ}
    (b : Matrix (Fin nx) (Fin ny) ℝ) (xp : Fin nx → ℝ) (z : Fin ny → ℝ)
    {t : ℝ} (ht : 0 < t) (i : Fin nx ⊕ Fin ny) (a : ℝ) (j : Fin nx ⊕ Fin ny) :
    DifferentiableAt ℝ (fun r => brownianHeatRows b xp z i t r j) a := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (hasDerivAt_gaussianHeatPDF_mean ht a (xp j)).differentiableAt
    | inr j => exact ((hasDerivAt_gaussianHeatCDF_mean ht a (z j)).sub_const (b i j)).differentiableAt
  | inr i =>
    cases j with
    | inl j => exact (hasDerivAt_gaussianHeatC_mean ht a (xp j)).differentiableAt
    | inr j => exact (hasDerivAt_gaussianHeatPDF_mean ht a (z j)).differentiableAt

private theorem brownianHeatRows_deriv_differentiable {nx ny : ℕ}
    (b : Matrix (Fin nx) (Fin ny) ℝ) (xp : Fin nx → ℝ) (z : Fin ny → ℝ)
    {t : ℝ} (ht : 0 < t) (i : Fin nx ⊕ Fin ny) (a : ℝ) (j : Fin nx ⊕ Fin ny) :
    DifferentiableAt ℝ (deriv (fun r => brownianHeatRows b xp z i t r j)) a := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (hasDerivAt_gaussianHeatPDF_mean_deriv ht a (xp j)).differentiableAt
    | inr j =>
      change DifferentiableAt ℝ (deriv (fun r => gaussianHeatCDF t r (z j) - b i j)) a
      have he : deriv (fun r => gaussianHeatCDF t r (z j) - b i j) =
          deriv (fun r => gaussianHeatCDF t r (z j)) := funext (fun _ => deriv_sub_const (b i j))
      rw [he]
      exact (hasDerivAt_gaussianHeatCDF_mean_deriv ht a (z j)).differentiableAt
  | inr i =>
    cases j with
    | inl j => exact (hasDerivAt_gaussianHeatC_mean_deriv ht a (xp j)).differentiableAt
    | inr j => exact (hasDerivAt_gaussianHeatPDF_mean_deriv ht a (z j)).differentiableAt

private theorem hasDerivAt_brownianHeatRows_time {nx ny : ℕ}
    (b : Matrix (Fin nx) (Fin ny) ℝ) (xp : Fin nx → ℝ) (z : Fin ny → ℝ)
    {t : ℝ} (ht : 0 < t) (i : Fin nx ⊕ Fin ny) (a : ℝ) (j : Fin nx ⊕ Fin ny) :
    HasDerivAt (fun s => brownianHeatRows b xp z i s a j)
      ((1 / 2 : ℝ) * deriv (deriv (fun r => brownianHeatRows b xp z i t r j)) a) t := by
  have hp (a c : ℝ) : HasDerivAt (fun s => gaussianHeatPDF s a c)
      ((1 / 2 : ℝ) * deriv (deriv (fun r => gaussianHeatPDF t r c)) a) t :=
    (hasDerivAt_gaussianHeatPDF_time ht a c).congr_deriv (by
      rw [← (hasDerivAt_gaussianHeatPDF_time ht a c).deriv]
      exact gaussianHeatPDF_heat ht a c)
  have hF (a c : ℝ) : HasDerivAt (fun s => gaussianHeatCDF s a c)
      ((1 / 2 : ℝ) * deriv (deriv (fun r => gaussianHeatCDF t r c)) a) t :=
    (hasDerivAt_gaussianHeatCDF_time ht a c).congr_deriv (by
      rw [← (hasDerivAt_gaussianHeatCDF_time ht a c).deriv]
      exact gaussianHeatCDF_heat ht a c)
  have hC (a c : ℝ) : HasDerivAt (fun s => gaussianHeatC s a c)
      ((1 / 2 : ℝ) * deriv (deriv (fun r => gaussianHeatC t r c)) a) t :=
    (hasDerivAt_gaussianHeatC_time ht a c).congr_deriv (by
      rw [← (hasDerivAt_gaussianHeatC_time ht a c).deriv]
      exact gaussianHeatC_heat ht a c)
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hp a (xp j)
    | inr j =>
      change HasDerivAt (fun s => gaussianHeatCDF s a (z j) - b i j)
        ((1 / 2 : ℝ) * deriv (deriv (fun r => gaussianHeatCDF t r (z j) - b i j)) a) t
      have he : deriv (fun r => gaussianHeatCDF t r (z j) - b i j) =
          deriv (fun r => gaussianHeatCDF t r (z j)) := funext (fun _ => deriv_sub_const (b i j))
      rw [he]
      exact (hF a (z j)).sub_const (b i j)
  | inr i =>
    cases j with
    | inl j => exact hC a (xp j)
    | inr j => exact hp a (z j)

private theorem sum_elim_update_left {nx ny : ℕ}
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) (i : Fin nx) (r : ℝ) :
    Sum.elim (Function.update x i r) y = Function.update (Sum.elim x y) (Sum.inl i) r := by
  ext a
  cases a with
  | inl a => by_cases ha : a = i <;> simp [ha]
  | inr a => simp

private theorem sum_elim_update_right {nx ny : ℕ}
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) (i : Fin ny) (r : ℝ) :
    Sum.elim x (Function.update y i r) = Function.update (Sum.elim x y) (Sum.inr i) r := by
  ext a
  cases a with
  | inl a => simp
  | inr a => by_cases ha : a = i <;> simp [ha]

/-- The actual Brownian row determinant satisfies the full backward heat
identity for arbitrary fixed cumulative indicator constants and terminal data. -/
theorem hasDerivAt_brownianHeatDet_heat {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ)
    {t : ℝ} (ht : 0 < t) (x xp : Fin nx → ℝ) (y z : Fin ny → ℝ) :
    HasDerivAt (fun s => brownianHeatDet b s x xp y z)
      ((1 / 2 : ℝ) *
        ((∑ i : Fin nx, deriv (deriv (fun r => brownianHeatDet b t (Function.update x i r) xp y z)) (x i)) +
         ∑ j : Fin ny, deriv (deriv (fun r => brownianHeatDet b t x xp (Function.update y j r) z)) (y j))) t := by
  have h := hasDerivAt_rowKernelDet_heat (brownianHeatRows b xp z) t (Sum.elim x y)
    (brownianHeatRows_differentiable b xp z ht)
    (brownianHeatRows_deriv_differentiable b xp z ht)
    (fun i j => hasDerivAt_brownianHeatRows_time b xp z ht i (Sum.elim x y i) j)
  convert h using 1
  · rfl
  · rw [Fintype.sum_sum_type]
    congr 1
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have he : (fun r => brownianHeatDet b t (Function.update x i r) xp y z) =
          (fun r => rowKernelDet (brownianHeatRows b xp z) t
            (Function.update (Sum.elim x y) (Sum.inl i) r)) := by
        ext r
        simp only [brownianHeatDet, sum_elim_update_left]
      rw [he]
      rfl
    · apply Finset.sum_congr rfl
      intro j _
      have he : (fun r => brownianHeatDet b t x xp (Function.update y j r) z) =
          (fun r => rowKernelDet (brownianHeatRows b xp z) t
            (Function.update (Sum.elim x y) (Sum.inr j) r)) := by
        ext r
        simp only [brownianHeatDet, sum_elim_update_right]
      rw [he]
      rfl

/-- Literal representation of the unequal block formula by its actual rows.
The source indicator is precisely `j ≥ i`. This equality includes time zero. -/
theorem brownianBlockHeat_eq_heatDet {n : ℕ} (t : ℝ)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) :
    brownianBlockHeat t x xp y z =
      brownianHeatDet (fun i j => if i.val ≤ j.val then 1 else 0) t x xp y z := by
  unfold brownianBlockHeat brownianBlockDensity BlockFormula.unequalDensity brownianHeatDet rowKernelDet
  apply congrArg Matrix.det
  ext i j
  cases i <;> cases j <;>
    simp [BlockFormula.A, BlockFormula.BUnequal, BlockFormula.C, BlockFormula.D,
      brownianHeatRows, gaussianHeatPDF, gaussianHeatCDF, gaussianHeatC, gaussianC]

/-- Literal representation of the equal block formula by its actual rows.
The source indicator is precisely `j > i`. This equality includes time zero. -/
theorem brownianEqualBlockHeat_eq_heatDet {n : ℕ} (t : ℝ)
    (x xp y z : Fin n → ℝ) :
    brownianEqualBlockHeat t x xp y z =
      brownianHeatDet (fun i j => if i.val < j.val then 1 else 0) t x xp y z := by
  unfold brownianEqualBlockHeat brownianEqualBlockDensity BlockFormula.equalDensity brownianHeatDet rowKernelDet
  apply congrArg Matrix.det
  ext i j
  cases i <;> cases j <;>
    simp [BlockFormula.A, BlockFormula.BEqual, BlockFormula.C, BlockFormula.D,
      brownianHeatRows, gaussianHeatPDF, gaussianHeatCDF, gaussianHeatC, gaussianC]

/-- Genuine positive-time derivative of the actual unequal-level Brownian
block formula, equal to half its full starting-coordinate Laplacian. -/
theorem hasDerivAt_brownianBlockHeat_heat {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) :
    HasDerivAt (fun s => brownianBlockHeat s x xp y z)
      ((1 / 2 : ℝ) *
        ((∑ i : Fin (n + 1), deriv (deriv (fun r => brownianBlockHeat t (Function.update x i r) xp y z)) (x i)) +
         ∑ j : Fin n, deriv (deriv (fun r => brownianBlockHeat t x xp (Function.update y j r) z)) (y j))) t := by
  simpa only [brownianBlockHeat_eq_heatDet] using
    hasDerivAt_brownianHeatDet_heat (fun i j => if i.val ≤ j.val then 1 else 0) ht x xp y z

/-- Backward heat equation for the actual signed unequal-level determinant.
No transition-law or initial-limit assertion is part of this analytic identity. -/
theorem brownianBlockHeat_heat {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x xp : Fin (n + 1) → ℝ) (y z : Fin n → ℝ) :
    deriv (fun s => brownianBlockHeat s x xp y z) t = (1 / 2 : ℝ) *
      ((∑ i : Fin (n + 1), deriv (fun r => deriv
        (fun u => brownianBlockHeat t (Function.update x i u) xp y z) r) (x i)) +
       ∑ j : Fin n, deriv (fun r => deriv
        (fun u => brownianBlockHeat t x xp (Function.update y j u) z) r) (y j)) :=
  (hasDerivAt_brownianBlockHeat_heat ht x xp y z).deriv

/-- Genuine positive-time derivative of the actual equal-level Brownian
block formula, equal to half its full starting-coordinate Laplacian. -/
theorem hasDerivAt_brownianEqualBlockHeat_heat {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x xp y z : Fin n → ℝ) :
    HasDerivAt (fun s => brownianEqualBlockHeat s x xp y z)
      ((1 / 2 : ℝ) *
        ((∑ i : Fin n, deriv (deriv (fun r => brownianEqualBlockHeat t (Function.update x i r) xp y z)) (x i)) +
         ∑ j : Fin n, deriv (deriv (fun r => brownianEqualBlockHeat t x xp (Function.update y j r) z)) (y j))) t := by
  simpa only [brownianEqualBlockHeat_eq_heatDet] using
    hasDerivAt_brownianHeatDet_heat (fun i j => if i.val < j.val then 1 else 0) ht x xp y z

/-- Backward heat equation for the actual signed equal-level determinant. -/
theorem brownianEqualBlockHeat_heat {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x xp y z : Fin n → ℝ) :
    deriv (fun s => brownianEqualBlockHeat s x xp y z) t = (1 / 2 : ℝ) *
      ((∑ i : Fin n, deriv (fun r => deriv
        (fun u => brownianEqualBlockHeat t (Function.update x i u) xp y z) r) (x i)) +
       ∑ j : Fin n, deriv (fun r => deriv
        (fun u => brownianEqualBlockHeat t x xp (Function.update y j u) z) r) (y j)) :=
  (hasDerivAt_brownianEqualBlockHeat_heat ht x xp y z).deriv

/-- Joint scalar parameters, in the order elapsed time, initial X, terminal X,
initial Y, terminal Y. -/
abbrev BrownianHeatParameters (nx ny : ℕ) :=
  ℝ × (Fin nx → ℝ) × (Fin nx → ℝ) × (Fin ny → ℝ) × (Fin ny → ℝ)

/-- The actual positive-time parameter domain for the Brownian block formulas. -/
def positiveBrownianHeatParameters (nx ny : ℕ) : Set (BrownianHeatParameters nx ny) :=
  {q | 0 < q.1}

theorem isOpen_positiveBrownianHeatParameters (nx ny : ℕ) :
    IsOpen (positiveBrownianHeatParameters nx ny) := isOpen_lt continuous_const continuous_fst

private theorem contDiff_det_functions {I : Type*} [Fintype I] [DecidableEq I] :
    ContDiff ℝ ∞ (fun M : I → I → ℝ => Matrix.det M) := by
  have he : (fun M : I → I → ℝ => Matrix.det M) =
      (fun M => ∑ σ : Equiv.Perm I, Equiv.Perm.sign σ • ∏ i, M (σ i) i) := by
    ext M
    exact Matrix.det_apply M
  rw [he]
  fun_prop

/-- Full joint C∞ regularity in positive time and all initial/terminal arrays,
proved from the actual scalar Gaussian entries. -/
theorem contDiffOn_brownianHeatDet {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ) :
    ContDiffOn ℝ ∞ (fun q : BrownianHeatParameters nx ny =>
      brownianHeatDet b q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (positiveBrownianHeatParameters nx ny) := by
  have hrows : ContDiffOn ℝ ∞ (fun q : BrownianHeatParameters nx ny =>
      fun i j => brownianHeatRows b q.2.2.1 q.2.2.2.2 i q.1
        (Sum.elim q.2.1 q.2.2.2.1 i) j) (positiveBrownianHeatParameters nx ny) := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact contDiffOn_gaussianHeatPDF.comp
          (f := fun q : BrownianHeatParameters nx ny => (q.1, q.2.1 i, q.2.2.1 j))
          (by fun_prop) (fun q hq => hq)
      | inr j =>
        exact (contDiffOn_gaussianHeatCDF.comp
          (f := fun q : BrownianHeatParameters nx ny => (q.1, q.2.1 i, q.2.2.2.2 j))
          (by fun_prop) (fun q hq => hq)).sub contDiffOn_const
    | inr i =>
      cases j with
      | inl j =>
        exact contDiffOn_gaussianHeatC.comp
          (f := fun q : BrownianHeatParameters nx ny => (q.1, q.2.2.2.1 i, q.2.2.1 j))
          (by fun_prop) (fun q hq => hq)
      | inr j =>
        exact contDiffOn_gaussianHeatPDF.comp
          (f := fun q : BrownianHeatParameters nx ny => (q.1, q.2.2.2.1 i, q.2.2.2.2 j))
          (by fun_prop) (fun q hq => hq)
  exact contDiff_det_functions.comp_contDiffOn hrows

/-- Full joint C∞ regularity of the actual unequal-level Brownian determinant
on the strictly positive-time parameter domain. -/
theorem contDiffOn_brownianBlockHeat (n : ℕ) :
    ContDiffOn ℝ ∞ (fun q : BrownianHeatParameters (n + 1) n =>
      brownianBlockHeat q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (positiveBrownianHeatParameters (n + 1) n) := by
  simpa only [brownianBlockHeat_eq_heatDet] using
    contDiffOn_brownianHeatDet (fun i j => if i.val ≤ j.val then 1 else 0)

/-- Full joint C∞ regularity of the actual equal-level Brownian determinant
on the strictly positive-time parameter domain. -/
theorem contDiffOn_brownianEqualBlockHeat (n : ℕ) :
    ContDiffOn ℝ ∞ (fun q : BrownianHeatParameters n n =>
      brownianEqualBlockHeat q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (positiveBrownianHeatParameters n n) := by
  simpa only [brownianEqualBlockHeat_eq_heatDet] using
    contDiffOn_brownianHeatDet (fun i j => if i.val < j.val then 1 else 0)

end InterlacingDiffusions
