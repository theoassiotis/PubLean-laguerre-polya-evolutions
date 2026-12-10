module

public import InterlacingDiffusions.Analysis.C12RowDeterminant
public import InterlacingDiffusions.Analysis.DiffusionBlockGenerator
public import InterlacingDiffusions.Analysis.DiffusionNoise
import Mathlib.Tactic

/-! Genuine affine backwards-time tests from separate C¹,² jets. Scalar
analytic and boundary inputs remain explicit. -/

set_option maxSynthPendingDepth 4
@[expose] public section
noncomputable section
open Set Filter Matrix
open scoped Topology BigOperators
namespace InterlacingDiffusions.Analysis
namespace C12JetsOn
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Affine time changes preserve precisely the separate C¹,² regularity. -/
def comp_time_affine {D : Set (ℝ × E)} {F : ℝ → E → ℝ}
    (J : C12JetsOn D F) (α β : ℝ) :
    C12JetsOn ((fun p : ℝ × E => (α * p.1 + β, p.2)) ⁻¹' D)
      (fun t x => F (α * t + β) x) where
  time t x := α * J.time (α * t + β) x
  space t x := J.space (α * t + β) x
  hessian t x := J.hessian (α * t + β) x
  continuous_value := J.continuous_value.comp
    ((continuous_const.mul continuous_fst).add continuous_const |>.prodMk continuous_snd).continuousOn
    (fun _ hx => hx)
  continuous_time := continuousOn_const.mul (J.continuous_time.comp
    ((continuous_const.mul continuous_fst).add continuous_const |>.prodMk continuous_snd).continuousOn
    (fun _ hx => hx))
  continuous_space := J.continuous_space.comp
    ((continuous_const.mul continuous_fst).add continuous_const |>.prodMk continuous_snd).continuousOn
    (fun _ hx => hx)
  continuous_hessian := J.continuous_hessian.comp
    ((continuous_const.mul continuous_fst).add continuous_const |>.prodMk continuous_snd).continuousOn
    (fun _ hx => hx)
  hasDerivAt_time t x hx := by
    have hh := (J.hasDerivAt_time (α*t+β) x hx).comp t
      (((hasDerivAt_id t).const_mul α).add_const β)
    simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using hh
  hasFDerivAt_space t x hx := J.hasFDerivAt_space (α*t+β) x hx
  hasFDerivAt_hessian t x hx := J.hasFDerivAt_hessian (α*t+β) x hx

omit [NormedSpace ℝ E] in
lemma isOpen_comp_time_affine_domain {D : Set (ℝ × E)} (hD : IsOpen D) (α β : ℝ) :
    IsOpen ((fun p : ℝ × E => (α * p.1 + β, p.2)) ⁻¹' D) :=
  hD.preimage (((continuous_const.mul continuous_fst).add continuous_const).prodMk continuous_snd)

/-- Backwards time with the literal θ−t convention and exact minus sign. -/
def timeReverse {D : Set (ℝ × E)} {F : ℝ → E → ℝ}
    (J : C12JetsOn D F) (θ : ℝ) :
    C12JetsOn ((fun p : ℝ × E => (θ - p.1, p.2)) ⁻¹' D) (fun t x => F (θ-t) x) where
  time t x := -J.time (θ-t) x
  space t x := J.space (θ-t) x
  hessian t x := J.hessian (θ-t) x
  continuous_value := J.continuous_value.comp
    ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn (fun _ hx => hx)
  continuous_time := (J.continuous_time.comp
    ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn (fun _ hx => hx)).neg
  continuous_space := J.continuous_space.comp
    ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn (fun _ hx => hx)
  continuous_hessian := J.continuous_hessian.comp
    ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn (fun _ hx => hx)
  hasDerivAt_time t x hx := by
    simpa only [Function.comp_def, mul_neg_one, neg_mul, mul_one] using
      (J.hasDerivAt_time (θ-t) x hx).comp t ((hasDerivAt_id t).const_sub θ)
  hasFDerivAt_space t x hx := J.hasFDerivAt_space (θ-t) x hx
  hasFDerivAt_hessian t x hx := J.hasFDerivAt_hessian (θ-t) x hx

omit [NormedSpace ℝ E] in
lemma isOpen_timeReverse_domain {D : Set (ℝ × E)} (hD : IsOpen D) (θ : ℝ) :
    IsOpen ((fun p : ℝ × E => (θ-p.1,p.2)) ⁻¹' D) :=
  hD.preimage ((continuous_const.sub continuous_fst).prodMk continuous_snd)

end C12JetsOn
namespace C12RowDeterminant
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- The actual backwards-time determinant test, on its actual preimage domain. -/
def backwardJets (K : I → ℝ → ℝ → I → ℝ) (D : I → Set (ℝ × ℝ))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => K i t r j)) (H : ℝ) :
    C12JetsOn ((fun p : ℝ × (I → ℝ) => (-1 * p.1 + H, p.2)) ⁻¹' domain D)
      (fun t x => rowKernelDet K (-1 * t + H) x) :=
  (jets K D J).comp_time_affine (-1) H

/-- Backwards time reverses the actual row PDE and cancels the generator. -/
lemma backward_generator_zero (K : I → ℝ → ℝ → I → ℝ) (D : I → Set (ℝ × ℝ))
    (hD : ∀ i, IsOpen (D i)) (J : ∀ i j, C12JetsOn (D i) (fun t r => K i t r j))
    (a b : I → ℝ → ℝ)
    (hPDE : ∀ i j t r, (t,r) ∈ D i →
      (J i j).time t r = a i r * (J i j).hessian t r 1 1 + b i r * (J i j).space t r 1)
    (H t : ℝ) (w : I → ℝ) (hw : (-1*t+H,w) ∈ domain D) :
    (backwardJets K D J H).time t w + ∑ i,
      (a i (w i) * (backwardJets K D J H).hessian t w (Pi.single i 1) (Pi.single i 1) +
        b i (w i) * (backwardJets K D J H).space t w (Pi.single i 1)) = 0 := by
  change -1 * (jets K D J).time (-1*t+H) w + _ = 0
  rw [backward_generator K D hD J a b hPDE (-1*t+H) w hw]
  change -1 * (∑ i, (a i (w i) * (jets K D J).hessian (-1*t+H) w (Pi.single i 1) (Pi.single i 1) +
    b i (w i) * (jets K D J).space (-1*t+H) w (Pi.single i 1))) +
    (∑ i, (a i (w i) * (jets K D J).hessian (-1*t+H) w (Pi.single i 1) (Pi.single i 1) +
    b i (w i) * (jets K D J).space (-1*t+H) w (Pi.single i 1))) = 0
  ring

end C12RowDeterminant
namespace C12Block

/-- The actual block density as a test of its single combined source vector. -/
def test {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ) (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) : ℝ :=
  diffusionBlockHeatDet b p F phat mhat t (fun i => w (Sum.inl i)) xp (fun j => w (Sum.inr j)) yp

lemma test_eq_rowKernelDet {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ) :
    test b p F phat mhat xp yp = rowKernelDet (diffusionBlockRows b p F phat mhat xp yp) := by
  funext t w
  rw [test, diffusionBlockHeatDet_eq_rowKernelDet]
  congr 1
  ext i
  cases i <;> rfl

/-- Actual block jets assembled from the actual four entry functions. -/
def jets {nx ny : ℕ} (b : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows b p F phat mhat xp yp i t r j)) :
    C12JetsOn (C12RowDeterminant.domain D) (test b p F phat mhat xp yp) :=
  (C12RowDeterminant.jets (diffusionBlockRows b p F phat mhat xp yp) D J).congr
    (C12RowDeterminant.isOpen_domain D hD)
    (fun _ _ => congrFun (congrFun (test_eq_rowKernelDet b p F phat mhat xp yp).symm _) _)

/-- Formula (12), with its literal non-strict indicator, as genuine local jets. -/
def unequalJets {n : ℕ} (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin (n+1) → ℝ) (yp : Fin n → ℝ)
    (D : (Fin (n+1) ⊕ Fin n) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows
      (fun a b => if a.val ≤ b.val then 1 else 0) p F phat mhat xp yp i t r j)) :
    C12JetsOn (C12RowDeterminant.domain D)
      (fun t w => BlockFormula.unequalDensity (p t) (F t) (phat t) mhat
        (fun i => w (Sum.inl i)) xp (fun j => w (Sum.inr j)) yp) :=
  jets (fun a b => if a.val ≤ b.val then 1 else 0) p F phat mhat xp yp D hD J

/-- Formula (18), with its literal strict indicator, as genuine local jets. -/
def equalJets {n : ℕ} (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp yp : Fin n → ℝ)
    (D : (Fin n ⊕ Fin n) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows
      (fun a b => if a.val < b.val then 1 else 0) p F phat mhat xp yp i t r j)) :
    C12JetsOn (C12RowDeterminant.domain D)
      (fun t w => BlockFormula.equalDensity (p t) (F t) (phat t) mhat
        (fun i => w (Sum.inl i)) xp (fun j => w (Sum.inr j)) yp) :=
  jets (fun a b => if a.val < b.val then 1 else 0) p F phat mhat xp yp D hD J

/-- Actual block jets obey the generator supplied by the scalar row equations. -/
lemma generator {nx ny : ℕ} (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows B p F phat mhat xp yp i t r j))
    (a drift ahat drifthat : ℝ → ℝ)
    (hPDE : ∀ i j t r, (t,r) ∈ D i →
      (J i j).time t r = diffusionBlockRowCoefficient a ahat i r * (J i j).hessian t r 1 1 +
        diffusionBlockRowCoefficient drift drifthat i r * (J i j).space t r 1)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : (t,w) ∈ C12RowDeterminant.domain D) :
    (jets B p F phat mhat xp yp D hD J).time t w = ∑ i,
      (diffusionBlockRowCoefficient a ahat i (w i) *
        (jets B p F phat mhat xp yp D hD J).hessian t w (Pi.single i 1) (Pi.single i 1) +
       diffusionBlockRowCoefficient drift drifthat i (w i) *
        (jets B p F phat mhat xp yp D hD J).space t w (Pi.single i 1)) :=
  C12RowDeterminant.backward_generator _ D hD J
    (diffusionBlockRowCoefficient a ahat) (diffusionBlockRowCoefficient drift drifthat) hPDE t w hw

/-- Backward actual block test on the literal backwards-time domain. -/
def backwardJets {nx ny : ℕ} (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows B p F phat mhat xp yp i t r j))
    (θ : ℝ) : C12JetsOn
      ((fun q : ℝ × ((Fin nx ⊕ Fin ny) → ℝ) => (θ-q.1,q.2)) ⁻¹' C12RowDeterminant.domain D)
      (fun t w => test B p F phat mhat xp yp (θ-t) w) :=
  (jets B p F phat mhat xp yp D hD J).timeReverse θ

lemma backward_generator_zero {nx ny : ℕ} (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows B p F phat mhat xp yp i t r j))
    (a drift ahat drifthat : ℝ → ℝ)
    (hPDE : ∀ i j t r, (t,r) ∈ D i →
      (J i j).time t r = diffusionBlockRowCoefficient a ahat i r * (J i j).hessian t r 1 1 +
        diffusionBlockRowCoefficient drift drifthat i r * (J i j).space t r 1)
    (θ t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : (θ-t,w) ∈ C12RowDeterminant.domain D) :
    (backwardJets B p F phat mhat xp yp D hD J θ).time t w + ∑ i,
      (diffusionBlockRowCoefficient a ahat i (w i) *
        (backwardJets B p F phat mhat xp yp D hD J θ).hessian t w (Pi.single i 1) (Pi.single i 1) +
       diffusionBlockRowCoefficient drift drifthat i (w i) *
        (backwardJets B p F phat mhat xp yp D hD J θ).space t w (Pi.single i 1)) = 0 := by
  change -(jets B p F phat mhat xp yp D hD J).time (θ-t) w + _ = 0
  rw [generator B p F phat mhat xp yp D hD J a drift ahat drifthat hPDE (θ-t) w hw]
  change -_ + (∑ i, (diffusionBlockRowCoefficient a ahat i (w i) *
        (jets B p F phat mhat xp yp D hD J).hessian (θ-t) w (Pi.single i 1) (Pi.single i 1) +
       diffusionBlockRowCoefficient drift drifthat i (w i) *
        (jets B p F phat mhat xp yp D hD J).space (θ-t) w (Pi.single i 1))) = 0
  exact neg_add_cancel _

/-- The actual SDER normalization: one half of sqrt(2a) squared is a. -/
lemma half_sqrt_two_sq (a : ℝ) (ha : 0 ≤ a) : (1 / 2 : ℝ) * (Real.sqrt (2*a)) ^ 2 = a := by
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Backward Itô-generator cancellation with the source noise sqrt(2a),
including the exact one-half quadratic coefficient. -/
lemma backward_sqrtNoise_generator_zero {nx ny : ℕ} (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin nx → ℝ) (yp : Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows B p F phat mhat xp yp i t r j))
    (a drift ahat drifthat : ℝ → ℝ)
    (hPDE : ∀ i j t r, (t,r) ∈ D i →
      (J i j).time t r = diffusionBlockRowCoefficient a ahat i r * (J i j).hessian t r 1 1 +
        diffusionBlockRowCoefficient drift drifthat i r * (J i j).space t r 1)
    (θ t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : (θ-t,w) ∈ C12RowDeterminant.domain D)
    (ha : ∀ i, 0 ≤ diffusionBlockRowCoefficient a ahat i (w i)) :
    (backwardJets B p F phat mhat xp yp D hD J θ).time t w + ∑ i,
      ((1 / 2 : ℝ) * (Real.sqrt (2 * diffusionBlockRowCoefficient a ahat i (w i))) ^ 2 *
        (backwardJets B p F phat mhat xp yp D hD J θ).hessian t w (Pi.single i 1) (Pi.single i 1) +
       diffusionBlockRowCoefficient drift drifthat i (w i) *
        (backwardJets B p F phat mhat xp yp D hD J θ).space t w (Pi.single i 1)) = 0 := by
  simp only [half_sqrt_two_sq _ (ha _)]
  exact backward_generator_zero B p F phat mhat xp yp D hD J a drift ahat drifthat hPDE θ t w hw

/-- Literal unequal-level backwards test with the source indicator preserved. -/
def unequalBackwardJets {n : ℕ} (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin (n+1) → ℝ) (yp : Fin (n) → ℝ)
    (D : (Fin (n+1) ⊕ Fin (n)) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows
      (fun a b => if a.val ≤ b.val then 1 else 0) p F phat mhat xp yp i t r j))
    (θ : ℝ) : C12JetsOn
      ((fun q : ℝ × ((Fin (n+1) ⊕ Fin (n)) → ℝ) => (θ-q.1,q.2)) ⁻¹' C12RowDeterminant.domain D)
      (fun t w => BlockFormula.unequalDensity (p (θ-t)) (F (θ-t)) (phat (θ-t)) mhat
        (fun i => w (Sum.inl i)) xp (fun j => w (Sum.inr j)) yp) :=
  (unequalJets p F phat mhat xp yp D hD J).timeReverse θ

lemma unequal_backward_sqrtNoise_generator_zero {n : ℕ}
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin (n+1) → ℝ) (yp : Fin (n) → ℝ)
    (D : (Fin (n+1) ⊕ Fin (n)) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows (fun a b => if a.val ≤ b.val then 1 else 0) p F phat mhat xp yp i t r j))
    (a drift ahat drifthat : ℝ → ℝ)
    (hPDE : ∀ i j t r, (t,r) ∈ D i →
      (J i j).time t r = diffusionBlockRowCoefficient a ahat i r * (J i j).hessian t r 1 1 +
        diffusionBlockRowCoefficient drift drifthat i r * (J i j).space t r 1)
    (θ t : ℝ) (w : (Fin (n+1) ⊕ Fin (n)) → ℝ) (hw : (θ-t,w) ∈ C12RowDeterminant.domain D)
    (ha : ∀ i, 0 ≤ diffusionBlockRowCoefficient a ahat i (w i)) :
    (unequalBackwardJets p F phat mhat xp yp D hD J θ).time t w + ∑ i,
      ((1 / 2 : ℝ) * (Real.sqrt (2 * diffusionBlockRowCoefficient a ahat i (w i))) ^ 2 *
        (unequalBackwardJets p F phat mhat xp yp D hD J θ).hessian t w (Pi.single i 1) (Pi.single i 1) +
       diffusionBlockRowCoefficient drift drifthat i (w i) *
        (unequalBackwardJets p F phat mhat xp yp D hD J θ).space t w (Pi.single i 1)) = 0 := by
  exact backward_sqrtNoise_generator_zero (fun a b => if a.val ≤ b.val then 1 else 0) p F phat mhat xp yp D hD J
    a drift ahat drifthat hPDE θ t w hw ha

/-- Literal equal-level backwards test with the source indicator preserved. -/
def equalBackwardJets {n : ℕ} (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin (n) → ℝ) (yp : Fin (n) → ℝ)
    (D : (Fin (n) ⊕ Fin (n)) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows
      (fun a b => if a.val < b.val then 1 else 0) p F phat mhat xp yp i t r j))
    (θ : ℝ) : C12JetsOn
      ((fun q : ℝ × ((Fin (n) ⊕ Fin (n)) → ℝ) => (θ-q.1,q.2)) ⁻¹' C12RowDeterminant.domain D)
      (fun t w => BlockFormula.equalDensity (p (θ-t)) (F (θ-t)) (phat (θ-t)) mhat
        (fun i => w (Sum.inl i)) xp (fun j => w (Sum.inr j)) yp) :=
  (equalJets p F phat mhat xp yp D hD J).timeReverse θ

lemma equal_backward_sqrtNoise_generator_zero {n : ℕ}
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : Fin (n) → ℝ) (yp : Fin (n) → ℝ)
    (D : (Fin (n) ⊕ Fin (n)) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ i j, C12JetsOn (D i) (fun t r => diffusionBlockRows (fun a b => if a.val < b.val then 1 else 0) p F phat mhat xp yp i t r j))
    (a drift ahat drifthat : ℝ → ℝ)
    (hPDE : ∀ i j t r, (t,r) ∈ D i →
      (J i j).time t r = diffusionBlockRowCoefficient a ahat i r * (J i j).hessian t r 1 1 +
        diffusionBlockRowCoefficient drift drifthat i r * (J i j).space t r 1)
    (θ t : ℝ) (w : (Fin (n) ⊕ Fin (n)) → ℝ) (hw : (θ-t,w) ∈ C12RowDeterminant.domain D)
    (ha : ∀ i, 0 ≤ diffusionBlockRowCoefficient a ahat i (w i)) :
    (equalBackwardJets p F phat mhat xp yp D hD J θ).time t w + ∑ i,
      ((1 / 2 : ℝ) * (Real.sqrt (2 * diffusionBlockRowCoefficient a ahat i (w i))) ^ 2 *
        (equalBackwardJets p F phat mhat xp yp D hD J θ).hessian t w (Pi.single i 1) (Pi.single i 1) +
       diffusionBlockRowCoefficient drift drifthat i (w i) *
        (equalBackwardJets p F phat mhat xp yp D hD J θ).space t w (Pi.single i 1)) = 0 := by
  exact backward_sqrtNoise_generator_zero (fun a b => if a.val < b.val then 1 else 0) p F phat mhat xp yp D hD J
    a drift ahat drifthat hPDE θ t w hw ha

end C12Block

end InterlacingDiffusions.Analysis
