module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic

/-!
# Parameters and convergence in Proposition 2.5

Source: Assiotis, arXiv:2202.03362v3, Definitions 2.1–2.4 and (1), (4), (5).
All sequence indices here start at zero. `N = 0` is allowed; convergence is at `atTop`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

/-- The Weyl chamber (3), with zero-based indices. -/
structure Tuple (N : ℕ) where
  x : Fin N → ℝ
  ordered : Antitone x

namespace Tuple

/-- Positive reciprocal-root coordinates, padded by zero, Definition 2.3. -/
def pos {N : ℕ} (x : Tuple N) (i : ℕ) : ℝ :=
  if h : i < N then max (x.x ⟨i, h⟩) 0 else 0

/-- Negative reciprocal-root magnitudes, ordered from the other end and padded by zero. -/
def neg {N : ℕ} (x : Tuple N) (i : ℕ) : ℝ :=
  if h : i < N then max (-x.x ⟨N - 1 - i, by omega⟩) 0 else 0

def sum {N : ℕ} (x : Tuple N) : ℝ := ∑ i, x.x i

def sumSq {N : ℕ} (x : Tuple N) : ℝ := ∑ i, (x.x i) ^ 2

/-- The polynomial in (5); tuple entries are reciprocal roots, not roots. -/
noncomputable def polynomial {N : ℕ} (x : Tuple N) (z : ℂ) : ℂ :=
  ∏ i, (1 - z * (x.x i : ℂ))

@[simp] theorem pos_of_ge {N : ℕ} (x : Tuple N) {i : ℕ} (hi : N ≤ i) :
    x.pos i = 0 := by simp [pos, Nat.not_lt.mpr hi]

@[simp] theorem neg_of_ge {N : ℕ} (x : Tuple N) {i : ℕ} (hi : N ≤ i) :
    x.neg i = 0 := by simp [neg, Nat.not_lt.mpr hi]

theorem pos_nonneg {N : ℕ} (x : Tuple N) (i : ℕ) : 0 ≤ x.pos i := by
  unfold pos
  split <;> positivity

theorem neg_nonneg {N : ℕ} (x : Tuple N) (i : ℕ) : 0 ≤ x.neg i := by
  unfold neg
  split <;> positivity

theorem sumSq_nonneg {N : ℕ} (x : Tuple N) : 0 ≤ x.sumSq :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem polynomial_zero {N : ℕ} (x : Tuple N) : x.polynomial 0 = 1 := by
  simp [polynomial]

theorem polynomial_entire {N : ℕ} (x : Tuple N) :
    Differentiable ℂ x.polynomial := by
  unfold polynomial
  fun_prop

end Tuple

/-- The space Omega-hat of Definition 2.1. Summability explicitly records finiteness
of the two nonnegative square sums in that definition. -/
structure Parameters where
  pos : ℕ → ℝ
  neg : ℕ → ℝ
  pos_nonneg : ∀ i, 0 ≤ pos i
  neg_nonneg : ∀ i, 0 ≤ neg i
  pos_ordered : Antitone pos
  neg_ordered : Antitone neg
  gamma1 : ℝ
  delta : ℝ
  pos_sq_summable : Summable (fun i => (pos i) ^ 2)
  neg_sq_summable : Summable (fun i => (neg i) ^ 2)
  square_sum_le : (∑' i, (pos i) ^ 2) + (∑' i, (neg i) ^ 2) ≤ delta

namespace Parameters

/-- Equation (4), kept as a definition rather than an independent parameter. -/
noncomputable def gamma2 (ω : Parameters) : ℝ :=
  ω.delta - (∑' i, (ω.pos i) ^ 2) - (∑' i, (ω.neg i) ^ 2)

theorem gamma2_nonneg (ω : Parameters) : 0 ≤ ω.gamma2 := by
  have := ω.square_sum_le
  unfold gamma2
  linarith

theorem delta_nonneg (ω : Parameters) : 0 ≤ ω.delta :=
  (add_nonneg (tsum_nonneg fun _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)).trans
    ω.square_sum_le

theorem delta_eq (ω : Parameters) :
    ω.delta = ω.gamma2 + (∑' i, (ω.pos i) ^ 2) + (∑' i, (ω.neg i) ^ 2) := by
  unfold gamma2
  ring

end Parameters

/-- Genus-one Weierstrass factor, with the sign convention of equation (1). -/
noncomputable def factor (w : ℂ) : ℂ := (1 - w) * Complex.exp w

/-- A single signed canonical product. Existence and local uniform convergence are proved
separately, so the default convention for nonconvergent `tprod`s is never used as a proof. -/
noncomputable def canonicalProduct (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∏' i, factor (z * (a i : ℂ))

/-- The explicit function in equation (1). -/
noncomputable def E (ω : Parameters) (z : ℂ) : ℂ :=
  Complex.exp (-(ω.gamma1 : ℂ) * z - (ω.gamma2 : ℂ) / 2 * z ^ 2) *
    canonicalProduct ω.pos z * canonicalProduct (fun i => -ω.neg i) z

/-- Definition 2.4, with the specified limit point in Omega-hat. -/
def Conditions {size : ℕ → ℕ} (x : (N : ℕ) → Tuple (size N)) (ω : Parameters) : Prop :=
  (∀ i, Tendsto (fun N => (x N).pos i) atTop (𝓝 (ω.pos i))) ∧
  (∀ i, Tendsto (fun N => (x N).neg i) atTop (𝓝 (ω.neg i))) ∧
  Tendsto (fun N => (x N).sum) atTop (𝓝 ω.gamma1) ∧
  Tendsto (fun N => (x N).sumSq) atTop (𝓝 ω.delta)

/-- The right-hand side of Proposition 2.5. -/
def Converges {size : ℕ → ℕ} (x : (N : ℕ) → Tuple (size N)) (ω : Parameters) : Prop :=
  TendstoLocallyUniformlyOn (fun N => (x N).polynomial) (E ω) atTop Set.univ

end OV
