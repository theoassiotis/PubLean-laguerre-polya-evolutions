module

public import HuaPickrell.FullConfluence
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Sigma
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! Simultaneous confluence in two distinct blocks, by block Newton interpolation. -/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace HuaPickrell
namespace BlockConfluence

set_option backward.isDefEq.respectTransparency false

noncomputable def evaluation {m n : ℕ} (f : (Fin m ⊕ Fin n) → ℝ → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  fun i j => f j (Sum.elim x y i)

noncomputable def coefficients {m n : ℕ} [NeZero m] [NeZero n]
    (f : (Fin m ⊕ Fin n) → ℝ → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Sum.elim (fun i j => newtonCoefficients x (fun r _ => f j (x r)) i 0)
    (fun i j => newtonCoefficients y (fun r _ => f j (y r)) i 0)

noncomputable def blockNewton {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (newtonEvaluation x) 0 0 (newtonEvaluation y)

theorem det_blockNewton {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) :
    (blockNewton x y).det = vandermonde x * vandermonde y := by
  rw [blockNewton, Matrix.det_fromBlocks_zero₂₁, det_newtonEvaluation, det_newtonEvaluation]

theorem blockNewton_mul_coefficients {m n : ℕ} [NeZero m] [NeZero n]
    (f : (Fin m ⊕ Fin n) → ℝ → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (hx : vandermonde x ≠ 0) (hy : vandermonde y ≠ 0) :
    blockNewton x y * coefficients f x y = evaluation f x y := by
  ext i j
  cases i with
  | inl i =>
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i 0)
      (newtonCoefficients_interpolate x (fun r _ => f j (x r)) hx)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, blockNewton, coefficients, evaluation,
      Matrix.fromBlocks] using h
  | inr i =>
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i 0)
      (newtonCoefficients_interpolate y (fun r _ => f j (y r)) hy)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, blockNewton, coefficients, evaluation,
      Matrix.fromBlocks] using h

theorem normalized_det_eq_coefficients {m n : ℕ} [NeZero m] [NeZero n]
    (f : (Fin m ⊕ Fin n) → ℝ → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (hx : vandermonde x ≠ 0) (hy : vandermonde y ≠ 0) :
    (evaluation f x y).det / (vandermonde x * vandermonde y) = (coefficients f x y).det := by
  rw [← blockNewton_mul_coefficients f x y hx hy, Matrix.det_mul, det_blockNewton]
  field_simp

noncomputable def confluentRows {m n : ℕ} (f : (Fin m ⊕ Fin n) → ℝ → ℝ)
    (u v : ℝ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Sum.elim (fun i j => (i.val.factorial : ℝ)⁻¹ * iteratedDeriv i.val (f j) u)
    (fun i j => (i.val.factorial : ℝ)⁻¹ * iteratedDeriv i.val (f j) v)

/-- Both blocks conflate at arbitrary rates, independently of one another. -/
theorem tendsto_coefficients {m n : ℕ} [NeZero m] [NeZero n] {A : Type*}
    (L : Filter A) (x : A → Fin m → ℝ) (y : A → Fin n → ℝ) (u v : ℝ)
    (hx : ∀ i, Tendsto (fun a => x a i) L (𝓝 u))
    (hy : ∀ i, Tendsto (fun a => y a i) L (𝓝 v))
    (hxs : ∀ᶠ a in L, StrictMono (x a)) (hys : ∀ᶠ a in L, StrictMono (y a))
    (f : (Fin m ⊕ Fin n) → ℝ → ℝ)
    (hfm : ∀ j, ContDiff ℝ (m - 1 : ℕ) (f j))
    (hfn : ∀ j, ContDiff ℝ (n - 1 : ℕ) (f j)) :
    Tendsto (fun a => coefficients f (x a) (y a)) L (𝓝 (confluentRows f u v)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  cases i with
  | inl i =>
    exact FullConfluence.tendsto_newtonCoefficients_full_collision L x u hx hxs
      (fun _ => f j) (fun _ => hfm j) i 0
  | inr i =>
    exact FullConfluence.tendsto_newtonCoefficients_full_collision L y v hy hys
      (fun _ => f j) (fun _ => hfn j) i 0

noncomputable def crossGaps {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, (y j - x i)

/-- The mixed-block normalization includes every cross-block gap as well as
the two within-block Vandermondes. At distinct block limits no cross gap vanishes. -/
theorem tendsto_normalized_det_two_blocks {m n : ℕ} [NeZero m] [NeZero n] {A : Type*}
    (L : Filter A) (x : A → Fin m → ℝ) (y : A → Fin n → ℝ) (u v : ℝ)
    (huv : u ≠ v)
    (hx : ∀ i, Tendsto (fun a => x a i) L (𝓝 u))
    (hy : ∀ i, Tendsto (fun a => y a i) L (𝓝 v))
    (hxs : ∀ᶠ a in L, StrictMono (x a)) (hys : ∀ᶠ a in L, StrictMono (y a))
    (f : (Fin m ⊕ Fin n) → ℝ → ℝ)
    (hfm : ∀ j, ContDiff ℝ (m - 1 : ℕ) (f j))
    (hfn : ∀ j, ContDiff ℝ (n - 1 : ℕ) (f j)) :
    Tendsto (fun a => (evaluation f (x a) (y a)).det /
      (vandermonde (x a) * vandermonde (y a) * crossGaps (x a) (y a))) L
      (𝓝 ((confluentRows f u v).det / (v - u) ^ (m * n))) := by
  have hc := tendsto_coefficients L x y u v hx hy hxs hys f hfm hfn
  have hdet := (continuous_id.matrix_det.tendsto (confluentRows f u v)).comp hc
  have hcross : Tendsto (fun a => crossGaps (x a) (y a)) L (𝓝 ((v - u) ^ (m * n))) := by
    have ht := tendsto_finsetProd Finset.univ (fun (i : Fin m) _ =>
      tendsto_finsetProd Finset.univ (fun (j : Fin n) _ => (hy j).sub (hx i)))
    simpa only [crossGaps, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, Nat.mul_comm n m] using ht
  have ht := hdet.div hcross (pow_ne_zero _ (sub_ne_zero.mpr huv.symm))
  apply ht.congr'
  filter_upwards [hxs, hys] with a hxa hya
  change (coefficients f (x a) (y a)).det / crossGaps (x a) (y a) = _
  rw [← normalized_det_eq_coefficients f (x a) (y a)
    (vandermonde_pos_of_strict ⟨x a, hxa.monotone⟩ hxa).ne'
    (vandermonde_pos_of_strict ⟨y a, hya.monotone⟩ hya).ne']
  simp only [div_mul_eq_div_div]

theorem vandermonde_addCases {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) :
    vandermonde (Fin.addCases x y) = vandermonde x * vandermonde y * crossGaps x y := by
  unfold vandermonde crossGaps
  simp_rw [Finset.prod_filter]
  rw [Fin.prod_univ_add]
  simp_rw [Fin.prod_univ_add]
  have hll (i j : Fin m) : Fin.castAdd n i < Fin.castAdd n j ↔ i < j := Iff.rfl
  have hlr (i : Fin m) (j : Fin n) : Fin.castAdd n i < Fin.natAdd m j := by
    change i.val < m + j.val
    omega
  have hrl (i : Fin n) (j : Fin m) : ¬ Fin.natAdd m i < Fin.castAdd n j := by
    change ¬ m + i.val < j.val
    omega
  simp only [Fin.addCases_left, Fin.addCases_right, hll, hlr, hrl, ite_true, ite_false,
    Fin.natAdd_lt_natAdd_iff, Finset.prod_const_one, one_mul, Finset.prod_mul_distrib]
  ring

theorem evaluation_reindex {m n : ℕ} (f : (Fin m ⊕ Fin n) → ℝ → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (evaluation f x y) =
      Matrix.of (fun i j => f (finSumFinEquiv.symm j) (Fin.addCases x y i)) := by
  ext i j
  change f _ (Sum.elim x y (finSumFinEquiv.symm i)) = f _ (Fin.addCases x y i)
  congr 1
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp
  · simp

noncomputable def derivativeRows {m n : ℕ} (f : (Fin m ⊕ Fin n) → ℝ → ℝ)
    (u v : ℝ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Sum.elim (fun i j => iteratedDeriv i.val (f j) u)
    (fun i j => iteratedDeriv i.val (f j) v)

theorem det_confluentRows {m n : ℕ} (f : (Fin m ⊕ Fin n) → ℝ → ℝ) (u v : ℝ) :
    (confluentRows f u v).det =
      ((∏ i : Fin m, (i.val.factorial : ℝ)⁻¹) *
        (∏ i : Fin n, (i.val.factorial : ℝ)⁻¹)) * (derivativeRows f u v).det := by
  let c : Fin m ⊕ Fin n → ℝ := Sum.elim (fun i => (i.val.factorial : ℝ)⁻¹)
    (fun i => (i.val.factorial : ℝ)⁻¹)
  have he : confluentRows f u v = Matrix.of (fun i j => c i * derivativeRows f u v i j) := by
    ext i j
    cases i <;> rfl
  rw [he, Matrix.det_mul_column, Fintype.prod_sum_type]
  rfl

/-- Exact source-facing Vandermonde quotient at two distinct collision blocks.
Both block sizes and all internal approach rates are arbitrary. -/
theorem tendsto_vandermonde_quotient_two_blocks {m n : ℕ} [NeZero m] [NeZero n] {A : Type*}
    (L : Filter A) (x : A → Fin m → ℝ) (y : A → Fin n → ℝ) (u v : ℝ)
    (huv : u ≠ v)
    (hx : ∀ i, Tendsto (fun a => x a i) L (𝓝 u))
    (hy : ∀ i, Tendsto (fun a => y a i) L (𝓝 v))
    (hxs : ∀ᶠ a in L, StrictMono (x a)) (hys : ∀ᶠ a in L, StrictMono (y a))
    (f : Fin (m + n) → ℝ → ℝ)
    (hfm : ∀ j, ContDiff ℝ (m - 1 : ℕ) (f j))
    (hfn : ∀ j, ContDiff ℝ (n - 1 : ℕ) (f j)) :
    Tendsto (fun a => (Matrix.of (fun i j => f j (Fin.addCases (x a) (y a) i))).det /
      vandermonde (Fin.addCases (x a) (y a))) L
      (𝓝 (((∏ i : Fin m, (i.val.factorial : ℝ)⁻¹) *
        (∏ i : Fin n, (i.val.factorial : ℝ)⁻¹)) *
        (derivativeRows (fun j => f (finSumFinEquiv j)) u v).det / (v - u) ^ (m * n))) := by
  let g : (Fin m ⊕ Fin n) → ℝ → ℝ := fun j => f (finSumFinEquiv j)
  have ht := tendsto_normalized_det_two_blocks L x y u v huv hx hy hxs hys g
    (fun j => hfm _) (fun j => hfn _)
  rw [det_confluentRows] at ht
  apply ht.congr'
  filter_upwards [] with a
  rw [vandermonde_addCases]
  congr 1
  rw [← Matrix.det_reindex_self finSumFinEquiv (evaluation g (x a) (y a)), evaluation_reindex]
  congr 1
  ext i j
  simp [g]

/-- Every strictly ordered approach to a boundary point with two collision blocks
has the corrected confluent determinant limit. -/
theorem tendsto_vandermonde_quotient_two_blocks_nhds {m n : ℕ} [NeZero m] [NeZero n]
    (u v : ℝ) (huv : u < v) (f : Fin (m + n) → ℝ → ℝ)
    (hfm : ∀ j, ContDiff ℝ (m - 1 : ℕ) (f j))
    (hfn : ∀ j, ContDiff ℝ (n - 1 : ℕ) (f j)) :
    Tendsto (fun x : Fin (m + n) → ℝ => (Matrix.of (fun i j => f j (x i))).det /
      vandermonde x)
      (𝓝[{x : Fin (m + n) → ℝ | StrictMono x}]
        (Fin.addCases (fun _ : Fin m => u) (fun _ : Fin n => v)))
      (𝓝 (((∏ i : Fin m, (i.val.factorial : ℝ)⁻¹) *
        (∏ i : Fin n, (i.val.factorial : ℝ)⁻¹)) *
        (derivativeRows (fun j => f (finSumFinEquiv j)) u v).det / (v - u) ^ (m * n))) := by
  let L := 𝓝[{x : Fin (m + n) → ℝ | StrictMono x}]
    (Fin.addCases (fun _ : Fin m => u) (fun _ : Fin n => v))
  let x := fun (a : Fin (m + n) → ℝ) (i : Fin m) => a (i.castAdd n)
  let y := fun (a : Fin (m + n) → ℝ) (i : Fin n) => a (i.natAdd m)
  have hx (i : Fin m) : Tendsto (fun a => x a i) L (𝓝 u) := by
    have hc : Continuous (fun a : Fin (m + n) → ℝ => a (i.castAdd n)) := continuous_apply _
    simpa [L, x] using hc.tendsto
      (Fin.addCases (fun _ : Fin m => u) (fun _ : Fin n => v)) |>.mono_left nhdsWithin_le_nhds
  have hy (i : Fin n) : Tendsto (fun a => y a i) L (𝓝 v) := by
    have hc : Continuous (fun a : Fin (m + n) → ℝ => a (i.natAdd m)) := continuous_apply _
    simpa [L, y] using hc.tendsto
      (Fin.addCases (fun _ : Fin m => u) (fun _ : Fin n => v)) |>.mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ a in L, StrictMono a := self_mem_nhdsWithin
  have hxs : ∀ᶠ a in L, StrictMono (x a) := by
    filter_upwards [hs] with a ha
    intro i j hij
    exact ha hij
  have hys : ∀ᶠ a in L, StrictMono (y a) := by
    filter_upwards [hs] with a ha
    intro i j hij
    exact ha (by simpa using hij)
  have ht := tendsto_vandermonde_quotient_two_blocks L x y u v huv.ne hx hy hxs hys f hfm hfn
  apply ht.congr'
  filter_upwards [] with a
  have he : Fin.addCases (x a) (y a) = a := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [x, y]
  rw [he]
  congr 2
  ext i j
  exact congrArg (f j) (congrFun he i)

namespace Many

abbrev Index {B : ℕ} (d : Fin B → ℕ) := (b : Fin B) × Fin (d b)

def fibreEquiv {B : ℕ} (d : Fin B → ℕ) (b : Fin B) :
    {i : Index d // i.1 = b} ≃ Fin (d b) where
  toFun i := i.property ▸ i.val.2
  invFun i := ⟨⟨b, i⟩, rfl⟩
  left_inv := by rintro ⟨⟨c, i⟩, h⟩; cases h; rfl
  right_inv := by intro i; rfl

/-- Determinant factorization for finitely many dependent-size diagonal blocks. -/
theorem det_blockDiagonal {B : ℕ} (d : Fin B → ℕ)
    (M : ∀ b, Matrix (Fin (d b)) (Fin (d b)) ℝ) :
    (Matrix.blockDiagonal' M).det = ∏ b, (M b).det := by
  have ht : (Matrix.blockDiagonal' M).BlockTriangular Sigma.fst := by
    intro i j hij
    exact Matrix.blockDiagonal'_apply_ne M i.2 j.2 (ne_of_gt hij)
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro b _
  rw [← Matrix.det_reindex_self (fibreEquiv d b)
    ((Matrix.blockDiagonal' M).toSquareBlock Sigma.fst b)]
  congr 1
  ext i j
  change Matrix.blockDiagonal' M ⟨b, i⟩ ⟨b, j⟩ = M b i j
  exact Matrix.blockDiagonal'_apply_eq M b i j

noncomputable def evaluation {B : ℕ} (d : Fin B → ℕ) (f : Index d → ℝ → ℝ)
    (x : ∀ b, Fin (d b) → ℝ) : Matrix (Index d) (Index d) ℝ :=
  fun i j => f j (x i.1 i.2)

noncomputable def coefficients {B : ℕ} (d : Fin B → ℕ) [∀ b, NeZero (d b)]
    (f : Index d → ℝ → ℝ) (x : ∀ b, Fin (d b) → ℝ) : Matrix (Index d) (Index d) ℝ :=
  fun i j => newtonCoefficients (x i.1) (fun r _ => f j (x i.1 r)) i.2 0

noncomputable def blockNewton {B : ℕ} (d : Fin B → ℕ) (x : ∀ b, Fin (d b) → ℝ) :
    Matrix (Index d) (Index d) ℝ := Matrix.blockDiagonal' (fun b => newtonEvaluation (x b))

theorem blockNewton_mul_coefficients {B : ℕ} (d : Fin B → ℕ) [∀ b, NeZero (d b)]
    (f : Index d → ℝ → ℝ) (x : ∀ b, Fin (d b) → ℝ)
    (hx : ∀ b, vandermonde (x b) ≠ 0) :
    blockNewton d x * coefficients d f x = evaluation d f x := by
  classical
  ext i j
  rcases i with ⟨b, i⟩
  have h := congrArg (fun M : Matrix (Fin (d b)) (Fin (d b)) ℝ => M i 0)
    (newtonCoefficients_interpolate (x b) (fun r _ => f j (x b r)) (hx b))
  simpa [Matrix.mul_apply, Fintype.sum_sigma, blockNewton, Matrix.blockDiagonal'_apply,
    coefficients, evaluation] using h

theorem normalized_det_eq_coefficients {B : ℕ} (d : Fin B → ℕ) [∀ b, NeZero (d b)]
    (f : Index d → ℝ → ℝ) (x : ∀ b, Fin (d b) → ℝ)
    (hx : ∀ b, vandermonde (x b) ≠ 0) :
    (evaluation d f x).det / (∏ b, vandermonde (x b)) = (coefficients d f x).det := by
  rw [← blockNewton_mul_coefficients d f x hx, Matrix.det_mul]
  have hd : (blockNewton d x).det = ∏ b, vandermonde (x b) := by
    rw [blockNewton, det_blockDiagonal]
    simp_rw [det_newtonEvaluation]
  rw [hd]
  have hn : (∏ b, vandermonde (x b)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hx b
  field_simp

noncomputable def confluentRows {B : ℕ} (d : Fin B → ℕ) (f : Index d → ℝ → ℝ)
    (z : Fin B → ℝ) : Matrix (Index d) (Index d) ℝ :=
  fun i j => (i.2.val.factorial : ℝ)⁻¹ * iteratedDeriv i.2.val (f j) (z i.1)

theorem tendsto_coefficients {B : ℕ} (d : Fin B → ℕ) [∀ b, NeZero (d b)] {A : Type*}
    (L : Filter A) (x : A → ∀ b, Fin (d b) → ℝ) (z : Fin B → ℝ)
    (hx : ∀ b i, Tendsto (fun a => x a b i) L (𝓝 (z b)))
    (hs : ∀ᶠ a in L, ∀ b, StrictMono (x a b))
    (f : Index d → ℝ → ℝ) (hf : ∀ b j, ContDiff ℝ (d b - 1 : ℕ) (f j)) :
    Tendsto (fun a => coefficients d f (x a)) L (𝓝 (confluentRows d f z)) := by
  apply tendsto_pi_nhds.mpr
  rintro ⟨b, i⟩
  apply tendsto_pi_nhds.mpr
  intro j
  exact FullConfluence.tendsto_newtonCoefficients_full_collision L (fun a => x a b)
    (z b) (hx b) (hs.mono fun a ha => ha b) (fun _ => f j) (fun _ => hf b j) i 0

noncomputable def crossGaps {B : ℕ} (d : Fin B → ℕ) (x : ∀ b, Fin (d b) → ℝ) : ℝ :=
  ∏ b : Fin B, ∏ c ∈ Finset.univ.filter (b < ·), ∏ i : Fin (d b), ∏ j : Fin (d c),
    (x c j - x b i)

noncomputable def limitingCrossGaps {B : ℕ} (d : Fin B → ℕ) (z : Fin B → ℝ) : ℝ :=
  ∏ b : Fin B, ∏ c ∈ Finset.univ.filter (b < ·), (z c - z b) ^ (d b * d c)

theorem limitingCrossGaps_ne_zero {B : ℕ} (d : Fin B → ℕ) (z : Fin B → ℝ)
    (hz : Function.Injective z) : limitingCrossGaps d z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro b _
  apply Finset.prod_ne_zero_iff.mpr
  intro c hc
  exact pow_ne_zero _ (sub_ne_zero.mpr (hz.ne (Finset.mem_filter.mp hc).2.ne'))

theorem tendsto_crossGaps {B : ℕ} (d : Fin B → ℕ) {A : Type*}
    (L : Filter A) (x : A → ∀ b, Fin (d b) → ℝ) (z : Fin B → ℝ)
    (hx : ∀ b i, Tendsto (fun a => x a b i) L (𝓝 (z b))) :
    Tendsto (fun a => crossGaps d (x a)) L (𝓝 (limitingCrossGaps d z)) := by
  apply tendsto_finsetProd
  intro b _
  apply tendsto_finsetProd
  intro c _
  have ht := tendsto_finsetProd Finset.univ (fun (i : Fin (d b)) _ =>
    tendsto_finsetProd Finset.univ (fun (j : Fin (d c)) _ => (hx c j).sub (hx b i)))
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, Nat.mul_comm (d c) (d b)] using ht

/-- Arbitrarily many collision blocks of arbitrary positive sizes. The denominator
is explicitly factored into all internal Vandermondes and all cross-block gaps. -/
theorem tendsto_normalized_det_blocks {B : ℕ} (d : Fin B → ℕ) [∀ b, NeZero (d b)] {A : Type*}
    (L : Filter A) (x : A → ∀ b, Fin (d b) → ℝ) (z : Fin B → ℝ)
    (hz : Function.Injective z)
    (hx : ∀ b i, Tendsto (fun a => x a b i) L (𝓝 (z b)))
    (hs : ∀ᶠ a in L, ∀ b, StrictMono (x a b))
    (f : Index d → ℝ → ℝ) (hf : ∀ b j, ContDiff ℝ (d b - 1 : ℕ) (f j)) :
    Tendsto (fun a => (evaluation d f (x a)).det /
      ((∏ b, vandermonde (x a b)) * crossGaps d (x a))) L
      (𝓝 ((confluentRows d f z).det / limitingCrossGaps d z)) := by
  have hc := tendsto_coefficients d L x z hx hs f hf
  have hd := (continuous_id.matrix_det.tendsto (confluentRows d f z)).comp hc
  have ht := hd.div (tendsto_crossGaps d L x z hx) (limitingCrossGaps_ne_zero d z hz)
  apply ht.congr'
  filter_upwards [hs] with a ha
  change (coefficients d f (x a)).det / crossGaps d (x a) = _
  rw [← normalized_det_eq_coefficients d f (x a) (fun b =>
    (vandermonde_pos_of_strict ⟨x a b, (ha b).monotone⟩ (ha b)).ne')]
  simp only [div_mul_eq_div_div]

noncomputable def derivativeRows {B : ℕ} (d : Fin B → ℕ) (f : Index d → ℝ → ℝ)
    (z : Fin B → ℝ) : Matrix (Index d) (Index d) ℝ :=
  fun i j => iteratedDeriv i.2.val (f j) (z i.1)

theorem det_confluentRows {B : ℕ} (d : Fin B → ℕ) (f : Index d → ℝ → ℝ)
    (z : Fin B → ℝ) :
    (confluentRows d f z).det =
      (∏ b : Fin B, ∏ i : Fin (d b), (i.val.factorial : ℝ)⁻¹) * (derivativeRows d f z).det := by
  have he : confluentRows d f z = Matrix.of (fun i j : Index d =>
      (i.2.val.factorial : ℝ)⁻¹ * derivativeRows d f z i j) := rfl
  rw [he, Matrix.det_mul_column, Fintype.prod_sigma]

/-- Explicit factorial form of the arbitrary-block limit. -/
theorem tendsto_normalized_det_blocks_factorials {B : ℕ} (d : Fin B → ℕ)
    [∀ b, NeZero (d b)] {A : Type*}
    (L : Filter A) (x : A → ∀ b, Fin (d b) → ℝ) (z : Fin B → ℝ)
    (hz : Function.Injective z)
    (hx : ∀ b i, Tendsto (fun a => x a b i) L (𝓝 (z b)))
    (hs : ∀ᶠ a in L, ∀ b, StrictMono (x a b))
    (f : Index d → ℝ → ℝ) (hf : ∀ b j, ContDiff ℝ (d b - 1 : ℕ) (f j)) :
    Tendsto (fun a => (evaluation d f (x a)).det /
      ((∏ b, vandermonde (x a b)) * crossGaps d (x a))) L
      (𝓝 ((∏ b : Fin B, ∏ i : Fin (d b), (i.val.factorial : ℝ)⁻¹) *
        (derivativeRows d f z).det / limitingCrossGaps d z)) := by
  simpa only [det_confluentRows] using
    tendsto_normalized_det_blocks d L x z hz hx hs f hf

/-- The finite combinatorial data needed to flatten block-indexed rows to the
source's ascending `Fin N` convention. No analytic convergence is assumed here. -/
structure OrderedFlattening {B : ℕ} (d : Fin B → ℕ) (N : ℕ) where
  equiv : Index d ≃ Fin N
  within : ∀ b (i j : Fin (d b)), equiv ⟨b, i⟩ < equiv ⟨b, j⟩ ↔ i < j
  between : ∀ b c, b < c → ∀ (i : Fin (d b)) (j : Fin (d c)),
    equiv ⟨b, i⟩ < equiv ⟨c, j⟩

/-- The canonical increasing enumeration of the lexicographically ordered blocks. -/
noncomputable def orderedFlattening {B : ℕ} (d : Fin B → ℕ) :
    OrderedFlattening d (∑ b, d b) := by
  classical
  letI : LinearOrder (_root_.Lex (Index d)) := Sigma.Lex.linearOrder
  let e : Fin (∑ b, d b) ≃o Lex (Index d) :=
    Fintype.orderIsoFinOfCardEq _ (by simp [Index, Fintype.card_sigma])
  refine ⟨toLex.trans e.symm.toEquiv, ?_, ?_⟩
  · intro b i j
    change e.symm (toLex ⟨b, i⟩) < e.symm (toLex ⟨b, j⟩) ↔ i < j
    rw [e.symm.lt_iff_lt]
    rw [Sigma.Lex.lt_def]
    change (b < b ∨ ∃ h : b = b, h ▸ i < j) ↔ i < j
    simp
  · intro b c hbc i j
    change e.symm (toLex ⟨b, i⟩) < e.symm (toLex ⟨c, j⟩)
    apply e.symm.strictMono
    exact Sigma.Lex.left _ _ hbc

theorem vandermonde_flatten {B N : ℕ} (d : Fin B → ℕ) (E : OrderedFlattening d N)
    (x : ∀ b, Fin (d b) → ℝ) :
    vandermonde (fun k => x (E.equiv.symm k).1 (E.equiv.symm k).2) =
      (∏ b, vandermonde (x b)) * crossGaps d x := by
  classical
  have hrow (b : Fin B) (i : Fin (d b)) :
      (∏ c : Fin B, ∏ j : Fin (d c),
        if E.equiv ⟨b, i⟩ < E.equiv ⟨c, j⟩ then x c j - x b i else 1) =
      (∏ j : Fin (d b), if i < j then x b j - x b i else 1) *
        (∏ c ∈ Finset.univ.filter (b < ·), ∏ j : Fin (d c), (x c j - x b i)) := by
    have hterm (c : Fin B) :
        (∏ j : Fin (d c), if E.equiv ⟨b, i⟩ < E.equiv ⟨c, j⟩ then x c j - x b i else 1) =
        (if c = b then (∏ j : Fin (d b), if i < j then x b j - x b i else 1) else 1) *
        (if b < c then ∏ j : Fin (d c), (x c j - x b i) else 1) := by
      by_cases hcb : c = b
      · subst c
        simp [E.within]
      · by_cases hbc : b < c
        · simp [hcb, hbc, E.between b c hbc]
        · have hlt : c < b := lt_of_le_of_ne (le_of_not_gt hbc) hcb
          have hn (j : Fin (d c)) : ¬ E.equiv ⟨b, i⟩ < E.equiv ⟨c, j⟩ :=
            not_lt_of_ge (E.between c b hlt j i).le
          simp [hcb, hbc, hn]
    simp_rw [hterm, Finset.prod_mul_distrib]
    simp [Finset.prod_filter]
  have hprod (g : Fin N → ℝ) : (∏ k, g k) = ∏ i : Index d, g (E.equiv i) :=
    (Equiv.prod_comp E.equiv g).symm
  unfold vandermonde
  simp only [Finset.prod_filter]
  rw [hprod]
  simp_rw [hprod]
  simp only [Fintype.prod_sigma]
  have hval (b : Fin B) (i : Fin (d b)) :
      x (E.equiv.symm (E.equiv ⟨b, i⟩)).1 (E.equiv.symm (E.equiv ⟨b, i⟩)).2 = x b i :=
    congrArg (fun t : Index d => x t.1 t.2) (E.equiv.symm_apply_apply ⟨b, i⟩)
  simp_rw [hval]
  simp_rw [hrow, Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  rw [Finset.prod_comm]

noncomputable def flatten {B : ℕ} (d : Fin B → ℕ) (x : ∀ b, Fin (d b) → ℝ) :
    Fin (∑ b, d b) → ℝ := fun k =>
  x ((orderedFlattening d).equiv.symm k).1 ((orderedFlattening d).equiv.symm k).2

noncomputable def derivativeMatrix {B : ℕ} (d : Fin B → ℕ)
    (f : Fin (∑ b, d b) → ℝ → ℝ) (z : Fin B → ℝ) :
    Matrix (Fin (∑ b, d b)) (Fin (∑ b, d b)) ℝ :=
  fun i j => iteratedDeriv ((orderedFlattening d).equiv.symm i).2.val (f j)
    (z ((orderedFlattening d).equiv.symm i).1)

/-- The arbitrary-block confluent limit with the source's actual ordered `Fin N`
evaluation determinant and Vandermonde. The finite flattening is constructed,
and its normalization and determinant correspondence are proved internally. -/
theorem tendsto_vandermonde_quotient_mixed {B : ℕ} (d : Fin B → ℕ)
    [∀ b, NeZero (d b)] {A : Type*}
    (L : Filter A) (x : A → ∀ b, Fin (d b) → ℝ) (z : Fin B → ℝ)
    (hz : Function.Injective z)
    (hx : ∀ b i, Tendsto (fun a => x a b i) L (𝓝 (z b)))
    (hs : ∀ᶠ a in L, ∀ b, StrictMono (x a b))
    (f : Fin (∑ b, d b) → ℝ → ℝ)
    (hf : ∀ b j, ContDiff ℝ (d b - 1 : ℕ) (f j)) :
    Tendsto (fun a => (Matrix.of (fun i j => f j (flatten d (x a) i))).det /
      vandermonde (flatten d (x a))) L
      (𝓝 ((∏ b : Fin B, ∏ i : Fin (d b), (i.val.factorial : ℝ)⁻¹) *
        (derivativeMatrix d f z).det / limitingCrossGaps d z)) := by
  let E := orderedFlattening d
  let g : Index d → ℝ → ℝ := fun j => f (E.equiv j)
  have ht := tendsto_normalized_det_blocks_factorials d L x z hz hx hs g (fun b j => hf b _)
  have hD : (derivativeRows d g z).det = (derivativeMatrix d f z).det := by
    rw [← Matrix.det_reindex_self E.equiv (derivativeRows d g z)]
    congr 1
    ext i j
    change iteratedDeriv (E.equiv.symm i).2.val (f (E.equiv (E.equiv.symm j)))
      (z (E.equiv.symm i).1) = _
    rw [E.equiv.apply_symm_apply]
    rfl
  rw [hD] at ht
  apply ht.congr'
  filter_upwards [] with a
  rw [show vandermonde (flatten d (x a)) =
    (∏ b, vandermonde (x a b)) * crossGaps d (x a) from vandermonde_flatten d E (x a)]
  congr 1
  rw [← Matrix.det_reindex_self E.equiv (evaluation d g (x a))]
  congr 1
  ext i j
  change f (E.equiv (E.equiv.symm j)) (x a (E.equiv.symm i).1 (E.equiv.symm i).2) = _
  rw [E.equiv.apply_symm_apply]
  rfl

end Many

end BlockConfluence
end HuaPickrell
