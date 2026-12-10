module

public import InterlacingDiffusions.Analysis.BrownianEqualBlockProjection
public import InterlacingDiffusions.Analysis.BrownianBlockIntertwining

/-! Actual initial-Y integration for the signed equal-size Brownian block
formula. No positivity or stochastic transition-law identification is asserted. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal

namespace InterlacingDiffusions

private theorem equal_det_rows_expansion {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ) :
    M.det = ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem integrable_equal_fromRows_pi {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → (Fin n ⊕ Fin n) → ℝ → ℝ)
    (R : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ i)) :
    Integrable (fun y : Fin n → ℝ =>
      (Matrix.fromRows R (Matrix.of (fun i j => f i j (y i)))).det) (Measure.pi μ) := by
  simp_rw [equal_det_rows_expansion, Fintype.prod_sum_type]
  simp only [Matrix.fromRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  apply integrable_finsetSum
  intro σ hσ
  exact ((Integrable.fintype_prod (fun i => hf i (σ (Sum.inr i)))).const_mul _).const_mul _

set_option backward.isDefEq.respectTransparency false in
private theorem integral_equal_fromRows_pi {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → (Fin n ⊕ Fin n) → ℝ → ℝ)
    (R : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ i)) :
    (∫ y : Fin n → ℝ,
      (Matrix.fromRows R (Matrix.of (fun i j => f i j (y i)))).det ∂Measure.pi μ) =
      (Matrix.fromRows R (Matrix.of (fun i j => ∫ a, f i j a ∂μ i))).det := by
  simp_rw [equal_det_rows_expansion, Fintype.prod_sum_type]
  simp only [Matrix.fromRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [integral_finsetSum _ (fun σ _ =>
    ((Integrable.fintype_prod (fun i => hf i (σ (Sum.inr i)))).const_mul _).const_mul _)]
  simp_rw [integral_const_mul, integral_fintype_prod_eq_prod]

private def initialEqualDifference : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ
  | 0 => 0
  | n + 1 => Matrix.of (Fin.cons (fun k : Fin (n + 1) => -(if k = 0 then 1 else 0))
    (fun i k => (if k = i.castSucc then 1 else 0) - (if k = i.succ then 1 else 0)))

private def firstRowOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i _j => if i.val = 0 then 1 else 0)

private theorem initialEqualDifference_mul {n : ℕ} {α : Type*} (A : Matrix (Fin (n + 1)) α ℝ)
    (i : Fin (n + 1)) (j : α) :
    (initialEqualDifference (n + 1) * A) i j =
      (Fin.cons (-A 0 j) (fun k : Fin n => A k.castSucc j - A k.succ j) : Fin (n + 1) → ℝ) i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Matrix.mul_apply, initialEqualDifference, neg_mul, Finset.sum_neg_distrib]
  · simp [Matrix.mul_apply, initialEqualDifference, sub_mul, Finset.sum_sub_distrib]

private theorem initialEqualDifference_step (n : ℕ) :
    initialEqualDifference n * equalInterlacingStep n + firstRowOnes n = 1 := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ n =>
    ext i j
    simp only [Matrix.add_apply, initialEqualDifference_mul, firstRowOnes, Matrix.of_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [equalInterlacingStep]
      · simp [equalInterlacingStep, Ne.symm (Fin.succ_ne_zero j)]
    · simp only [Fin.cons_succ, Fin.val_succ]
      rw [ite_eq_right (show i.val + 1 ≠ 0 by omega), add_zero]
      simp only [equalInterlacingStep, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ]
      by_cases heq : i.succ = j
      · subst j
        simp
      · have hval : i.val + 1 ≠ j.val := by
          intro h
          apply heq
          apply Fin.ext
          exact h
        by_cases hlt : i.val < j.val
        · have hlt' : i.val + 1 < j.val := by omega
          simp only [ite_eq_left hlt, ite_eq_left hlt', ite_eq_right heq, sub_self]
        · have hlt' : ¬ i.val + 1 < j.val := by omega
          simp only [ite_eq_right hlt, ite_eq_right hlt', ite_eq_right heq, sub_self]

private theorem det_integrated_equal_initialY {n : ℕ} (A F : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks A (F - equalInterlacingStep n)
      (initialEqualDifference n * A) (initialEqualDifference n * F + firstRowOnes n)).det = A.det := by
  let R := initialEqualDifference n
  let M := Matrix.fromBlocks A (F - equalInterlacingStep n) (R * A) (R * F + firstRowOnes n)
  let E := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 (-R) (1 : Matrix (Fin n) (Fin n) ℝ)
  have hE : E.det = 1 := by
    dsimp [E]
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp
  have hEM : E * M = Matrix.fromBlocks A (F - equalInterlacingStep n) 0 (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp [E, M]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul, neg_add_cancel]
    congr 1
    rw [Matrix.mul_sub]
    have hR := initialEqualDifference_step n
    change R * equalInterlacingStep n + firstRowOnes n = 1 at hR
    rw [← hR]
    abel
  have h := congrArg Matrix.det hEM
  rw [Matrix.det_mul, hE, one_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at h
  exact h

/-- The actual initial lower-level fibre for the equal-size convention. -/
def initialEqualFibre {n : ℕ} (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | equalInterlaces x y}

private def initialEqualInterval {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Set ℝ :=
  {u | u ≤ x i ∧ ∀ j : Fin n, j.val + 1 = i.val → x j ≤ u}

private theorem initialEqualFibre_eq_pi {n : ℕ} (x : Fin n → ℝ) :
    initialEqualFibre x = Set.pi Set.univ (initialEqualInterval x) := by
  ext y
  simp only [initialEqualFibre, equalInterlaces, Set.mem_ofPred_eq, Set.mem_pi,
    Set.mem_univ, forall_const, initialEqualInterval]
  constructor
  · intro h i
    exact ⟨h.1 i, fun j hij => h.2 j i hij⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i j hij => (h j).2 i hij⟩

private theorem initialEqualInterval_first {n : ℕ} (x : Fin (n + 1) → ℝ) :
    initialEqualInterval x 0 = Set.Iic (x 0) := by
  ext u
  simp only [initialEqualInterval, Set.mem_ofPred_eq, Set.mem_Iic]
  constructor
  · exact And.left
  · intro hu
    refine ⟨hu, ?_⟩
    intro j hj
    have := j.isLt
    simp only [Fin.val_zero] at hj
    omega

private theorem initialEqualInterval_middle {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) :
    initialEqualInterval x i.succ = Set.Icc (x i.castSucc) (x i.succ) := by
  ext u
  simp only [initialEqualInterval, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · intro h
    exact ⟨h.2 i.castSucc rfl, h.1⟩
  · intro h
    refine ⟨h.2, ?_⟩
    intro j hj
    have hji : j = i.castSucc := by
      apply Fin.ext
      change j.val = i.val
      change j.val + 1 = i.val + 1 at hj
      omega
    simpa [hji] using h.1

private theorem initialEqualInterval_integral {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x)
    (f G : ℝ → ℝ) (c : ℝ)
    (hleft : ∀ b, (∫ a in Set.Iic b, f a) = c - G b)
    (hmid : ∀ a b, a ≤ b → (∫ r in Set.Icc a b, f r) = G a - G b) (i : Fin n) :
    (∫ a in initialEqualInterval x i, f a) =
      (initialEqualDifference n * Matrix.of (fun i (_j : Unit) => G (x i))) i () +
        (if i.val = 0 then c else 0) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [initialEqualDifference_mul]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [initialEqualInterval_first, hleft]
      simp
      ring
    · rw [initialEqualInterval_middle, hmid _ _ (hx i.castSucc_lt_succ.le)]
      simp

private theorem equal_gaussianC_antisymm {v : ℝ≥0} (hv : v ≠ 0) (a u : ℝ) :
    gaussianC v a u = -gaussianC v u a := by
  rw [gaussianC_eq hv, gaussianC_eq hv, gaussianPDFReal_comm v u a]
  ring

private theorem equal_integrable_gaussianC_mean {v : ℝ≥0} (hv : v ≠ 0) (u : ℝ) :
    Integrable (fun a : ℝ => gaussianC v a u) volume := by
  apply ((integrable_gaussianC hv u).neg).congr
  exact Filter.Eventually.of_forall (fun a => (equal_gaussianC_antisymm hv a u).symm)

private theorem equal_C_mean_left {v : ℝ≥0} (hv : v ≠ 0) (u b : ℝ) :
    (∫ a in Set.Iic b, gaussianC v a u) = -gaussianPDFReal b v u := by
  simp_rw [equal_gaussianC_antisymm hv _ u]
  rw [integral_neg, integral_gaussianC_Iic hv u b, gaussianPDFReal_comm v u b]

private theorem equal_C_mean_middle {v : ℝ≥0} (hv : v ≠ 0) (u : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ r in Set.Icc a b, gaussianC v r u) = gaussianPDFReal a v u - gaussianPDFReal b v u := by
  simp_rw [equal_gaussianC_antisymm hv _ u]
  rw [integral_neg, integral_gaussianC_Icc hv u hab,
    gaussianPDFReal_comm v u b, gaussianPDFReal_comm v u a]
  ring

private theorem equal_D_mean_left {v : ℝ≥0} (hv : v ≠ 0) (z b : ℝ) :
    (∫ a in Set.Iic b, gaussianPDFReal a v z) = 1 - gaussianCDF v b z := by
  have heq : (fun a : ℝ => gaussianPDFReal a v z) = gaussianPDFReal z v := by
    funext a
    exact gaussianPDFReal_comm v a z
  rw [heq]
  have h := intervalIntegral.integral_Iic_add_Ioi
    (b := b) (μ := volume) (f := gaussianPDFReal z v)
    (integrable_gaussianPDFReal z v).integrableOn (integrable_gaussianPDFReal z v).integrableOn
  rw [integral_gaussianPDFReal_eq_one z hv, ← integral_Ici_eq_integral_Ioi,
    integral_gaussianPDFReal_Ici] at h
  linarith

private def initialEqualYFunction {n : ℕ} (v : ℝ≥0) (xp z : Fin n → ℝ) :
    Fin n → (Fin n ⊕ Fin n) → ℝ → ℝ := fun _i =>
  Sum.elim (fun j a => gaussianC v a (xp j)) (fun j a => gaussianPDFReal a v (z j))

private def initialEqualTopRows {n : ℕ} (v : ℝ≥0) (x xp z : Fin n → ℝ) :
    Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromCols (BlockFormula.A (fun a b => gaussianPDFReal a v b) x xp)
    (BlockFormula.BEqual (gaussianCDF v) (fun _ => 1) x z)

private theorem equalBlockDensity_eq_initialY {n : ℕ} (v : ℝ≥0) (x xp y z : Fin n → ℝ) :
    brownianEqualBlockDensity v x xp y z =
      (Matrix.fromRows (initialEqualTopRows v x xp z)
        (Matrix.of (fun i j => initialEqualYFunction v xp z i j (y i)))).det := by
  unfold brownianEqualBlockDensity BlockFormula.equalDensity
  congr 1
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromCols, Matrix.fromRows, initialEqualTopRows, initialEqualYFunction,
      BlockFormula.C, BlockFormula.D, gaussianC] <;> rfl

private theorem initialEqualYFunction_integrable {n : ℕ} (x xp z : Fin n → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (i : Fin n) (j : Fin n ⊕ Fin n) :
    Integrable (initialEqualYFunction v xp z i j)
      (volume.restrict (initialEqualInterval x i)) := by
  cases j with
  | inl j => exact (equal_integrable_gaussianC_mean hv (xp j)).restrict
  | inr j =>
    apply ((integrable_gaussianPDFReal (z j) v).restrict).congr
    exact Filter.Eventually.of_forall (fun a => gaussianPDFReal_comm v (z j) a)

/-- Actual integrability on the initial equal-size fibre, including its
unbounded first coordinate interval. -/
theorem integrableOn_brownianEqualBlockDensity_initialY {n : ℕ}
    (x xp z : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IntegrableOn (fun y => brownianEqualBlockDensity v x xp y z) (initialEqualFibre x) volume := by
  simp_rw [equalBlockDensity_eq_initialY]
  unfold IntegrableOn
  rw [initialEqualFibre_eq_pi, volume_pi, Measure.restrict_pi_pi]
  exact integrable_equal_fromRows_pi
    (fun i => volume.restrict (initialEqualInterval x i))
    (initialEqualYFunction v xp z) (initialEqualTopRows v x xp z)
    (initialEqualYFunction_integrable x xp z hv)

/-- Actual initial-Y integration of the literal equal-size signed Brownian
block formula. Terminal X and Y coordinates remain arbitrary. -/
theorem integral_brownianEqualBlockDensity_initialY {n : ℕ}
    (x xp z : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hx : StrictMono x) :
    (∫ y : Fin n → ℝ in initialEqualFibre x, brownianEqualBlockDensity v x xp y z) =
      determinantKernel (fun a b => gaussianPDFReal a v b) x xp := by
  simp_rw [equalBlockDensity_eq_initialY]
  rw [initialEqualFibre_eq_pi, volume_pi, Measure.restrict_pi_pi]
  rw [integral_equal_fromRows_pi
    (fun i => volume.restrict (initialEqualInterval x i))
    (initialEqualYFunction v xp z) (initialEqualTopRows v x xp z)
    (initialEqualYFunction_integrable x xp z hv)]
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => gaussianPDFReal (x i) v (xp j))
  let F : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => gaussianCDF v (x i) (z j))
  have htop : initialEqualTopRows v x xp z = Matrix.fromCols A (F - equalInterlacingStep n) := by
    ext i j
    cases j with
    | inl j => rfl
    | inr j =>
      change (1 : ℝ) * (gaussianCDF v (x i) (z j) - (if i.val < j.val then 1 else 0)) =
        gaussianCDF v (x i) (z j) - (if i.val < j.val then 1 else 0)
      ring
  have hbottom : Matrix.of (fun i j => ∫ a in initialEqualInterval x i,
      initialEqualYFunction v xp z i j a) =
      Matrix.fromCols (initialEqualDifference n * A)
        (initialEqualDifference n * F + firstRowOnes n) := by
    ext i j
    cases j with
    | inl j =>
      have h := initialEqualInterval_integral x hx.monotone (fun a => gaussianC v a (xp j))
        (fun a => gaussianPDFReal a v (xp j)) 0
        (fun b => by simpa using equal_C_mean_left hv (xp j) b)
        (fun a b hab => equal_C_mean_middle hv (xp j) hab) i
      change (∫ a in initialEqualInterval x i, gaussianC v a (xp j)) =
        (initialEqualDifference n * A) i j
      simpa only [Matrix.mul_apply, Matrix.of_apply, A, ite_self, add_zero] using h
    | inr j =>
      have h := initialEqualInterval_integral x hx.monotone (fun a => gaussianPDFReal a v (z j))
        (fun a => gaussianCDF v a (z j)) 1 (equal_D_mean_left hv (z j))
        (fun a b hab => integral_gaussianPDFReal_Icc (z j) hab) i
      change (∫ a in initialEqualInterval x i, gaussianPDFReal a v (z j)) =
        (initialEqualDifference n * F + firstRowOnes n) i j
      simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply, F, firstRowOnes] using h
  rw [htop, hbottom, Matrix.fromRows_fromCols_eq_fromBlocks]
  exact det_integrated_equal_initialY A F

end InterlacingDiffusions
