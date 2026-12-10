module

public import InterlacingDiffusions.Analysis.BrownianBlockProjection

/-! Actual signed equal-size Brownian block projection, Proposition 2.14
of arXiv:1607.07182v3. No positivity or stochastic-law assertion is included. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal

namespace InterlacingDiffusions

def suffixTransition (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => (if i = j then 1 else 0) - (if i.val = j.val + 1 then 1 else 0))

private theorem det_suffixTransition (n : ℕ) : (suffixTransition n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro i hi
    simp [suffixTransition]
  · intro i j hij
    change i < j at hij
    have hne : i ≠ j := hij.ne
    have hshift : i.val ≠ j.val + 1 := by have h := hij; change i.val < j.val at h; omega
    simp [suffixTransition, hne, hshift]

private theorem mul_suffixTransition {α : Type*} {n : ℕ}
    (A : Matrix α (Fin (n + 1)) ℝ) (i : α) (j : Fin (n + 1)) :
    (A * suffixTransition (n + 1)) i j =
      (Fin.snoc (fun k : Fin n => A i k.castSucc - A i k.succ) (A i (Fin.last n)) :
        Fin (n + 1) → ℝ) j := by
  simp only [Matrix.mul_apply, suffixTransition, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  have hfirst : (∑ k : Fin (n + 1), A i k * (if k = j then 1 else 0)) = A i j := by simp
  rw [hfirst]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have hz : ∀ k : Fin (n + 1), k.val ≠ (Fin.last n).val + 1 := by
      intro k
      have := k.isLt
      simp only [Fin.val_last]
      omega
    have hzero : (∑ k : Fin (n + 1), A i k *
        (if k.val = (Fin.last n).val + 1 then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [ite_eq_right (hz k), mul_zero]
    rw [hzero]
    simp
  · have heq : (∑ k : Fin (n + 1), A i k * (if k.val = j.castSucc.val + 1 then 1 else 0)) =
        A i j.succ := by
      rw [Finset.sum_eq_single j.succ]
      · simp
      · intro k hk hkj
        have hne : k.val ≠ j.castSucc.val + 1 := by
          intro h
          apply hkj
          apply Fin.ext
          exact h
        rw [ite_eq_right hne, mul_zero]
      · simp
    rw [heq]
    simp

/-- Literal strict indicator from the equal-size B block. -/
def equalInterlacingStep (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => if i.val < j.val then 1 else 0)

private def equalLowerUnit (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => 1 - (if i.val < j.val then 1 else 0))

private theorem det_equalLowerUnit (n : ℕ) : (equalLowerUnit n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [equalLowerUnit]
  · intro i j hij
    change i.val < j.val at hij
    simp only [equalLowerUnit, Matrix.of_apply, ite_eq_left hij, sub_self]

/-- Cumulative-column algebra for the equal-size signed Brownian block. -/
theorem det_integrated_brownian_equal_block {n : ℕ}
    (F D : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks
      ((Matrix.of (fun _i _j : Fin n => (1 : ℝ)) - F) * suffixTransition n)
      (F - equalInterlacingStep n) ((-D) * suffixTransition n) D).det = D.det := by
  let A := Matrix.of (fun _i _j : Fin n => (1 : ℝ)) - F
  let B := F - equalInterlacingStep n
  let M := Matrix.fromBlocks A B (-D) D
  have hdif : (Matrix.fromBlocks (A * suffixTransition n) B ((-D) * suffixTransition n) D).det = M.det := by
    have hm : M * Matrix.fromBlocks (suffixTransition n) 0 0 (1 : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.fromBlocks (A * suffixTransition n) B ((-D) * suffixTransition n) D := by
      simp [M, Matrix.fromBlocks_multiply]
    rw [← hm, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, det_suffixTransition]
    simp
  rw [hdif]
  let E := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0
    (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
  have hE : E.det = 1 := by
    dsimp [E]
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp
  have hME : M * E = Matrix.fromBlocks (equalLowerUnit n) B 0 D := by
    dsimp [M, E]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, neg_add_cancel]
    congr 1
    ext i j
    simp [A, B, equalLowerUnit, equalInterlacingStep]
  have h := congrArg Matrix.det hME
  rw [Matrix.det_mul, hE, mul_one, Matrix.det_fromBlocks_zero₂₁, det_equalLowerUnit, one_mul] at h
  exact h

/-- The actual terminal upper-coordinate fibre in the equal-size convention. -/
def equalInverseFibre {n : ℕ} (z : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {xp | equalInterlaces xp z}

def equalInverseFibreInterval {n : ℕ} (z : Fin n → ℝ) (j : Fin n) : Set ℝ :=
  {u | z j ≤ u ∧ ∀ k : Fin n, j.val + 1 = k.val → u ≤ z k}

theorem equalInverseFibre_eq_pi {n : ℕ} (z : Fin n → ℝ) :
    equalInverseFibre z = Set.pi Set.univ (equalInverseFibreInterval z) := by
  ext xp
  simp only [equalInverseFibre, equalInterlaces, Set.mem_ofPred_eq, Set.mem_pi,
    Set.mem_univ, forall_const, equalInverseFibreInterval]
  constructor
  · intro h j
    exact ⟨h.1 j, h.2 j⟩
  · intro h
    exact ⟨fun j => (h j).1, fun j => (h j).2⟩

theorem measurableSet_equalInverseFibreInterval {n : ℕ} (z : Fin n → ℝ) (j : Fin n) :
    MeasurableSet (equalInverseFibreInterval z j) := by
  have heq : equalInverseFibreInterval z j = Set.Ici (z j) ∩
      (⋂ k : Fin n, ⋂ _h : j.val + 1 = k.val, Set.Iic (z k)) := by
    ext u
    simp [equalInverseFibreInterval]
  rw [heq]
  exact measurableSet_Ici.inter
    (MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ => measurableSet_Iic)))

theorem measurableSet_equalInverseFibre {n : ℕ} (z : Fin n → ℝ) :
    MeasurableSet (equalInverseFibre z) := by
  rw [equalInverseFibre_eq_pi]
  exact MeasurableSet.pi (Set.to_countable _) (fun j _ => measurableSet_equalInverseFibreInterval z j)

private theorem equalInverseFibreInterval_last {n : ℕ} (z : Fin (n + 1) → ℝ) :
    equalInverseFibreInterval z (Fin.last n) = Set.Ici (z (Fin.last n)) := by
  ext u
  simp only [equalInverseFibreInterval, Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · exact And.left
  · intro hu
    refine ⟨hu, ?_⟩
    intro k hk
    have := k.isLt
    simp only [Fin.val_last] at hk
    omega

private theorem equalInverseFibreInterval_middle {n : ℕ} (z : Fin (n + 1) → ℝ) (j : Fin n) :
    equalInverseFibreInterval z j.castSucc = Set.Icc (z j.castSucc) (z j.succ) := by
  ext u
  simp only [equalInverseFibreInterval, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · intro h
    exact ⟨h.1, h.2 j.succ rfl⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro k hk
    have hkj : k = j.succ := by apply Fin.ext; exact hk.symm
    simpa [hkj] using h.2

private theorem equal_inverse_interval_integral {n : ℕ} (z : Fin n → ℝ) (hz : Monotone z)
    (f G : ℝ → ℝ) (c : ℝ)
    (hright : ∀ a, (∫ u in Set.Ici a, f u) = c - G a)
    (hmid : ∀ a b, a ≤ b → (∫ u in Set.Icc a b, f u) = G b - G a)
    (j : Fin n) :
    (∫ u in equalInverseFibreInterval z j, f u) =
      ((Matrix.of (fun _i : Unit => fun k => c - G (z k))) * suffixTransition n) () j := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [mul_suffixTransition]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [equalInverseFibreInterval_last, hright]
      simp
    · rw [equalInverseFibreInterval_middle, hmid _ _ (hz k.castSucc_lt_succ.le)]
      simp only [Fin.snoc_castSucc, Matrix.of_apply]
      ring

/-- Literal Brownian specialization of the signed equal-size formula (18). -/
def brownianEqualBlockDensity {n : ℕ} (v : ℝ≥0) (x xp y z : Fin n → ℝ) : ℝ :=
  BlockFormula.equalDensity (fun a b => gaussianPDFReal a v b) (gaussianCDF v)
    (fun a b => gaussianPDFReal a v b) (fun _ => 1) x xp y z

private def equalBlockColumnFunction {n : ℕ} (v : ℝ≥0) (x y : Fin n → ℝ) :
    (Fin n ⊕ Fin n) → Fin n → ℝ → ℝ :=
  Sum.elim (fun i _j u => gaussianPDFReal (x i) v u) (fun i _j u => gaussianC v (y i) u)

private def equalBlockTerminalColumns {n : ℕ} (v : ℝ≥0) (x y z : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.fromRows (BlockFormula.BEqual (gaussianCDF v) (fun _ => 1) x z)
    (BlockFormula.D (fun a b => gaussianPDFReal a v b) y z)

private theorem brownianEqualBlockDensity_eq_partial {n : ℕ} (v : ℝ≥0)
    (x xp y z : Fin n → ℝ) :
    brownianEqualBlockDensity v x xp y z =
      (Matrix.fromCols (Matrix.of (fun i j => equalBlockColumnFunction v x y i j (xp j)))
        (equalBlockTerminalColumns v x y z)).det := by
  unfold brownianEqualBlockDensity BlockFormula.equalDensity
  congr 1
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromCols, Matrix.fromRows, equalBlockColumnFunction, equalBlockTerminalColumns,
      BlockFormula.A, BlockFormula.C, gaussianC] <;> rfl

/-- Actual integrability on the equal-size inverse fibre. -/
theorem integrableOn_brownianEqualBlockDensity {n : ℕ}
    (x y z : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IntegrableOn (fun xp => brownianEqualBlockDensity v x xp y z) (equalInverseFibre z) volume := by
  simp_rw [brownianEqualBlockDensity_eq_partial]
  unfold IntegrableOn
  rw [equalInverseFibre_eq_pi, volume_pi, Measure.restrict_pi_pi]
  apply integrable_det_fromCols_pi
  intro i j
  cases i with
  | inl i => exact (integrable_gaussianPDFReal (x i) v).restrict
  | inr i => exact (integrable_gaussianC hv (y i)).restrict

/-- The actual signed Brownian equal-size block projects onto the lower
Gaussian determinant. This analytic statement asserts no transition-law positivity. -/
theorem integral_brownianEqualBlockDensity {n : ℕ}
    (x y z : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hz : StrictMono z) :
    (∫ xp : Fin n → ℝ in equalInverseFibre z, brownianEqualBlockDensity v x xp y z) =
      determinantKernel (fun a b => gaussianPDFReal a v b) y z := by
  simp_rw [brownianEqualBlockDensity_eq_partial]
  rw [equalInverseFibre_eq_pi, volume_pi, Measure.restrict_pi_pi]
  have hf (i : Fin n ⊕ Fin n) (j : Fin n) : Integrable (equalBlockColumnFunction v x y i j)
      (volume.restrict (equalInverseFibreInterval z j)) := by
    cases i with
    | inl i => exact (integrable_gaussianPDFReal (x i) v).restrict
    | inr i => exact (integrable_gaussianC hv (y i)).restrict
  rw [integral_det_fromCols_pi
    (fun j => volume.restrict (equalInverseFibreInterval z j))
    (equalBlockColumnFunction v x y) (equalBlockTerminalColumns v x y z) hf]
  let F : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => gaussianCDF v (x i) (z j))
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => gaussianPDFReal (y i) v (z j))
  have hleft : Matrix.of (fun i j => ∫ u in equalInverseFibreInterval z j,
      equalBlockColumnFunction v x y i j u) =
      Matrix.fromRows ((Matrix.of (fun _i _j : Fin n => (1 : ℝ)) - F) * suffixTransition n)
        ((-D) * suffixTransition n) := by
    ext i j
    cases i with
    | inl i =>
      exact equal_inverse_interval_integral z hz.monotone (gaussianPDFReal (x i) v)
        (gaussianCDF v (x i)) 1 (integral_gaussianPDFReal_right_tail hv (x i))
        (fun a b hab => integral_gaussianPDFReal_Icc_fixed (x i) hab) j
    | inr i =>
      have h := equal_inverse_interval_integral z hz.monotone (gaussianC v (y i))
        (gaussianPDFReal (y i) v) 0
        (fun a => by simpa using integral_gaussianC_Ici hv (y i) a)
        (fun a b hab => integral_gaussianC_Icc hv (y i) hab) j
      change (∫ u in equalInverseFibreInterval z j, gaussianC v (y i) u) = ((-D) * suffixTransition n) i j
      simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply, D, zero_sub] using h
  have hright : equalBlockTerminalColumns v x y z = Matrix.fromRows (F - equalInterlacingStep n) D := by
    ext i j
    cases i with
    | inl i =>
      change (1 : ℝ) * (gaussianCDF v (x i) (z j) - (if i.val < j.val then 1 else 0)) =
        gaussianCDF v (x i) (z j) - (if i.val < j.val then 1 else 0)
      ring
    | inr i => rfl
  rw [hleft, hright, Matrix.fromCols_fromRows_eq_fromBlocks]
  exact det_integrated_brownian_equal_block F D

end InterlacingDiffusions
