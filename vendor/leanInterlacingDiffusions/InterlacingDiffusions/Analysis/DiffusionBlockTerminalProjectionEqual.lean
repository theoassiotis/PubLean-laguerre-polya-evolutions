module

public import InterlacingDiffusions.Analysis.DiffusionBlockTerminalProjection

/-! Terminal-X projection of formula(18), Proposition2.14 of
arXiv:1607.07182v3. Only right-tail/middle scalar data are required;
the original cumulative F may include a left absorbing atom. -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
namespace InterlacingDiffusions

private theorem terminal_equal_interval_last {n : ℕ} (z : Fin (n + 1) → ℝ) :
    equalInverseFibreInterval z (Fin.last n) = Ici (z (Fin.last n)) := by
  ext u
  simp only [equalInverseFibreInterval, Set.mem_ofPred_eq, mem_Ici]
  constructor
  · exact And.left
  · intro hu
    refine ⟨hu, ?_⟩
    intro k hk
    have := k.isLt
    simp only [Fin.val_last] at hk
    omega

private theorem terminal_equal_interval_middle {n : ℕ} (z : Fin (n + 1) → ℝ) (j : Fin n) :
    equalInverseFibreInterval z j.castSucc = Icc (z j.castSucc) (z j.succ) := by
  ext u
  simp only [equalInverseFibreInterval, Set.mem_ofPred_eq, mem_Icc]
  constructor
  · intro h
    exact ⟨h.1, h.2 j.succ rfl⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro k hk
    have hkj : k = j.succ := Fin.ext hk.symm
    simpa [hkj] using h.2

/-- Scalar equal-fibre integral for restricted interior measure. The proof
adapts the finite suffix calculation already used by BrownianEqualBlockProjection. -/
theorem DiffusionTerminalRightCDFData.equal_inverse_interval
    {I : Set ℝ} {f G : ℝ → ℝ} {c : ℝ}
    (h : DiffusionTerminalRightCDFData I f G c) {n : ℕ}
    (z : Fin n → ℝ) (hz : Monotone z) (hI : ∀ j, z j ∈ I) (j : Fin n) :
    (∫ u in equalInverseFibreInterval z j, f u ∂volume.restrict I) =
      ((Matrix.of (fun _i : Unit => fun k => c - G (z k))) * suffixTransition n) () j := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    simp only [Matrix.mul_apply, suffixTransition, Matrix.of_apply, mul_sub,
      Finset.sum_sub_distrib]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [terminal_equal_interval_last, h.right _ (hI _)]
      have hzero : (∑ k : Fin (n + 1),
          if k.val = (Fin.last n).val + 1 then c - G (z k) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hne : k.val ≠ (Fin.last n).val + 1 := by have := k.isLt; simp; omega
        rw [ite_eq_right hne]
      rw [hzero, sub_zero]
    · rw [terminal_equal_interval_middle, h.middle _ (hI _) _ (hI _) (hz k.castSucc_lt_succ.le)]
      have heq : (∑ l : Fin (n + 1),
          if l.val = k.castSucc.val + 1 then c - G (z l) else 0) = c - G (z k.succ) := by
        rw [Finset.sum_eq_single k.succ]
        · simp
        · intro l hl hlk
          have hne : l.val ≠ k.castSucc.val + 1 := fun he => hlk (Fin.ext he)
          rw [ite_eq_right hne]
        · simp
      rw [heq]
      ring

/-- Actual integrability on the equal inverse fibre for interior measure. -/
theorem integrableOn_diffusionEqualDensity_terminal {n : ℕ}
    (I : Set ℝ) (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x y z : Fin n → ℝ)
    (hp : ∀ i, Integrable (p (x i)) (volume.restrict I))
    (hC : ∀ i, Integrable (diffusionTerminalC p mhat (y i)) (volume.restrict I)) :
    IntegrableOn (fun xp => BlockFormula.equalDensity p F phat mhat x xp y z)
      (equalInverseFibre z) (Measure.pi (fun _ : Fin n => volume.restrict I)) := by
  simp_rw [BlockFormula.equalDensity_eq_diffusionBlockDensity]
  unfold IntegrableOn
  rw [equalInverseFibre_eq_pi, Measure.restrict_pi_pi]
  exact integrable_diffusionBlockDensity_terminal _ _ p F phat mhat x y z
    (fun i _ => (hp i).restrict) (fun i _ => (hC i).restrict)

set_option backward.isDefEq.respectTransparency false in
/-- The actual equal-size signed block projects onto the dual interior
determinant. No full interior mass-one assumption is imposed on p. -/
theorem integral_diffusionEqualDensity_terminal {n : ℕ}
    (I : Set ℝ) (p F phat : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (x y z : Fin n → ℝ) (hz : Monotone z) (hI : ∀ j, z j ∈ I)
    (hp : ∀ i, DiffusionTerminalRightCDFData I (p (x i)) (F (x i)) 1)
    (hC : ∀ i, DiffusionTerminalRightCDFData I (diffusionTerminalC p mhat (y i))
      (diffusionTerminalPrimitive F mhat (y i)) 0)
    (hm : ∀ i, mhat (y i) ≠ 0)
    (hderiv : ∀ i j, deriv (fun r => F r (z j)) (y i) = -phat (z j) (y i))
    (hsym : ∀ i j, phat (z j) (y i) * mhat (z j) = phat (y i) (z j) * mhat (y i)) :
    (∫ xp in equalInverseFibre z, BlockFormula.equalDensity p F phat mhat x xp y z
      ∂Measure.pi (fun _ : Fin n => volume.restrict I)) = determinantKernel phat y z := by
  simp_rw [BlockFormula.equalDensity_eq_diffusionBlockDensity]
  rw [equalInverseFibre_eq_pi, Measure.restrict_pi_pi]
  rw [integral_diffusionBlockDensity_terminal
    (fun j => (volume.restrict I).restrict (equalInverseFibreInterval z j))
    (fun i j => if i.val < j.val then 1 else 0) p F phat mhat x y z
    (fun i _ => (hp i).integrable.restrict) (fun i _ => (hC i).integrable.restrict)]
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => F (x i) (z j))
  let G : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun i j => diffusionTerminalPrimitive F mhat (y i) (z j))
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => mhat (z j) * G i j)
  have hW : W = BlockFormula.D phat y z := by
    ext i j
    exact diffusionTerminalPrimitive_speed F phat mhat (y i) (z j) (hm i) (hderiv i j) (hsym i j)
  have hleft : Matrix.of (fun i j => ∫ u in equalInverseFibreInterval z j,
      diffusionTerminalColumns p mhat x y i j u ∂volume.restrict I) =
      Matrix.fromRows ((Matrix.of (fun _i _j : Fin n => (1 : ℝ)) - U) * suffixTransition n)
        ((-G) * suffixTransition n) := by
    ext i j
    cases i with
    | inl i => exact (hp i).equal_inverse_interval z hz hI j
    | inr i =>
      have h := (hC i).equal_inverse_interval z hz hI j
      change (∫ u in equalInverseFibreInterval z j,
        diffusionTerminalC p mhat (y i) u ∂volume.restrict I) = ((-G) * suffixTransition n) i j
      simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply, G, zero_sub] using h
  have hright : diffusionTerminalFixedColumns
      (fun i j => if i.val < j.val then 1 else 0) F phat mhat x y z =
      Matrix.fromRows (Matrix.of (fun i j => mhat (z j) * (U i j - equalInterlacingStep n i j))) W := by
    rw [hW]
    rfl
  rw [hleft, hright, Matrix.fromCols_fromRows_eq_fromBlocks]
  rw [det_integrated_diffusion_equal_block U G (fun j => mhat (z j))]
  change W.det = _
  rw [hW]
  rfl

end InterlacingDiffusions
