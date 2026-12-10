module

public import InterlacingDiffusions.BrownianSupport
public import InterlacingDiffusions.Analysis.IidVandermonde

/-! Positivity of the exponential determinant from integration over interlacing boxes. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace InterlacingDiffusions

def exponentialDet {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (Matrix.of (fun i j => Real.exp (x i * y j))).det

theorem continuous_exponentialDet_left {n : ℕ} (y : Fin n → ℝ) :
    Continuous (fun x => exponentialDet x y) := by
  unfold exponentialDet
  apply Continuous.matrix_det
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun x : Fin n → ℝ => Real.exp (x i * y j))
  fun_prop

theorem integrableOn_exponentialDet_fibre {n : ℕ}
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    IntegrableOn (fun z => exponentialDet z y) (fibre x) volume :=
  (continuous_exponentialDet_left y).continuousOn.integrableOn_compact isCompact_Icc

theorem integral_exponentialDet_fibre {n : ℕ}
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    (∫ z in fibre x, exponentialDet z y) =
      (Matrix.of (fun i j =>
        ∫ t in Set.Icc (lower x i) (upper x i), Real.exp (t * y j))).det := by
  unfold fibre exponentialDet
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integral_det_rows_pi _ (fun _ j t => Real.exp (t * y j))
    (fun i j => (Real.continuous_exp.comp
      (continuous_id.mul_const (y j))).continuousOn.integrableOn_compact isCompact_Icc)

private theorem det_firstColumn_one_consecutive {n : ℕ}
    (f : Fin n → ℝ → ℝ) (x : Fin (n + 1) → ℝ) :
    (Matrix.of (fun i => Fin.cons 1 (fun j => f j (x i)))).det =
      (Matrix.of (fun i j : Fin n => f j (x i.succ) - f j (x i.castSucc))).det := by
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of (fun i => Fin.cons 1 (fun j => f j (x i)))
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Fin.cons (N 0) (fun i j => N i.succ j - N i.castSucc j)
  have hdet : N.det = D.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
    · intro j
      simp [D]
    · intro i j
      simp [D]
  change N.det = _
  rw [hdet, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [D, N]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- Dimension reduction by integrating the exponential determinant on the actual box.
No ordering assumption on the exponent parameters is needed for this identity. -/
theorem exponentialDet_recurrence {n : ℕ} (x y : Fin (n + 1) → ℝ)
    (hx : ∀ i, lower x i ≤ upper x i) :
    exponentialDet x y =
      (∏ i : Fin (n + 1), Real.exp (x i * y 0)) *
      (∏ j : Fin n, (y j.succ - y 0)) *
        ∫ z in fibre x, exponentialDet z (fun j => y j.succ - y 0) := by
  let d : Fin n → ℝ := fun j => y j.succ - y 0
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of (fun i => Fin.cons 1 (fun j => Real.exp (x i * d j)))
  have hfactor : Matrix.of (fun i j => Real.exp (x i * y j)) =
      Matrix.of (fun i j => Real.exp (x i * y 0) * N i j) := by
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [N]
    · simp only [N, Matrix.of_apply, Fin.cons_succ]
      rw [← Real.exp_add]
      congr 1
      dsimp [d]
      ring
  have hint (i j : Fin n) :
      Real.exp (x i.succ * d j) - Real.exp (x i.castSucc * d j) =
        d j * ∫ t in Set.Icc (lower x i) (upper x i), Real.exp (t * d j) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hx i),
      intervalIntegral.mul_integral_comp_mul_right, integral_exp]
    rfl
  change (Matrix.of (fun i j => Real.exp (x i * y j))).det = _
  rw [hfactor, Matrix.det_mul_column]
  change (∏ i, Real.exp (x i * y 0)) *
    (Matrix.of (fun i => Fin.cons 1 (fun j => Real.exp (x i * d j)))).det = _
  rw [det_firstColumn_one_consecutive (fun j t => Real.exp (t * d j)) x]
  simp_rw [hint]
  have hscale := Matrix.det_mul_row d (Matrix.of (fun i j =>
    ∫ t in Set.Icc (lower x i) (upper x i), Real.exp (t * d j)))
  simp only [Matrix.of_apply] at hscale
  rw [hscale, ← integral_exponentialDet_fibre]
  dsimp only [d]
  ring

theorem volume_fibre_pos {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x) :
    0 < volume (fibre x) := by
  rw [fibre, Real.volume_Icc_pi]
  apply CanonicallyOrderedAdd.prod_pos.mpr
  intro i _
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hx i.castSucc_lt_succ))

theorem ae_mem_strictFibre_restrict_volume {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ∀ᵐ z ∂volume.restrict (fibre x), z ∈ strictFibre x := by
  rw [Measure.restrict_congr_set (strictFibre_ae_eq_fibre x).symm]
  exact ae_restrict_mem (measurableSet_strictFibre x)

/-- The exponential kernel has strictly positive ordered minors. -/
theorem exponentialDet_pos {n : ℕ} (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) : 0 < exponentialDet x y := by
  induction n with
  | zero => simp [exponentialDet]
  | succ n ih =>
    let d : Fin n → ℝ := fun j => y j.succ - y 0
    have hd : StrictMono d := by
      intro i j hij
      exact sub_lt_sub_right (hy (by simpa using hij)) _
    have hdpos (j : Fin n) : 0 < d j := by
      apply sub_pos.mpr
      exact hy (Fin.succ_pos j)
    have hpos : ∀ᵐ z ∂volume.restrict (fibre x), 0 < exponentialDet z d := by
      filter_upwards [ae_mem_strictFibre_restrict_volume x] with z hz
      exact ih z d (strictMono_of_mem_strictFibre hx.monotone hz) hd
    have hintpos : 0 < ∫ z in fibre x, exponentialDet z d := by
      apply (integral_pos_iff_support_of_nonneg_ae
        (hpos.mono fun _ hz => hz.le) (integrableOn_exponentialDet_fibre x d)).mpr
      have hsupp : Function.support (fun z => exponentialDet z d) =ᵐ[
          volume.restrict (fibre x)] Set.univ := by
        filter_upwards [hpos] with z hz
        simp [Function.mem_support, ne_of_gt hz]
      rw [measure_congr hsupp, Measure.restrict_apply_univ]
      exact volume_fibre_pos hx
    rw [exponentialDet_recurrence x y (lower_le_upper hx.monotone)]
    exact mul_pos (mul_pos (Finset.prod_pos fun _ _ => Real.exp_pos _)
      (Finset.prod_pos fun j _ => hdpos j)) hintpos

theorem exponentialDet_comm {n : ℕ} (x y : Fin n → ℝ) :
    exponentialDet x y = exponentialDet y x := by
  unfold exponentialDet
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [mul_comm]

theorem exponentialDet_eq_zero_of_not_injective_left {n : ℕ} (x y : Fin n → ℝ)
    (hx : ¬Function.Injective x) : exponentialDet x y = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hx
  apply Matrix.det_zero_of_row_eq hne
  funext k
  simp [hij]

theorem exponentialDet_eq_zero_of_not_injective_right {n : ℕ} (x y : Fin n → ℝ)
    (hy : ¬Function.Injective y) : exponentialDet x y = 0 := by
  rw [exponentialDet_comm]
  exact exponentialDet_eq_zero_of_not_injective_left y x hy

/-- Weakly ordered arguments give a nonnegative exponential determinant. -/
theorem exponentialDet_nonneg {n : ℕ} (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y) : 0 ≤ exponentialDet x y := by
  by_cases hxi : Function.Injective x
  · by_cases hyi : Function.Injective y
    · exact (exponentialDet_pos x y (hx.strictMono_of_injective hxi)
        (hy.strictMono_of_injective hyi)).le
    · rw [exponentialDet_eq_zero_of_not_injective_right x y hyi]
  · rw [exponentialDet_eq_zero_of_not_injective_left x y hxi]

theorem exponentialDet_pos_iff_strictMono {n : ℕ} (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y) :
    0 < exponentialDet x y ↔ StrictMono x ∧ StrictMono y := by
  constructor
  · intro hpos
    constructor
    · apply hx.strictMono_of_injective
      by_contra hxi
      rw [exponentialDet_eq_zero_of_not_injective_left x y hxi] at hpos
      exact (lt_irrefl 0) hpos
    · apply hy.strictMono_of_injective
      by_contra hyi
      rw [exponentialDet_eq_zero_of_not_injective_right x y hyi] at hpos
      exact (lt_irrefl 0) hpos
  · rintro ⟨hxs, hys⟩
    exact exponentialDet_pos x y hxs hys

end InterlacingDiffusions
