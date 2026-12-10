module

public import InterlacingDiffusions.Kernel.GaussianSemigroup
public import InterlacingDiffusions.Kernel.DensityComposition
public import InterlacingDiffusions.Analysis.GaussianCDF

/-! Deterministic integration prerequisites for the Brownian adjacent-level
intertwining. No reflected-process identification is included. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal

namespace InterlacingDiffusions

/-- Differences of interval-CDF columns, with the final cumulative column one. -/
def cdfIntervalMatrix {n : ℕ} (F : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (fun i =>
    let c : Fin (n + 1) → ℝ := Fin.snoc (F i) 1
    Fin.cons (c 0) (fun j : Fin n => c j.succ - c j.castSucc))

/-- CDF interval columns integrate to the determinant of consecutive row
differences. This identity is purely finite algebra and includes size zero. -/
theorem det_cdfIntervalMatrix {n : ℕ} (F : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    (cdfIntervalMatrix F).det =
      (Matrix.of (fun i j : Fin n => F i.castSucc j - F i.succ j)).det := by
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of (fun i => Fin.snoc (F i) 1)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of (Fin.cons (C 0) (fun i j => C i.succ j - C i.castSucc j))
  have hCD : C.det = (cdfIntervalMatrix F).det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1)
    · intro i
      simp [C, cdfIntervalMatrix]
    · intro i j
      simp [C, cdfIntervalMatrix]
  have hCB : C.det = B.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
    · intro j
      simp [B]
    · intro i j
      simp [B]
  rw [← hCD, hCB, Matrix.det_succ_column B (Fin.last n), Fin.sum_univ_succ]
  simp [B, C]
  have hminor : B.submatrix Fin.succ Fin.castSucc =
      -(Matrix.of (fun i j : Fin n => F i.castSucc j - F i.succ j)) := by
    ext i j
    simp [B, C]
  change (-1 : ℝ) ^ n * (B.submatrix Fin.succ Fin.castSucc).det = _
  rw [hminor, Matrix.det_neg]
  simp only [Fintype.card_fin]
  rw [← mul_assoc, ← pow_add, show n + n = 2 * n by omega, pow_mul]
  simp

private theorem integral_det_columns_pi {k : ℕ} (μ : Fin k → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (f : Fin k → Fin k → ℝ → ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ j)) :
    (∫ y : Fin k → ℝ, (Matrix.of (fun i j => f i j (y j))).det ∂Measure.pi μ) =
      (Matrix.of (fun i j => ∫ u, f i j u ∂μ j)).det := by
  have ht (y : Fin k → ℝ) : (Matrix.of (fun i j => f i j (y j))).det =
      (Matrix.of (fun i j => f j i (y i))).det := by
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [ht]
  rw [integral_det_rows_pi μ (fun j i => f i j) (fun j i => hf i j)]
  rw [← Matrix.det_transpose]
  rfl

private theorem integrable_det_columns_pi {k : ℕ} (μ : Fin k → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (f : Fin k → Fin k → ℝ → ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ j)) :
    Integrable (fun y : Fin k → ℝ => (Matrix.of (fun i j => f i j (y j))).det) (Measure.pi μ) := by
  have ht (y : Fin k → ℝ) : (Matrix.of (fun i j => f i j (y j))).det =
      (Matrix.of (fun i j => f j i (y i))).det := by
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [ht]
  exact integrable_det_rows_pi μ (fun j i => f i j) (fun j i => hf i j)

/-- The fibre of the interlacing relation with the smaller configuration fixed. -/
def inverseFibre {n : ℕ} (z : Fin n → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {xp | unequalInterlaces xp z}

/-- One independent coordinate interval in the inverse interlacing fibre. -/
def inverseFibreInterval {n : ℕ} (z : Fin n → ℝ) (j : Fin (n + 1)) : Set ℝ :=
  {u | (∀ i : Fin n, i.succ = j → z i ≤ u) ∧
    (∀ i : Fin n, i.castSucc = j → u ≤ z i)}

theorem inverseFibre_eq_pi {n : ℕ} (z : Fin n → ℝ) :
    inverseFibre z = Set.pi Set.univ (inverseFibreInterval z) := by
  ext xp
  simp only [inverseFibre, Set.mem_ofPred_eq, unequalInterlaces, lower, upper,
    Set.mem_pi, Set.mem_univ, forall_const, inverseFibreInterval]
  constructor
  · intro h j
    constructor
    · intro i hij
      subst j
      exact (h i).2
    · intro i hij
      subst j
      exact (h i).1
  · intro h i
    exact ⟨(h i.castSucc).2 i rfl, (h i.succ).1 i rfl⟩

theorem measurableSet_inverseFibreInterval {n : ℕ} (z : Fin n → ℝ) (j : Fin (n + 1)) :
    MeasurableSet (inverseFibreInterval z j) := by
  have heq : inverseFibreInterval z j =
      (⋂ i : Fin n, ⋂ _h : i.succ = j, Set.Ici (z i)) ∩
        (⋂ i : Fin n, ⋂ _h : i.castSucc = j, Set.Iic (z i)) := by
    ext u
    simp [inverseFibreInterval]
  rw [heq]
  exact (MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => measurableSet_Ici))).inter
    (MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ => measurableSet_Iic)))

theorem measurableSet_inverseFibre {n : ℕ} (z : Fin n → ℝ) : MeasurableSet (inverseFibre z) := by
  rw [inverseFibre_eq_pi]
  exact MeasurableSet.pi (Set.to_countable _) (fun j _ => measurableSet_inverseFibreInterval z j)

theorem inverseFibreInterval_zero (z : Fin 0 → ℝ) (j : Fin 1) :
    inverseFibreInterval z j = Set.univ := by
  ext u
  simp [inverseFibreInterval]

theorem inverseFibreInterval_first {n : ℕ} (z : Fin (n + 1) → ℝ) :
    inverseFibreInterval z 0 = Set.Iic (z 0) := by
  ext u
  simp only [inverseFibreInterval, Set.mem_ofPred_eq, Set.mem_Iic]
  constructor
  · intro h
    exact h.2 0 rfl
  · intro hu
    constructor
    · intro i hi
      exact False.elim (Fin.succ_ne_zero i hi)
    · intro i hi
      have hi0 : i = 0 := by
        apply Fin.ext
        have hval := congrArg Fin.val hi
        simpa using hval
      simpa [hi0] using hu

theorem inverseFibreInterval_last {n : ℕ} (z : Fin (n + 1) → ℝ) :
    inverseFibreInterval z (Fin.last (n + 1)) = Set.Ici (z (Fin.last n)) := by
  ext u
  simp only [inverseFibreInterval, Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · intro h
    exact h.1 (Fin.last n) rfl
  · intro hu
    constructor
    · intro i hi
      have hilast : i = Fin.last n := by
        apply Fin.ext
        have := congrArg Fin.val hi
        simpa using this
      simpa [hilast] using hu
    · intro i hi
      have := congrArg Fin.val hi
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega

theorem inverseFibreInterval_middle {n : ℕ} (z : Fin (n + 1) → ℝ) (k : Fin n) :
    inverseFibreInterval z k.succ.castSucc = Set.Icc (z k.castSucc) (z k.succ) := by
  ext u
  simp only [inverseFibreInterval, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · intro h
    exact ⟨h.1 k.castSucc (by apply Fin.ext; rfl), h.2 k.succ rfl⟩
  · intro hu
    constructor
    · intro i hi
      have hik : i = k.castSucc := by
        apply Fin.ext
        have := congrArg Fin.val hi
        simpa using this
      simpa [hik] using hu.1
    · intro i hi
      have hik : i = k.succ := by
        apply Fin.castSucc_injective
        exact hi
      simpa [hik] using hu.2

private theorem gaussian_determinant_symm {n : ℕ} (x y : Fin n → ℝ) (v : ℝ≥0) :
    determinantKernel (fun a b => gaussianPDFReal a v b) x y =
      determinantKernel (fun a b => gaussianPDFReal a v b) y x := by
  unfold determinantKernel
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  exact gaussianPDFReal_comm v (x j) (y i)

theorem integrableOn_gaussian_fibre {n : ℕ} (x : Fin (n + 1) → ℝ) (z : Fin n → ℝ) (v : ℝ≥0) :
    IntegrableOn (fun y : Fin n → ℝ =>
      determinantKernel (fun a b => gaussianPDFReal a v b) y z) (fibre x) volume := by
  simp_rw [gaussian_determinant_symm _ z v]
  exact (integrable_gaussian_determinant z v).integrableOn

theorem integrableOn_gaussian_inverseFibre {n : ℕ}
    (x : Fin (n + 1) → ℝ) (z : Fin n → ℝ) (v : ℝ≥0) :
    IntegrableOn (fun xp : Fin (n + 1) → ℝ =>
      determinantKernel (fun a b => gaussianPDFReal a v b) x xp) (inverseFibre z) volume :=
  (integrable_gaussian_determinant x v).integrableOn

theorem integral_gaussian_fibre_eq_det {n : ℕ}
    (x : Fin (n + 1) → ℝ) (z : Fin n → ℝ) (v : ℝ≥0) :
    (∫ y : Fin n → ℝ in fibre x,
      determinantKernel (fun a b => gaussianPDFReal a v b) y z) =
      (Matrix.of (fun i j : Fin n =>
        ∫ u in Set.Icc (lower x i) (upper x i), gaussianPDFReal u v (z j))).det := by
  unfold fibre
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  apply integral_det_rows_pi (fun i : Fin n => volume.restrict (Set.Icc (lower x i) (upper x i)))
    (fun _i j u => gaussianPDFReal u v (z j))
  intro i j
  have h := (integrable_gaussianPDFReal (z j) v).restrict
    (s := Set.Icc (lower x i) (upper x i))
  exact h.congr (Filter.Eventually.of_forall (fun u => gaussianPDFReal_comm v (z j) u))

theorem integral_gaussian_inverseFibre_eq_det {n : ℕ}
    (x : Fin (n + 1) → ℝ) (z : Fin n → ℝ) (v : ℝ≥0) :
    (∫ xp : Fin (n + 1) → ℝ in inverseFibre z,
      determinantKernel (fun a b => gaussianPDFReal a v b) x xp) =
      (Matrix.of (fun i j : Fin (n + 1) =>
        ∫ u in inverseFibreInterval z j, gaussianPDFReal (x i) v u)).det := by
  rw [inverseFibre_eq_pi, volume_pi, Measure.restrict_pi_pi]
  exact integral_det_columns_pi (fun j : Fin (n + 1) =>
    volume.restrict (inverseFibreInterval z j))
    (fun i _j u => gaussianPDFReal (x i) v u)
    (fun i _j => (integrable_gaussianPDFReal (x i) v).restrict)

private theorem gaussian_inverseFibre_cdf_entry {n : ℕ}
    (x : Fin (n + 1) → ℝ) (z : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hz : Monotone z) (i j : Fin (n + 1)) :
    (∫ u in inverseFibreInterval z j, gaussianPDFReal (x i) v u) =
      cdfIntervalMatrix (Matrix.of (fun i j => gaussianCDF v (x i) (z j))) i j := by
  cases n with
  | zero =>
    have hj : j = 0 := by apply Fin.ext; have := j.isLt; omega
    subst j
    rw [inverseFibreInterval_zero]
    simp [cdfIntervalMatrix, integral_gaussianPDFReal_eq_one _ hv]
    rw [show (0 : Fin (0 + 1)) = Fin.last 0 by rfl, Fin.snoc_last]
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [inverseFibreInterval_first, integral_gaussianPDFReal_Iic]
      simp [cdfIntervalMatrix]
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [show (Fin.last n).succ = Fin.last (n + 1) by rfl,
          inverseFibreInterval_last, integral_gaussianPDFReal_right_tail hv]
        simp [cdfIntervalMatrix]
      · rw [show k.castSucc.succ = k.succ.castSucc by apply Fin.ext; rfl,
          inverseFibreInterval_middle,
          integral_gaussianPDFReal_Icc_fixed (x i) (hz k.castSucc_lt_succ.le)]
        simp [cdfIntervalMatrix]
        rw [show k.castSucc.succ = k.succ.castSucc by apply Fin.ext; rfl, Fin.snoc_castSucc]
        rfl

/-- The actual raw Brownian interlacing projection identity, before the
Vandermonde h-transform and factorial normalization. -/
theorem integral_gaussian_interlacing {n : ℕ}
    (x : Fin (n + 1) → ℝ) (z : Fin n → ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (hx : StrictMono x) (hz : StrictMono z) :
    (∫ y : Fin n → ℝ in fibre x,
      determinantKernel (fun a b => gaussianPDFReal a v b) y z) =
      ∫ xp : Fin (n + 1) → ℝ in inverseFibre z,
        determinantKernel (fun a b => gaussianPDFReal a v b) x xp := by
  rw [integral_gaussian_fibre_eq_det, integral_gaussian_inverseFibre_eq_det]
  have hleft : Matrix.of (fun i j : Fin n =>
      ∫ u in Set.Icc (lower x i) (upper x i), gaussianPDFReal u v (z j)) =
      Matrix.of (fun i j : Fin n => gaussianCDF v (x i.castSucc) (z j) -
        gaussianCDF v (x i.succ) (z j)) := by
    ext i j
    exact integral_gaussianPDFReal_Icc (z j) (lower_le_upper hx.monotone i)
  have hright : Matrix.of (fun i j : Fin (n + 1) =>
      ∫ u in inverseFibreInterval z j, gaussianPDFReal (x i) v u) =
      cdfIntervalMatrix (Matrix.of (fun i j => gaussianCDF v (x i) (z j))) := by
    ext i j
    exact gaussian_inverseFibre_cdf_entry x z hv hz.monotone i j
  rw [hleft, hright, det_cdfIntervalMatrix]
  rfl

end InterlacingDiffusions
