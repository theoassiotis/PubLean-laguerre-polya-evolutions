import ISDE.Approximation.SplineRows
import ISDE.Approximation.WindowDeterminantReduction

/-! The rectangular integration step in Olshanski, arXiv:1302.7116v1,
Theorem 3.3, specialized to descending rows. -/

open Filter MeasureTheory
open scoped BigOperators

namespace ISDE.Approximation

private def lowerTailSet {k : ℕ} (y : Fin (k+1) → ℝ) : Fin (k+2) → Set ℝ :=
  Fin.cases Set.univ (fun i => Set.Iic (y i))

private theorem mem_lowerTailSet {k : ℕ} (y : Fin (k+1) → ℝ) (z : ℝ) (j : Fin (k+2)) :
    z ∈ lowerTailSet y j ↔ ∀ i : Fin (k+1), i.succ = j → z ≤ y i := by
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [lowerTailSet]
  · simp [lowerTailSet]

private theorem measurableSet_lowerTailSet {k : ℕ} (y : Fin (k+1) → ℝ) (j : Fin (k+2)) :
    MeasurableSet (lowerTailSet y j) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact MeasurableSet.univ
  · exact measurableSet_Iic

private theorem lowerTailSet_subset {k : ℕ} {y : Fin (k+1) → ℝ} (hy : Antitone y) (i : Fin (k+1)) :
    lowerTailSet y i.succ ⊆ lowerTailSet y i.castSucc := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Set.subset_univ _
  · change Set.Iic (y j.succ) ⊆ Set.Iic (y j.castSucc)
    exact Set.Iic_subset_Iic.mpr (hy Fin.castSucc_lt_succ.le)

private def interlacingColumn {k : ℕ} (y : Fin (k+1) → ℝ) : Fin (k+2) → Set ℝ :=
  Fin.lastCases (lowerTailSet y (Fin.last (k+1)))
    (fun i => lowerTailSet y i.castSucc \ lowerTailSet y i.succ)

private theorem mem_interlacingColumn {k : ℕ} (y : Fin (k+1) → ℝ) (z : ℝ) (j : Fin (k+2)) :
    z ∈ interlacingColumn y j ↔
      (∀ i : Fin (k+1), i.succ = j → z ≤ y i) ∧
      (∀ i : Fin (k+1), i.castSucc = j → y i < z) := by
  refine Fin.lastCases ?_ (fun l => ?_) j
  · simp [interlacingColumn, mem_lowerTailSet, Fin.castSucc_ne_last]
  · simp [interlacingColumn, mem_lowerTailSet, not_le]

private theorem interlacing_fiber_ae_eq_columns {k : ℕ} (y : Fin (k+1) → ℝ) :
    {x : Fin (k+2) → ℝ | ∀ i : Fin (k+1), x i.succ ≤ y i ∧ y i ≤ x i.castSucc}
      =ᵐ[(volume : Measure (Fin (k+2) → ℝ))]
    (Set.univ : Set (Fin (k+2))).pi (interlacingColumn y) := by
  have hae : ∀ᵐ x : Fin (k+2) → ℝ ∂volume, ∀ i : Fin (k+1), x i.castSucc ≠ y i := by
    apply Filter.eventually_all.mpr
    intro i
    rw [ae_iff, volume_pi]
    simpa only [Set.preimage, Set.mem_singleton_iff, Function.eval, not_not] using
      Measure.pi_eval_preimage_null (fun _ : Fin (k+2) => (volume : Measure ℝ))
        (i := i.castSucc) (measure_singleton (y i))
  filter_upwards [hae] with x hx
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, mem_interlacingColumn]
  apply propext
  constructor
  · intro h j
    exact ⟨fun i e => e ▸ (h i).1, fun i e => e ▸ lt_of_le_of_ne (h i).2 (hx i).symm⟩
  · intro h i
    exact ⟨(h i.succ).1 i rfl, ((h i.castSucc).2 i rfl).le⟩

private theorem integrable_splineWindow {b : ℕ → ℝ} {n i : ℕ} (hn : 0 < n)
    (hb : Set.InjOn b (Finset.Ico i (i+n+1) : Set ℕ)) :
    Integrable (splineWindow b n i 0) := by
  let s := Finset.Ico i (i+n+1)
  have hs : 2 ≤ s.card := by simp only [s, Nat.card_Ico]; omega
  simpa only [splineWindow, Nat.add_zero, iteratedDeriv_zero, s] using
    integrable_iteratedDeriv_explicitSpline s b 0 hb hs (Nat.zero_le _)

/-- Entrywise integrability also gives integrability of the full
coordinate-window determinant on the ambient product space. -/
theorem integrable_windowDeterminant {b : ℕ → ℝ} {n K : ℕ} (hn : 0 < n)
    (hb : Set.InjOn b (Set.Iio (n+K))) :
    Integrable (fun x : Fin K → ℝ =>
      (Matrix.of (fun (i j : Fin K) => splineWindow b n i.val 0 (x j))).det) := by
  have h (i : Fin K) : Integrable (splineWindow b n i.val 0) :=
    integrable_splineWindow hn (hb.mono fun l hl => by
      have hlt := (Finset.mem_Ico.mp hl).2
      have hi := i.isLt
      exact Set.mem_Iio.mpr (by omega))
  simp only [Matrix.det_apply', Matrix.of_apply]
  apply integrable_finsetSum
  intro σ _
  rw [volume_pi]
  exact (Integrable.fintype_prod (fun i => h (σ i))).const_mul _

/-- The integral of the high-rank window determinant on the box above
a lower row equals the lower-rank determinant times the exact row factors. -/
theorem integral_windowDeterminant_interlacing {b : ℕ → ℝ} {n k : ℕ} (hn : 0 < n)
    (hb : Set.InjOn b (Set.Iio (n+(k+2)))) {y : Fin (k+1) → ℝ} (hy : Antitone y) :
    (∫ x : Fin (k+2) → ℝ in {x | ∀ i : Fin (k+1), x i.succ ≤ y i ∧ y i ≤ x i.castSucc},
      (Matrix.of (fun (i j : Fin (k+2)) => splineWindow b n i.val 0 (x j))).det) =
      (∏ i : Fin (k+1), (b i.val - b (n+i.val+1)) / ((n : ℝ)+1)) *
        (Matrix.of (fun (i j : Fin (k+1)) => splineWindow b (n+1) i.val 0 (y j))).det := by
  let f (i : Fin (k+2)) := splineWindow b n i.val 0
  have hinj (i : Fin (k+2)) : Set.InjOn b (Finset.Ico i.val (i.val+n+1) : Set ℕ) :=
    hb.mono fun l hl => by
      have hlt := (Finset.mem_Ico.mp hl).2
      have hi := i.isLt
      exact Set.mem_Iio.mpr (by omega)
  have hf (i : Fin (k+2)) : Integrable (f i) := integrable_splineWindow hn (hinj i)
  let F : Matrix (Fin (k+2)) (Fin (k+2)) ℝ :=
    Matrix.of (fun i j => ∫ z in interlacingColumn y j, f i z)
  let G : Matrix (Fin (k+2)) (Fin (k+2)) ℝ :=
    Matrix.of (fun i j => ∫ z in lowerTailSet y j, f i z)
  have hF : (∫ x : Fin (k+2) → ℝ in {x | ∀ i : Fin (k+1), x i.succ ≤ y i ∧ y i ≤ x i.castSucc},
        (Matrix.of (fun (i j : Fin (k+2)) => f i (x j))).det) = F.det := by
    rw [Measure.restrict_congr_set (interlacing_fiber_ae_eq_columns y), volume_pi]
    exact integral_windowDeterminant_pi f (interlacingColumn y) (fun i j => (hf i).integrableOn)
  have hzero (i : Fin (k+2)) : G i 0 = 1 := by
    change (∫ z in Set.univ, f i z) = 1
    rw [Measure.restrict_univ]
    have hs : 2 ≤ (Finset.Ico i.val (i.val+n+1)).card := by simp only [Nat.card_Ico]; omega
    simpa only [f, splineWindow, Nat.add_zero] using
      integral_explicitSpline_eq_one _ b (hinj i) hs
  have hinterval (i : Fin (k+2)) (j : Fin (k+1)) : F i j.castSucc = G i j.castSucc - G i j.succ := by
    simp only [F, G, Matrix.of_apply, interlacingColumn, Fin.lastCases_castSucc]
    exact setIntegral_sdiff (measurableSet_lowerTailSet y _) (hf i).integrableOn
      (lowerTailSet_subset hy j)
  have hlast (i : Fin (k+2)) : F i (Fin.last (k+1)) = G i (Fin.last (k+1)) := by
    simp [F, G, interlacingColumn]
  rw [hF, det_windowIntervals_eq_adjacentTails F G hzero hinterval hlast]
  have hentry (i j : Fin (k+1)) : G i.succ j.succ - G i.castSucc j.succ =
      ((b i.val - b (n+i.val+1)) / ((n : ℝ)+1)) * splineWindow b (n+1) i.val 0 (y j) := by
    have hi : Set.InjOn b (Finset.Ico i.val (i.val+n+2) : Set ℕ) := hb.mono fun l hl => by
      have hlt := (Finset.mem_Ico.mp hl).2
      have hix := i.isLt
      exact Set.mem_Iio.mpr (by omega)
    have hstep := integral_tail_splineWindow_sub b hn hi (y j)
    have hcomp (i' : Fin (k+2)) :
        (∫ z in Set.Iic (y j), f i' z) = 1 - ∫ z in Set.Ioi (y j), f i' z := by
      have hs := integral_add_compl (measurableSet_Iic (a := y j)) (hf i')
      rw [Set.compl_Iic] at hs
      have ht : (∫ z, f i' z) = 1 := by simpa [G, lowerTailSet] using hzero i'
      linarith
    change (∫ z in Set.Iic (y j), f i.succ z) -
      (∫ z in Set.Iic (y j), f i.castSucc z) = _
    rw [hcomp, hcomp, sub_sub_sub_cancel_left]
    simpa only [f, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      splineWindow, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hstep
  simp_rw [hentry]
  exact Matrix.det_mul_column _ _

end ISDE.Approximation
