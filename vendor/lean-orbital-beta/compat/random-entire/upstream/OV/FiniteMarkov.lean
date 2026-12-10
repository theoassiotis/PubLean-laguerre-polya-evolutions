module

public import OV.FiniteOrbital

/-!
# The finite tail Markov identity

The higher rows run from level `K+1` to `K+d+1`. Conditioning on these rows,
the next row has the Dixon–Anderson law from their lowest row. This is the finite
version of Assiotis–Najnudel (6), proved from the sampling construction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OV.Orbital

/-- The rows strictly above level `K`, through level `K+d+1`. -/
abbrev TailRows (K : ℕ) : ℕ → Type
  | 0 => Tuple (K + 1)
  | d + 1 => Tuple (K + (d + 1) + 1) × TailRows K d

namespace TailRows

@[reducible] instance measurableSpace (K : ℕ) : (d : ℕ) → MeasurableSpace (TailRows K d)
  | 0 => inferInstanceAs (MeasurableSpace (Tuple (K + 1)))
  | d + 1 => @Prod.instMeasurableSpace _ _ inferInstance (measurableSpace K d)

/-- The row immediately above the omitted lower block. -/
def bottom (K : ℕ) : (d : ℕ) → TailRows K d → Tuple (K + 1)
  | 0 => id
  | d + 1 => bottom K d ∘ Prod.snd

theorem measurable_bottom (K d : ℕ) : Measurable (bottom K d) := by
  induction d with
  | zero => exact measurable_id
  | succ d ih => exact ih.comp measurable_snd

end TailRows

namespace Rows

/-- Project to all rows strictly above `K`. -/
def tail (K : ℕ) : (d : ℕ) → Rows (K + (d + 1)) → TailRows K d
  | 0 => Prod.fst
  | d + 1 => fun r => (r.1, tail K d r.2)

/-- Read level `K`, immediately below the projected tail. -/
def below (K : ℕ) : (d : ℕ) → Rows (K + (d + 1)) → Tuple K
  | 0 => top K ∘ Prod.snd
  | d + 1 => below K d ∘ Prod.snd

theorem measurable_tail (K d : ℕ) : Measurable (tail K d) := by
  induction d with
  | zero => exact measurable_fst
  | succ d ih => exact measurable_fst.prodMk (ih.comp measurable_snd)

theorem measurable_below (K d : ℕ) : Measurable (below K d) := by
  induction d with
  | zero => exact (measurable_top K).comp measurable_snd
  | succ d ih => exact ih.comp measurable_snd

theorem below_eq_row (K d : ℕ) :
    below K d = row K (by omega : K ≤ K + (d + 1)) := by
  induction d with
  | zero => rw [row, restrict_succ le_rfl, restrict_self]; rfl
  | succ d ih =>
    unfold row at ih
    erw [row, restrict_succ (by omega : K ≤ K + (d + 1)), ← Function.comp_assoc,
      ← ih]
    rfl

theorem bottom_tail_eq_row (K d : ℕ) :
    TailRows.bottom K d ∘ tail K d = row (K + 1) (by omega : K + 1 ≤ K + (d + 1)) := by
  induction d with
  | zero => simp [TailRows.bottom, tail, row, top]
  | succ d ih =>
    funext r
    change TailRows.bottom K d (tail K d r.2) =
      top (K + 1) (restrict (K + (d + 1) + 1) (K + 1) _ r)
    erw [restrict_succ (by omega : K + 1 ≤ K + (d + 1))]
    exact congrFun ih r.2

end Rows

/-- Conditional link given a finite block of higher rows. -/
noncomputable def tailTransition (θ : ℝ) (hθ : 0 < θ) (K d : ℕ) :
    Kernel (TailRows K d) (Tuple K) :=
  (dixonAndersonKernel K θ hθ).comap (TailRows.bottom K d)
    (TailRows.measurable_bottom K d)

instance tailTransition_isMarkovKernel (θ : ℝ) (hθ : 0 < θ) (K d : ℕ) :
    IsMarkovKernel (tailTransition θ hθ K d) := by
  unfold tailTransition
  infer_instance

/-- Integration of a function of the largest row against its orbital law. -/
theorem orbitalKernel_lintegral_top (θ : ℝ) (hθ : 0 < θ) (N : ℕ) (y : Tuple N)
    {g : Tuple N → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r, g (Rows.top N r) ∂orbitalKernel θ hθ N y = g y := by
  rw [← Kernel.lintegral_map _ (Rows.measurable_top N) _ hg, orbitalKernel_top,
    Kernel.id_apply, lintegral_dirac' _ hg]

/-- Finite tail Markov property for arbitrary nonnegative Borel test functions. -/
theorem orbitalKernel_tail_lintegral (θ : ℝ) (hθ : 0 < θ) (K d : ℕ)
    (y : Tuple (K + (d + 1))) {f : TailRows K d × Tuple K → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ r, f (Rows.tail K d r, Rows.below K d r) ∂orbitalKernel θ hθ (K + (d + 1)) y =
      ∫⁻ r, ∫⁻ x, f (Rows.tail K d r, x)
        ∂tailTransition θ hθ K d (Rows.tail K d r)
        ∂orbitalKernel θ hθ (K + (d + 1)) y := by
  induction d with
  | zero =>
    have := tailTransition_isMarkovKernel θ hθ K 0
    have hs : Measurable (fun x : Tuple K => f (y, x)) := hf.comp measurable_prodMk_left
    have ha : Measurable (fun t : TailRows K 0 =>
        ∫⁻ x, f (t, x) ∂tailTransition θ hθ K 0 t) :=
      hf.lintegral_kernel_prod_right' (κ := tailTransition θ hθ K 0)
    change (∫⁻ r, f (r.1, Rows.top K r.2) ∂orbitalKernel θ hθ (K + 1) y) =
      ∫⁻ r, (∫⁻ x, f (r.1, x) ∂tailTransition θ hθ K 0 r.1)
        ∂orbitalKernel θ hθ (K + 1) y
    erw [orbitalKernel_lintegral_top θ hθ (K + 1) y ha]
    erw [orbitalKernel_succ_apply, lintegral_map
      (hf.comp (measurable_fst.prodMk ((Rows.measurable_top K).comp measurable_snd)))
      measurable_prodMk_left]
    erw [Kernel.lintegral_comp _ _ _ (hs.comp (Rows.measurable_top K))]
    change (∫⁻ x, ∫⁻ r, f (y, Rows.top K r) ∂orbitalKernel θ hθ K x
      ∂dixonAndersonKernel K θ hθ y) = _
    simp_rw [orbitalKernel_lintegral_top θ hθ K _ hs]
    rfl
  | succ d ih =>
    have := tailTransition_isMarkovKernel θ hθ K (d + 1)
    have hL : Measurable (fun r : Rows (K + (d + 1) + 1) =>
        f (Rows.tail K (d + 1) r, Rows.below K (d + 1) r)) :=
      hf.comp ((Rows.measurable_tail K (d + 1)).prodMk (Rows.measurable_below K (d + 1)))
    have hA : Measurable (fun t : TailRows K (d + 1) =>
        ∫⁻ x, f (t, x) ∂tailTransition θ hθ K (d + 1) t) :=
      hf.lintegral_kernel_prod_right' (κ := tailTransition θ hθ K (d + 1))
    have hR := hA.comp (Rows.measurable_tail K (d + 1))
    erw [orbitalKernel_succ_apply, lintegral_map hL measurable_prodMk_left,
      lintegral_map hR measurable_prodMk_left,
      Kernel.lintegral_comp _ _ _ (hL.comp measurable_prodMk_left),
      Kernel.lintegral_comp _ _ _ (hR.comp measurable_prodMk_left)]
    apply lintegral_congr
    intro x
    exact ih x (hf.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))

/-- The finite tail Markov identity also holds for an arbitrary largest-row law. -/
theorem finiteLaw_tail_lintegral (θ : ℝ) (hθ : 0 < θ) (K d : ℕ)
    (μ : ProbabilityMeasure (Tuple (K + (d + 1))))
    {f : TailRows K d × Tuple K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f (Rows.tail K d r, Rows.below K d r) ∂finiteLaw θ hθ (K + (d + 1)) μ =
      ∫⁻ r, ∫⁻ x, f (Rows.tail K d r, x)
        ∂tailTransition θ hθ K d (Rows.tail K d r)
        ∂finiteLaw θ hθ (K + (d + 1)) μ := by
  have := tailTransition_isMarkovKernel θ hθ K d
  have hL := hf.comp ((Rows.measurable_tail K d).prodMk (Rows.measurable_below K d))
  have hR := (hf.lintegral_kernel_prod_right' (κ := tailTransition θ hθ K d)).comp
    (Rows.measurable_tail K d)
  unfold finiteLaw
  erw [Measure.lintegral_bind (Kernel.aemeasurable _) hL.aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) hR.aemeasurable]
  exact lintegral_congr (fun y => orbitalKernel_tail_lintegral θ hθ K d y hf)

/-- AN equation (6) for a finite family and any Borel event in its higher rows. -/
theorem finiteLaw_tail_event (θ : ℝ) (hθ : 0 < θ) (K d : ℕ)
    (μ : ProbabilityMeasure (Tuple (K + (d + 1))))
    {E : Set (TailRows K d)} (hE : MeasurableSet E)
    {X : Set (Tuple K)} (hX : MeasurableSet X) :
    finiteLaw θ hθ (K + (d + 1)) μ
      (Rows.tail K d ⁻¹' E ∩ Rows.below K d ⁻¹' X) =
      ∫⁻ r in Rows.tail K d ⁻¹' E,
        dixonAndersonKernel K θ hθ (TailRows.bottom K d (Rows.tail K d r)) X
        ∂finiteLaw θ hθ (K + (d + 1)) μ := by
  classical
  have ht := Rows.measurable_tail K d
  have hb := Rows.measurable_below K d
  have hm := (ht hE).inter (hb hX)
  have hid : (fun r : Rows (K + (d + 1)) =>
      (E ×ˢ X).indicator (1 : TailRows K d × Tuple K → ℝ≥0∞)
        (Rows.tail K d r, Rows.below K d r)) =
      (Rows.tail K d ⁻¹' E ∩ Rows.below K d ⁻¹' X).indicator 1 := by
    funext r
    rfl
  have he := finiteLaw_tail_lintegral θ hθ K d μ
    (measurable_const.indicator (hE.prod hX) :
      Measurable ((E ×ˢ X).indicator (1 : TailRows K d × Tuple K → ℝ≥0∞)))
  erw [hid, lintegral_indicator_one hm] at he
  rw [he, ← lintegral_indicator (ht hE)]
  apply lintegral_congr
  intro r
  by_cases hr : Rows.tail K d r ∈ E
  · rw [Set.indicator_of_mem (show r ∈ Rows.tail K d ⁻¹' E from hr)]
    have hi : (fun x : Tuple K =>
        (E ×ˢ X).indicator (1 : TailRows K d × Tuple K → ℝ≥0∞) (Rows.tail K d r, x)) =
        X.indicator 1 := by
      funext x
      by_cases hx : x ∈ X
      · exact (Set.indicator_of_mem (show (Rows.tail K d r, x) ∈ E ×ˢ X from ⟨hr, hx⟩) _).trans
          (Set.indicator_of_mem hx (1 : Tuple K → ℝ≥0∞)).symm
      · exact (Set.indicator_of_notMem
          (show (Rows.tail K d r, x) ∉ E ×ˢ X from fun h => hx h.2) _).trans
          (Set.indicator_of_notMem hx (1 : Tuple K → ℝ≥0∞)).symm
    erw [hi, lintegral_indicator_one hX]
    rfl
  · have hi : (fun x : Tuple K =>
        (E ×ˢ X).indicator (1 : TailRows K d × Tuple K → ℝ≥0∞) (Rows.tail K d r, x)) = 0 := by
      funext x
      simp [hr]
    erw [hi, lintegral_zero]
    exact (Set.indicator_of_notMem (show r ∉ Rows.tail K d ⁻¹' E from hr) _).symm

end OV.Orbital
