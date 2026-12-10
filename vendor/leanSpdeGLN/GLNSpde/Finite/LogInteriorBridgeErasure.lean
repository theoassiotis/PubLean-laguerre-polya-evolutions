module

public import GLNSpde.Finite.LogInteriorBridgeGaussian
public import GLNSpde.Finite.LogDoobAvoidingBridge

/-! Continuous exterior encoding and interior bridge reconstruction for
the finite Gibbs property. Erasing the chosen open window keeps every
exterior value and replaces only its interior by affine interpolation. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GLNSpde
open Draft

/-- Erase the open window by subtracting its centered residual. -/
def interiorBridgeErasedPath (a b : Time) (p : Path ℝ) : Path ℝ :=
  ⟨fun t => p t - interiorBridgeResidual a b (fun _ : Unit => p) (t - a) (),
    p.continuous.sub ((interiorBridgeResidualPath a b (fun _ : Unit => p) ()).continuous.comp
      (continuous_id.sub continuous_const))⟩

theorem measurable_interiorBridgeErasedPath (a b : Time) :
    Measurable (interiorBridgeErasedPath a b) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval t).sub
    ((ContinuousMap.measurable_eval (t - a)).comp
      (measurable_interiorBridgeResidualPath a b measurable_id))

theorem interiorBridgeErasedPath_of_le {a b : Time} (hab : a ≤ b) (p : Path ℝ)
    {t : Time} (ht : t ≤ a) : interiorBridgeErasedPath a b p t = p t := by
  change p t - interiorBridgeResidual a b (fun _ : Unit => p) (t - a) () = p t
  rw [tsub_eq_zero_of_le ht, interiorBridgeResidual_zero hab, sub_zero]

theorem interiorBridgeErasedPath_of_ge {a b : Time} (hab : a < b) (p : Path ℝ)
    {t : Time} (ht : b ≤ t) : interiorBridgeErasedPath a b p t = p t := by
  change p t - interiorBridgeResidual a b (fun _ : Unit => p) (t - a) () = p t
  rw [interiorBridgeResidual_of_ge hab _ _ (tsub_le_tsub_right ht a), sub_zero]

theorem interiorBridgeErasedPath_of_mem {a b : Time} (p : Path ℝ)
    {t : Time} (ht : t ∈ Icc a b) :
    interiorBridgeErasedPath a b p t =
      p a + ((t : ℝ) - a) / ((b : ℝ) - a) * (p b - p a) := by
  change p t - interiorBridgeResidual a b (fun _ : Unit => p) (t - a) () = _
  have h := interiorBridgeResidual_reconstruction (fun _ : Unit => p) () ht
  linarith

variable {ι : Type}

/-- The erased full row retains unselected paths at all times. -/
def interiorBridgeErasedRow (S : Set ι) (a b : Time) (p : ι → Path ℝ) : ι → Path ℝ := by
  classical
  exact fun i => if i ∈ S then interiorBridgeErasedPath a b (p i) else p i

theorem measurable_interiorBridgeErasedRow (S : Set ι) (a b : Time) :
    Measurable (interiorBridgeErasedRow S a b) := by
  classical
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ S
  · simpa only [interiorBridgeErasedRow, ite_eq_left hi, Function.comp_def] using
      (measurable_interiorBridgeErasedPath a b).comp (measurable_pi_apply i)
  · simpa only [interiorBridgeErasedRow, ite_eq_right hi] using measurable_pi_apply i

/-- Insert a selected family of centered residual paths into its erased
exterior row. -/
def interiorBridgeReconstructRow (S : Set ι) (a : Time)
    (q : (ι → Path ℝ) × (S → Path ℝ)) : ι → Path ℝ := by
  classical
  exact fun i =>
  if hi : i ∈ S then
    ⟨fun t => q.1 i t + q.2 ⟨i, hi⟩ (t - a),
      (q.1 i).continuous.add ((q.2 ⟨i, hi⟩).continuous.comp
        (continuous_id.sub continuous_const))⟩
  else q.1 i

theorem measurable_interiorBridgeReconstructRow (S : Set ι) (a : Time) :
    Measurable (interiorBridgeReconstructRow S a) := by
  classical
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ S
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    simp only [interiorBridgeReconstructRow, dite_eq_left hi, ContinuousMap.coe_mk]
    exact ((ContinuousMap.measurable_eval t).comp ((measurable_pi_apply i).comp measurable_fst)).add
      ((ContinuousMap.measurable_eval (t - a)).comp
        ((measurable_pi_apply (⟨i, hi⟩ : S)).comp measurable_snd))
  · simpa only [interiorBridgeReconstructRow, dite_eq_right hi, Function.comp_def] using
      (measurable_pi_apply i).comp measurable_fst

theorem interiorBridgeReconstructRow_actual {Ω : Type} (S : Set ι) (a b : Time)
    (B : ι → Ω → Path ℝ) (ω : Ω) :
    interiorBridgeReconstructRow S a
      (interiorBridgeErasedRow S a b (fun i => B i ω),
        fun i : S => interiorBridgeResidualPath a b (B i.val) ω) = fun i => B i ω := by
  classical
  funext i
  by_cases hi : i ∈ S
  · ext t
    simp only [interiorBridgeReconstructRow, dite_eq_left hi, interiorBridgeErasedRow,
      ite_eq_left hi, interiorBridgeErasedPath, ContinuousMap.coe_mk, interiorBridgeResidualPath]
    exact sub_add_cancel _ _
  · simp only [interiorBridgeReconstructRow, dite_eq_right hi, interiorBridgeErasedRow, ite_eq_right hi]

/-- The erased path is determined by the full exterior evaluation vector.
Both endpoints occur in that vector. -/
theorem measurable_interiorBridgeErasedRow_exterior {Ω : Type}
    {B : ι → Ω → Path ℝ} (S : Set ι) {a b : Time} (hab : a < b) :
    Measurable[MeasurableSpace.comap (interiorBridgeExterior S a b B) inferInstance]
      (fun ω => interiorBridgeErasedRow S a b (fun i => B i ω)) := by
  classical
  let : MeasurableSpace Ω := MeasurableSpace.comap (interiorBridgeExterior S a b B) inferInstance
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hE (q : InteriorBridgeExterior S a b) :
      Measurable[MeasurableSpace.comap (interiorBridgeExterior S a b B) inferInstance]
        (fun ω => B q.val.1 ω q.val.2) := by
    simpa only [Function.comp_def, interiorBridgeExterior] using
      (measurable_pi_apply q).comp (comap_measurable (interiorBridgeExterior S a b B))
  by_cases hi : i ∈ S
  · simp only [interiorBridgeErasedRow, ite_eq_left hi]
    by_cases ht : t ≤ a
    · simp_rw [interiorBridgeErasedPath_of_le hab.le _ ht]
      exact hE ⟨(i, t), fun h => h.2.1.not_ge ht⟩
    · by_cases hb : b ≤ t
      · simp_rw [interiorBridgeErasedPath_of_ge hab _ hb]
        exact hE ⟨(i, t), fun h => h.2.2.not_ge hb⟩
      · simp_rw [interiorBridgeErasedPath_of_mem _ ⟨(le_of_not_ge ht), (le_of_not_ge hb)⟩]
        have hA := hE ⟨(i, a), fun h => h.2.1.ne rfl⟩
        have hB := hE ⟨(i, b), fun h => h.2.2.ne rfl⟩
        exact hA.add (measurable_const.mul (hB.sub hA))
  · simp only [interiorBridgeErasedRow, ite_eq_right hi]
    exact hE ⟨(i, t), fun h => hi h.1⟩

/-- The erased row contains exactly the original exterior sigma algebra. -/
theorem interiorBridgeErasedRow_comap_eq_exterior {Ω : Type}
    {B : ι → Ω → Path ℝ} (S : Set ι) {a b : Time} (hab : a < b) :
    MeasurableSpace.comap (fun ω => interiorBridgeErasedRow S a b (fun i => B i ω)) inferInstance =
      MeasurableSpace.comap (interiorBridgeExterior S a b B) inferInstance := by
  classical
  apply le_antisymm
  · exact (measurable_interiorBridgeErasedRow_exterior S hab).comap_le
  · let : MeasurableSpace Ω := MeasurableSpace.comap
      (fun ω => interiorBridgeErasedRow S a b (fun i => B i ω)) inferInstance
    apply measurable_iff_comap_le.mp
    apply Measurable.of_eval
    intro q
    have hE :
        Measurable[MeasurableSpace.comap (fun ω => interiorBridgeErasedRow S a b (fun i => B i ω))
          inferInstance]
          (fun ω => interiorBridgeErasedRow S a b (fun i => B i ω) q.val.1 q.val.2) := by
      simpa only [Function.comp_def] using (ContinuousMap.measurable_eval q.val.2).comp
        ((measurable_pi_apply q.val.1).comp (comap_measurable
          (fun ω => interiorBridgeErasedRow S a b (fun i => B i ω))))
    by_cases hi : q.val.1 ∈ S
    · have ht : q.val.2 ≤ a ∨ b ≤ q.val.2 := by
        by_contra! h
        exact q.property ⟨hi, h.1, h.2⟩
      rcases ht with ht | ht
      · simpa only [interiorBridgeErasedRow, ite_eq_left hi, interiorBridgeErasedPath_of_le hab.le _ ht,
          interiorBridgeExterior]
          using hE
      · simpa only [interiorBridgeErasedRow, ite_eq_left hi, interiorBridgeErasedPath_of_ge hab _ ht,
          interiorBridgeExterior]
          using hE
    · simpa only [interiorBridgeErasedRow, ite_eq_right hi, interiorBridgeExterior] using hE

end GLNSpde
