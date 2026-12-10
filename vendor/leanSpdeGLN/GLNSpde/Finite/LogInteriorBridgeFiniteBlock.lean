module

public import GLNSpde.Finite.LogInteriorBridgeWiener

 

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal
namespace GLNSpde
open Draft

/-- Increasing indices of a consecutive resampled block. -/
def interiorBridgeBlockIndex {n l k : ℕ} (hlk : l + k ≤ n) :
    Fin k ≃ interiorBridgeBlock n l k where
  toFun i := ⟨⟨l + i.val, by omega⟩, by change l ≤ l + i.val ∧ l + i.val < l + k; omega⟩
  invFun j := ⟨j.val.val - l, by have hj := j.property; change l ≤ j.val.val ∧ j.val.val < l + k at hj; omega⟩
  left_inv i := by apply Fin.ext; dsimp; omega
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have hj := j.property
    change l ≤ j.val.val ∧ j.val.val < l + k at hj
    dsimp
    omega



def interiorBridgeBlockWindow {n l k : ℕ} (hlk : l + k ≤ n) (a b : Time)
    (p : LogRowPath n) : BridgePaths a b k :=
  fun i => interiorBridgeSelectedWindow (interiorBridgeBlock n l k) a b p (interiorBridgeBlockIndex hlk i)

theorem measurable_interiorBridgeBlockWindow {n l k : ℕ} (hlk : l + k ≤ n) (a b : Time) :
    Measurable (interiorBridgeBlockWindow hlk a b) := by
  exact Measurable.of_eval fun i => (measurable_pi_apply (interiorBridgeBlockIndex hlk i)).comp
    (measurable_interiorBridgeSelectedWindow (interiorBridgeBlock n l k) a b)



theorem constructedInteriorBridgeResidual_reference_block {n l k : ℕ} (hlk : l + k ≤ n)
    (θ : ℝ) (x : Fin n → ℝ) {a b : Time} (hab : a < b) (p : Fin n → Path ℝ) :
    let S := interiorBridgeBlock n l k
    let μ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
    μ.map (fun r => interiorBridgeBlockWindow hlk a b
      (interiorGLBridgeReconstruction θ x S a (interiorBridgeErasedRow S a b p, r))) =
      bridges interiorBridgeWienerLaw a b
        (fun i => interiorGLRowFromBrownian θ x p a (interiorBridgeBlockIndex hlk i).val)
        (fun i => interiorGLRowFromBrownian θ x p b (interiorBridgeBlockIndex hlk i).val) := by
  let S := interiorBridgeBlock n l k
  let : Fintype S := Fintype.ofFinite S
  let e := interiorBridgeBlockIndex hlk
  let Reindex : (S → C(Window a b, ℝ)) → BridgePaths a b k := fun q i => q (e i)
  have hReindex : Measurable Reindex := Measurable.of_eval fun i => measurable_pi_apply (e i)
  let A : (S → Path ℝ) → S → C(Window a b, ℝ) := fun r =>
    interiorBridgeSelectedWindow S a b
      (interiorGLBridgeReconstruction θ x S a (interiorBridgeErasedRow S a b p, r))
  have hA : Measurable A := (measurable_interiorBridgeSelectedWindow S a b).comp
    ((measurable_interiorGLBridgeReconstruction θ x S a).comp
      (measurable_const.prodMk measurable_id))
  let W := (interiorBridgeWienerLaw : Measure (Path ℝ))
  let F : (S → Path ℝ) → S → C(Window a b, ℝ) := fun U i =>
    brownianBridge a b (interiorGLRowFromBrownian θ x p a i.val)
      (interiorGLRowFromBrownian θ x p b i.val) (U i)
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (measurable_const.add ((ContinuousMap.measurable_eval (t.val - a)).comp
      (measurable_pi_apply i))).sub (measurable_const.mul
        ((ContinuousMap.measurable_eval (b - a)).comp (measurable_pi_apply i)))
  let R : (S → Path ℝ) → Fin k → Path ℝ := fun U i => U (e i)
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hprod : (Measure.pi (fun _ : S => W)).map R = Measure.pi (fun _ : Fin k => W) := by
    simpa only [R, e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft',
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, eq_rec_constant,
      Equiv.symm_symm] using
      (measurePreserving_piCongrLeft (α := fun _ : Fin k => Path ℝ)
        (fun _ : Fin k => W) e.symm).map_eq
  let G : (Fin k → Path ℝ) → BridgePaths a b k := fun U i =>
    brownianBridge a b
      (interiorGLRowFromBrownian θ x p a (e i).val)
      (interiorGLRowFromBrownian θ x p b (e i).val) (U i)
  have hG : Measurable G := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (measurable_const.add ((ContinuousMap.measurable_eval (t.val - a)).comp
      (measurable_pi_apply i))).sub (measurable_const.mul
        ((ContinuousMap.measurable_eval (b - a)).comp (measurable_pi_apply i)))
  change ((constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)).map
    (Reindex ∘ A) = (Measure.pi (fun _ : Fin k => W)).map G
  rw [← Measure.map_map hReindex hA,
    constructedInteriorBridgeResidual_reference_window θ x S hab p, Measure.map_map hReindex hF]
  change (Measure.pi (fun _ : S => W)).map (G ∘ R) = _
  rw [← Measure.map_map hG hR, hprod]

end GLNSpde
