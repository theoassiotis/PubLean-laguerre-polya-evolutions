import ISDE.Characteristic.SmoothedMassObservables
import ISDE.Characteristic.PositiveTimeMass
import ISDE.Characteristic.EnhancedBracketContinuity

/-! Compact-open continuity of the regularized mass balance used at
arbitrary enhanced starts in (121). -/

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace ISDE

/-- Residual before the rank-dependent immigration correction. -/
noncomputable def smoothedMassResidual (η ε : ℝ) (t : Time) (p : Path OmegaPlus) : ℝ :=
  smoothedMassDefect ε (p t) - smoothedMassDefect ε (p 0) - (t : ℝ) / 2 +
    (η / 2) * massTimeIntegral (fun s => smoothedTraceTail ε (p s)) t +
    massTimeIntegral (fun s => smoothedTraceTail ε (p s) ^ 2) t / (2 * ε)

private theorem continuous_massTimeIntegral_comp {f : OmegaPlus → ℝ} (hf : Continuous f) (t : Time) :
    Continuous (fun p : Path OmegaPlus => massTimeIntegral (fun s => f (p s)) t) := by
  let _ := polishSpace_path OmegaPlus
  apply SeqContinuous.continuous
  intro ps p hp
  let g : C(OmegaPlus, ℝ) := ⟨f, hf⟩
  let F (q : Path OmegaPlus) (r : ℝ) := f (q r.toNNReal)
  have hC (q : Path OmegaPlus) : Continuous (F q) :=
    hf.comp (q.continuous.comp continuous_real_toNNReal)
  have hD := ((ContinuousMap.continuous_postcomp g).tendsto p).comp hp
  have hU := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hD)
    (Icc 0 t) isCompact_Icc
  have hS : Icc (0 : ℝ) (t : ℝ) ⊆ Real.toNNReal ⁻¹' Icc (0 : Time) t :=
    fun r hr => ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hF : TendstoUniformlyOn (fun n => F (ps n)) (F p) atTop (Icc (0 : ℝ) (t : ℝ)) :=
    (hU.comp Real.toNNReal).mono hS
  have hI := uniform_integralPrimitive_of_eventually_continuousOn t hF
    (Eventually.of_forall fun n => (hC (ps n)).continuousOn) (hC p).continuousOn
  exact hI.tendsto_at ⟨bot_le, le_rfl⟩

theorem continuous_smoothedMassResidual (η : ℝ) {ε : ℝ} (hε : 0 < ε) (t : Time) :
    Continuous (smoothedMassResidual η ε t) := by
  have hd (s : Time) : Continuous (fun p : Path OmegaPlus => smoothedMassDefect ε (p s)) :=
    (continuous_smoothedMassDefect hε).comp (continuous_id.eval continuous_const)
  have h₁ := continuous_massTimeIntegral_comp (continuous_smoothedTraceTail hε) t
  have h₂ := continuous_massTimeIntegral_comp ((continuous_smoothedTraceTail hε).pow 2) t
  exact ((((hd t).sub (hd 0)).sub continuous_const).add (h₁.const_mul (η / 2))).add
    (h₂.div_const (2 * ε))

theorem isOpen_smoothedMassResidual_crossing (η : ℝ) {ε : ℝ} (hε : 0 < ε) (T : Time) (δ : ℝ) :
    IsOpen {p | ∃ t ≤ T, δ < ‖smoothedMassResidual η ε t p‖} := by
  have he : {p | ∃ t ≤ T, δ < ‖smoothedMassResidual η ε t p‖} =
      ⋃ t : Iic T, {p | δ < ‖smoothedMassResidual η ε t.val p‖} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Set.mem_Iic]
    constructor <;> rintro ⟨t, ht, hp⟩ <;> exact ⟨t, ht, hp⟩
  rw [he]
  exact isOpen_iUnion fun t => isOpen_lt continuous_const (continuous_smoothedMassResidual η hε t).norm

end ISDE
