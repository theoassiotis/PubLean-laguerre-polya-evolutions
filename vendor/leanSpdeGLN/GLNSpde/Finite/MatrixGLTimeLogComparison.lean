module

public import GLNSpde.Finite.MatrixGLSpectralChartLogUniqueness
public import GLNSpde.Finite.LogSDEExponentiation

/-! Same-driver uniqueness on finite nonnegative-time strict log prefixes.
Integrability follows from continuity on the prefix and strict ordering; no
stochastic uniqueness result is inserted as a premise. -/

@[expose] public section
open Set MeasureTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal
namespace GLNSpde
open Draft

/-- Continuous strict log prefixes have integrable drift at every earlier
horizon, by continuous extension freezing at their final time. -/
theorem matrix_strictLog_prefix_drift_integrable {n : ℕ} (θ : ℝ)
    (x : Time → Fin n → ℝ) (T : Time) (hx : ContinuousOn x (Icc 0 T))
    (hs : ∀ t ≤ T, StrictMono (x t)) (S : Time) (hS : S ≤ T) (i : Fin n) :
    IntervalIntegrable (fun r : ℝ => glLogParticleDrift θ (x r.toNNReal) i) volume 0 (S:ℝ) := by
  let z : Time → StrictY n := fun t => ⟨x (min t T),hs _ (min_le_right _ _)⟩
  have hzc : Continuous z := by
    apply Continuous.subtype_mk
    exact hx.comp_continuous (continuous_id.min continuous_const) (fun t => ⟨bot_le,min_le_right _ _⟩)
  have hg : Continuous (fun r : ℝ => glLogParticleDrift θ (z r.toNNReal).val i) :=
    ((continuous_glLogParticleDrift_strict θ i).comp hzc).comp continuous_real_toNNReal
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le S.coe_nonneg]
  apply hg.continuousOn.congr
  intro r hr
  have ht : r.toNNReal ≤ T := by
    apply NNReal.coe_le_coe.mp
    exact (by simpa only [Real.coe_toNNReal r hr.1] using hr.2 : (r.toNNReal:ℝ) ≤ (S:ℝ)).trans hS
  simp only [z,min_eq_left ht]

/-- Exact finite-prefix pathwise comparison for the additive source log
system, in the receiving nonnegative time convention. -/
theorem matrix_log_prefix_unique_time {n : ℕ} (θ : ℝ)
    (x y noise : Time → Fin n → ℝ) (T : Time)
    (hxc : ContinuousOn x (Icc 0 T)) (hyc : ContinuousOn y (Icc 0 T))
    (hxs : ∀ t ≤ T, StrictMono (x t)) (hys : ∀ t ≤ T, StrictMono (y t))
    (hx : ∀ t ≤ T, ∀ i, x t i-x 0 i = noise t i+timeIntegral (fun r => glLogParticleDrift θ (x r) i) t)
    (hy : ∀ t ≤ T, ∀ i, y t i-y 0 i = noise t i+timeIntegral (fun r => glLogParticleDrift θ (y r) i) t)
    (hzero : x 0 = y 0) : ∀ t ≤ T, x t = y t := by
  have ht (r : ℝ) (hr : r ∈ Icc 0 (T:ℝ)) : r.toNNReal ≤ T := by
    apply NNReal.coe_le_coe.mp
    simpa only [Real.coe_toNNReal r hr.1] using hr.2
  have hu := spectralChart_log_prefix_unique θ
    (fun r => x r.toNNReal) (fun r => y r.toNNReal) (fun r => noise r.toNNReal) (T:ℝ) T.coe_nonneg
    (fun r hr i => by
      have hh := matrix_strictLog_prefix_drift_integrable θ x T hxc hxs r.toNNReal (ht r hr) i
      simpa only [Real.coe_toNNReal r hr.1] using hh)
    (fun r hr i => by
      have hh := matrix_strictLog_prefix_drift_integrable θ y T hyc hys r.toNNReal (ht r hr) i
      simpa only [Real.coe_toNNReal r hr.1] using hh)
    (fun r hr i => by
      have hh := hx r.toNNReal (ht r hr) i
      simp only [timeIntegral,Real.coe_toNNReal r hr.1,Real.toNNReal_zero] at hh ⊢
      linarith)
    (fun r hr i => by
      have hh := hy r.toNNReal (ht r hr) i
      simp only [timeIntegral,Real.coe_toNNReal r hr.1,Real.toNNReal_zero] at hh ⊢
      linarith)
    (fun r hr => ⟨hxs _ (ht r hr),hys _ (ht r hr)⟩)
    (by simpa only [Real.toNNReal_zero] using hzero)
  intro t hle
  simpa only [Real.toNNReal_coe] using hu (t:ℝ) ⟨t.coe_nonneg,hle⟩

end GLNSpde
