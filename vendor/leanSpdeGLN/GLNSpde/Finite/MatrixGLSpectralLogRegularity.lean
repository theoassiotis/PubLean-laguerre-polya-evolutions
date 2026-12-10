module

public import GLNSpde.Finite.MatrixGLSpectralChartLogEdgeOrder

/-! Integrability of the actual unscaled logarithmic spectral drift on a
finite positive simple prefix. No integrability premise is added to the
normalized stopped log equation. -/

@[expose] public section
open Set MeasureTheory
open scoped BigOperators NNReal ENNReal
namespace GLNSpde
open Draft

/-- The literal finite log drift is continuous on every positive simple
prefix of a continuous row, regardless of the row's ordering convention. -/
theorem matrix_logDrift_continuousOn_prefix {n : ℕ} (θ : ℝ)
    (x : Time → Fin n → ℝ) (hx : Continuous x) (S : Time)
    (hs : ∀ t ≤ S, Function.Injective (x t))
    (hp : ∀ t ≤ S, ∀ i, 0 < x t i) (i : Fin n) :
    ContinuousOn (fun r : ℝ => glLogParticleDrift θ (fun j => Real.log (x r.toNNReal j)) i)
      (Icc 0 (S:ℝ)) := by
  have ht (r : ℝ) (hr : r ∈ Icc 0 (S:ℝ)) : r.toNNReal ≤ S := by
    apply NNReal.coe_le_coe.mp
    simpa only [Real.coe_toNNReal r hr.1] using hr.2
  have hlog (j : Fin n) : ContinuousOn (fun r : ℝ => Real.log (x r.toNNReal j)) (Icc 0 (S:ℝ)) :=
    (((continuous_apply j).comp hx).comp continuous_real_toNNReal).continuousOn.log
      (fun r hr => (hp _ (ht r hr) j).ne')
  unfold glLogParticleDrift
  apply continuousOn_const.add
  apply continuousOn_finsetSum
  intro j hj
  apply ContinuousOn.inv₀
  · exact (Real.continuous_exp.comp_continuousOn ((hlog i).sub (hlog j))).sub continuousOn_const
  · intro r hr he
    have hlogeq : Real.log (x r.toNNReal i)-Real.log (x r.toNNReal j) = 0 := by
      apply Real.exp_injective
      simpa only [Real.exp_zero] using (sub_eq_zero.mp he)
    have hval : x r.toNNReal i = x r.toNNReal j :=
      (Real.log_injOn_pos (hp _ (ht r hr) i) (hp _ (ht r hr) j)) (sub_eq_zero.mp hlogeq)
    exact (Finset.mem_erase.mp hj).1 ((hs _ (ht r hr) hval).symm)

/-- Hence the genuine drift on every closed simple positive prefix is
interval integrable, including the zero horizon and ranks zero and one. -/
theorem matrix_logDrift_intervalIntegrable_prefix {n : ℕ} (θ : ℝ)
    (x : Time → Fin n → ℝ) (hx : Continuous x) (S : Time)
    (hs : ∀ t ≤ S, Function.Injective (x t))
    (hp : ∀ t ≤ S, ∀ i, 0 < x t i) (i : Fin n) :
    IntervalIntegrable (fun r : ℝ => glLogParticleDrift θ (fun j => Real.log (x r.toNNReal j)) i)
      volume 0 (S:ℝ) := by
  apply ContinuousOn.intervalIntegrable
  simpa only [uIcc_of_le S.coe_nonneg] using matrix_logDrift_continuousOn_prefix θ x hx S hs hp i

end GLNSpde
