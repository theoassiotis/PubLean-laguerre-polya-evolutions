module

public import GLNSpde.Finite.GLSymmetricGenerator
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Smoothness of the generator extension across coordinate ties. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped ContDiff Topology BigOperators
open LaguerreGeneral.Internal

namespace GLNSpde

section Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def partialFDeriv (f : E × ℝ → ℝ) (x : E) (t : ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)

private theorem hasFDerivAt_intervalIntegral (f : E × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (x : E) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, f (y, t))
      (∫ t in (0 : ℝ)..1, partialFDeriv f x t) x := by
  have hF : ∀ y : E, Continuous (fun t : ℝ => f (y, t)) := fun y =>
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (fun q : E × ℝ => partialFDeriv f q.1 q.2) := by
    unfold partialFDeriv
    exact (hf.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hK : IsCompact (Metric.closedBall x 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := (hK.image hd.norm).bddAbove
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (s := Metric.ball x 1) (bound := fun _ => C) (Metric.ball_mem_nhds x zero_lt_one)
  · exact Eventually.of_forall fun y => (hF y).aestronglyMeasurable
  · exact (hF x).intervalIntegrable 0 1
  · exact (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [] with t
    intro ht y hy
    have hts : t ∈ Icc (0 : ℝ) 1 := by
      have h : t ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc ht
      rwa [uIcc_of_le zero_le_one] at h
    have hys : y ∈ Metric.closedBall x 1 := Metric.ball_subset_closedBall hy
    have hb := hC (show ‖partialFDeriv f y t‖ ∈
      (fun q : E × ℝ => ‖partialFDeriv f q.1 q.2‖) '' (Metric.closedBall x 1 ×ˢ Icc 0 1) from
      ⟨(y, t), ⟨hys, hts⟩, rfl⟩)
    exact hb
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun t _ y _ => ?_
    have h := ((hf.differentiable (by norm_num)).differentiableAt (x := (y, t))).hasFDerivAt
    have hi : HasFDerivAt (fun z : E => (z, t)) (ContinuousLinearMap.inl ℝ E ℝ) y := by
      simpa only [ContinuousLinearMap.inl, id_eq] using
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    exact h.comp y hi

private theorem contDiff_intervalIntegral_nat (k : ℕ) (f : E × ℝ → ℝ) (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun x : E => ∫ t in (0 : ℝ)..1, f (x, t)) := by
  induction k generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero] at hf ⊢
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (x : E) (t : ℝ) => f (x, t)) hf 0 1
  | succ k ih =>
    have hf' : ContDiff ℝ ((k : WithTop ℕ∞) + 1) f := by exact_mod_cast hf
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    have hd (x : E) := hasFDerivAt_intervalIntegral f (hf'.of_le (by exact_mod_cast Nat.succ_pos k)) x
    refine ⟨fun x => (hd x).differentiableAt, by simp, fun v => ?_⟩
    have h1 : (k : WithTop ℕ∞) + 1 ≠ 0 := by positivity
    have hd' (x : E) : Continuous (partialFDeriv f x) := by
      unfold partialFDeriv
      exact (((hf'.continuous_fderiv h1).comp
        (continuous_const.prodMk continuous_id))).clm_comp continuous_const
    have he (x : E) : fderiv ℝ (fun y : E => ∫ t in (0 : ℝ)..1, f (y, t)) x v =
        ∫ t in (0 : ℝ)..1, (fderiv ℝ f (x, t)) (v, 0) := by
      rw [(hd x).fderiv, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      exact ContinuousLinearMap.integral_apply (((hd' x).intervalIntegrable 0 1).1) v
    simp_rw [he]
    exact ih (fun q => fderiv ℝ f q (v, 0)) ((hf'.fderiv_right le_rfl).clm_apply contDiff_const)

theorem contDiff_intervalIntegral_of_jointSmooth {f : E × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : E => ∫ t in (0 : ℝ)..1, f (x, t)) := by
  rw [contDiff_infty]
  exact fun k => contDiff_intervalIntegral_nat k f (hf.of_le (by simp))

end Interval

variable {n : ℕ}

/-- The extended divided gradient of a smooth ambient test is smooth on
the whole ambient space, including all coordinate ties. -/
theorem contDiff_glSymmetricDividedGradient (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (i j : Fin n) : ContDiff ℝ ∞ (glSymmetricDividedGradient f i j) := by
  have hp (k : Fin n) : ContDiff ℝ ∞ (vectorPartial f k) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hD := ((hp i).sub (hp j)).fderiv_right (m := ∞) (by simp)
  have hs : ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × ℝ => coordinateSegment q.1 i j q.2) := by
    unfold coordinateSegment
    fun_prop
  exact contDiff_intervalIntegral_of_jointSmooth ((hD.comp hs).clm_apply contDiff_const)

/-- The finite closed-row generator preserves smooth ambient tests. -/
theorem contDiff_glSymmetricGenerator (θ : ℝ) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (glSymmetricGenerator θ f) := by
  have hp (i : Fin n) : ContDiff ℝ ∞ (vectorPartial f i) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hq (i j : Fin n) : ContDiff ℝ ∞ (vectorSecondPartial f i j) :=
    (((hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := Pi.single i 1))).clm_apply (contDiff_const (c := Pi.single j 1))
  have hx (i : Fin n) : ContDiff ℝ ∞ (fun x : Fin n → ℝ => x i) := contDiff_apply ℝ (fun _ => ℝ) i
  unfold glSymmetricGenerator
  apply ContDiff.add
  · apply ContDiff.sum
    intro i _
    exact (((hx i).pow 2).div_const 2 |>.mul (hq i i)).add
      ((contDiff_const.mul (hx i)).mul (hp i))
  · apply ContDiff.mul contDiff_const
    apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    exact ((hx i).mul (hx j)).mul
      (contDiff_glSymmetricDividedGradient f hf i j)

end GLNSpde
