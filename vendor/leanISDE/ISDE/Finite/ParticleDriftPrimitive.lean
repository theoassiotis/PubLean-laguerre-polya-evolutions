import ISDE.Finite.JointParticlePathDrivers
import Mathlib.MeasureTheory.Integral.Prod

/-! The measurable drift primitive and continuous residual on canonical
finite particle path space, with transport of the dyadic convergence. -/

open Filter Function MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal Interval NNReal Topology

namespace ISDE.Finite

variable {N : ℕ}

/-- The actual finite drift along a continuous path, in real time. -/
noncomputable def finiteDriftRate (η : ℝ) (i : Fin N) (p : Path (WFin N)) (r : ℝ) : ℝ :=
  finiteDrift η i (p r.toNNReal)

theorem measurable_finiteDrift (η : ℝ) (i : Fin N) : Measurable (finiteDrift η i) := by
  unfold finiteDrift interaction
  have h (j : Fin N) : Measurable (fun p : WFin N => p.val j) :=
    (measurable_pi_apply j).comp measurable_subtype_coe
  exact ((h i).const_mul (-(η/2))).add measurable_const |>.add
    (Finset.measurable_sum _ fun j _ => by
      split_ifs
      · exact measurable_const
      · exact ((h i).mul (h j)).div ((h i).sub (h j)))

theorem measurable_uncurry_finiteDriftRate (η : ℝ) (i : Fin N) :
    Measurable (uncurry (finiteDriftRate η i)) := by
  have he : Continuous (fun q : Path (WFin N) × ℝ => q.1 q.2.toNNReal) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  exact (measurable_finiteDrift η i).comp he.measurable

private theorem measurableSet_finiteDriftRate_intervalIntegrable (η : ℝ) (i : Fin N) (a b : ℝ) :
    MeasurableSet {p | IntervalIntegrable (finiteDriftRate η i p) volume a b} := by
  have he : {p | IntervalIntegrable (finiteDriftRate η i p) volume a b} =
      {p | ∫⁻ r in uIoc a b, ‖finiteDriftRate η i p r‖ₑ < ∞} := by
    ext p
    change IntervalIntegrable (finiteDriftRate η i p) volume a b ↔ _
    rw [intervalIntegrable_iff, IntegrableOn, Integrable, hasFiniteIntegral_iff_enorm]
    exact and_iff_right ((measurable_uncurry_finiteDriftRate η i).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [he]
  exact measurableSet_lt (measurable_uncurry_finiteDriftRate η i).enorm.lintegral_prod_right' measurable_const

/-- All real compact interval drift integrability passes to the exact path law. -/
theorem ae_finiteDriftRate_intervalIntegrable_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (V : Ω → Path (WFin N)) (hV : Measurable V) (η : ℝ) (i : Fin N)
    (h : ∀ᵐ w ∂P, ∀ a b, IntervalIntegrable (finiteDriftRate η i (V w)) volume a b) :
    ∀ᵐ p ∂P.map V, ∀ a b, IntervalIntegrable (finiteDriftRate η i p) volume a b := by
  have hint (n : ℕ) : ∀ᵐ p ∂P.map V, IntervalIntegrable (finiteDriftRate η i p) volume (-(n:ℝ)) n :=
    (ae_map_iff hV.aemeasurable (measurableSet_finiteDriftRate_intervalIntegrable η i _ _)).mpr
      (h.mono fun _ hw => hw _ _)
  filter_upwards [ae_all_iff.mpr hint] with p hp a b
  obtain ⟨n,hn⟩ := exists_nat_gt (max |a| |b|)
  apply (hp n).mono_set
  rw [uIcc_of_le ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n) : -(n:ℝ) ≤ n)]
  apply uIcc_subset_Icc
  · exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|], by linarith [le_abs_self a, le_max_left |a| |b|]⟩
  · exact ⟨by linarith [neg_abs_le b, le_max_right |a| |b|], by linarith [le_abs_self b, le_max_right |a| |b|]⟩

/-- At each time the canonical stochastic residual is determined by the
state and the Lebesgue drift integral. -/
noncomputable def finiteParticleResidual (η : ℝ) (i : Fin N) (t : Time) (p : Path (WFin N)) : ℝ :=
  (p t).val i - (p 0).val i - ∫ r in (0:ℝ)..(t:ℝ), finiteDriftRate η i p r

theorem measurable_finiteParticleResidual (η : ℝ) (i : Fin N) (t : Time) :
    Measurable (finiteParticleResidual η i t) := by
  have h (s : Time) : Measurable (fun p : Path (WFin N) => (p s).val i) :=
    ((measurable_pi_apply i).comp measurable_subtype_coe).comp (ContinuousMap.measurable_eval s)
  have hI : Measurable (fun p => ∫ r in Ioc (0:ℝ) (t:ℝ), finiteDriftRate η i p r) :=
    ((measurable_uncurry_finiteDriftRate η i).stronglyMeasurable.integral_prod_right').measurable
  have he : finiteParticleResidual η i t =
      (fun p => (p t).val i - (p 0).val i - ∫ r in Ioc (0:ℝ) (t:ℝ), finiteDriftRate η i p r) := by
    funext p
    exact congrArg (fun u : ℝ => (p t).val i - (p 0).val i - u)
      (intervalIntegral.integral_of_le (f := finiteDriftRate η i p) (μ := volume) t.coe_nonneg)
  rw [he]
  exact ((h t).sub (h 0)).sub hI

/-- There is a measurable continuous version of the canonical residual
whenever the drift is almost surely locally integrable. -/
theorem exists_finiteParticleResidualVersion {μ : Measure (Path (WFin N))} (η : ℝ) (i : Fin N)
    (h : ∀ᵐ p ∂μ, ∀ a b, IntervalIntegrable (finiteDriftRate η i p) volume a b) :
    ∃ J : Path (WFin N) → Path ℝ, Measurable J ∧ ∀ᵐ p ∂μ, ∀ t,
      J p t = finiteParticleResidual η i t p := by
  apply exists_continuousPath_version 0 (finiteParticleResidual η i) (measurable_finiteParticleResidual η i)
  filter_upwards [h] with p hp
  exact (((continuous_apply i).comp (continuous_subtype_val.comp p.continuous)).sub continuous_const).sub
    ((intervalIntegral.continuous_primitive hp 0).comp continuous_subtype_val)

theorem measurable_jointParticleItoSum (i : Fin N) (t : Time) (n : ℕ) :
    Measurable (fun p : JointParticlePath N => itoSum (fun s => (p.1 s).val i) (p.2 i) t n) := by
  unfold itoSum
  apply Finset.measurable_sum
  intro k _
  have h₁ (u : Time) : Measurable (fun p : JointParticlePath N => (p.1 u).val i) :=
    ((measurable_pi_apply i).comp measurable_subtype_coe).comp
      ((ContinuousMap.measurable_eval u).comp measurable_fst)
  have h₂ (u : Time) : Measurable (fun p : JointParticlePath N => p.2 i u) :=
    (ContinuousMap.measurable_eval u).comp ((measurable_pi_apply i).comp measurable_snd)
  exact (h₁ _).mul ((h₂ _).sub (h₂ _))

/-- Convergence in probability on a measurable pushforward is equivalent
 to convergence of the pulled-back test and limit. -/
theorem tendstoInMeasure_map_iff_pullback {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {G : Ω → E} (hG : Measurable G) {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    TendstoInMeasure (P.map G) f atTop g ↔
      TendstoInMeasure P (fun n w => f n (G w)) atTop (g ∘ G) := by
  simp only [tendstoInMeasure_iff_dist]
  refine forall₂_congr fun ε _ => ?_
  have hmeasure (n : ℕ) :
      (P.map G) {y | ε ≤ dist (f n y) (g y)} = P {w | ε ≤ dist (f n (G w)) (g (G w))} :=
    Measure.map_apply hG (measurableSet_le measurable_const ((hf n).dist hg))
  simp only [hmeasure, Function.comp_apply]

end ISDE.Finite
