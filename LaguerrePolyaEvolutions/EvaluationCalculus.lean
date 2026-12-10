module

public import LaguerrePolyaEvolutions.ReciprocalProbes
public import GLNSpde.Entire.Covariation
public import GLNSpde.Entire.HPLimitResidual
public import GLNSpde.Entire.RiderValkoLimitResidual
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Compact-open calculus for the weak evaluation equations and (20)–(21).
The drifts here are the zero inverse-rank restrictions of the pinned continuous
entire operators. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Interval Topology

namespace LaguerrePolyaEvolutions

open GLNSpde GLNSpde.Draft

/-- The checked signed drift as a continuous operator on entire functions. -/
noncomputable def signedEntireDrift (a b : ℝ) : C(Entire, Entire) :=
  ⟨fun f => hpApproxDriftEntire ⟨a, b⟩ (0, f),
    (continuous_hpApproxDriftEntire _).comp (continuous_const.prodMk continuous_id)⟩

@[simp] theorem signedEntireDrift_apply (a b : ℝ) (g : Entire) (z : ℂ) :
    (signedEntireDrift a b g).1 z = signedDrift a b g.1 z := by
  change hpApproxDrift 0 ⟨a, b⟩ g.1 z = _
  exact hpApproxDrift_zero _ _ _

/-- The two positive drifts share the carrier and the topology. -/
noncomputable def positiveEntireDrift (θ : ℝ) : PositiveBranch → C(Entire, Entire)
  | .gl => ⟨glDriftEntire θ, continuous_glDriftEntire θ⟩
  | .riderValko => ⟨fun f => rvLimitApproxDriftEntire (-θ) (0, f),
      (continuous_rvLimitApproxDriftEntire _).comp (continuous_const.prodMk continuous_id)⟩

@[simp] theorem positiveEntireDrift_apply (θ : ℝ) (κ : PositiveBranch) (g : Entire) (z : ℂ) :
    (positiveEntireDrift θ κ g).1 z = positiveDrift θ κ g.1 z := by
  cases κ with
  | gl => simp [positiveEntireDrift, glDriftEntire, positiveDrift, PositiveBranch.kappa]
  | riderValko =>
      change rvLimitApproxDrift 0 (-θ) g.1 z = _
      rw [rvLimitApproxDrift_zero]
      simp only [rvDrift, positiveDrift, glDrift, PositiveBranch.kappa, Complex.ofReal_neg]
      ring

/-- Differentiate a time integral of a continuous entire-function path. The bound comes
from compactness of a spectral ball times the finite time interval. -/
theorem hasDerivAt_entireTimeIntegral (p : Path Entire) (t : Time) (z : ℂ) :
    HasDerivAt (entireTimeIntegral p t).1
      (timeIntegral (fun r => (entireDeriv (p r)).1 z) t) z := by
  let F : ℂ → ℝ → ℂ := fun w r => (p r.toNNReal).1 w
  let D : ℂ → ℝ → ℂ := fun w r => (entireDeriv (p r.toNNReal)).1 w
  have hP := p.continuous.comp continuous_real_toNNReal
  have hF : Continuous (Function.uncurry F) :=
    continuous_entire_eval.comp ((hP.comp continuous_snd).prodMk continuous_fst)
  have hD : Continuous (Function.uncurry D) :=
    continuous_entire_eval.comp
      ((continuous_entireDeriv.comp (hP.comp continuous_snd)).prodMk continuous_fst)
  have hK : IsCompact (Metric.closedBall z 1 ×ˢ [[(0 : ℝ), (t : ℝ)]]) :=
    (isCompact_closedBall z 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  have hFz (w : ℂ) : Continuous (F w) := hF.comp (continuous_const.prodMk continuous_id)
  have hDz : Continuous (D z) := hD.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := D) (bound := fun _ => C) (a := 0) (b := (t : ℝ))
    (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun w => (hFz w).stronglyMeasurable.aestronglyMeasurable)
    ((hFz z).intervalIntegrable 0 t) hDz.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall fun r hr w hw =>
      hC (w, r) ⟨Metric.ball_subset_closedBall hw, uIoc_subset_uIcc hr⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun r _ w _ => ((p r.toNNReal).2 w).hasDerivAt)).2

/-- The derivative can be taken before or after the time integral, as entire maps. -/
theorem entireDeriv_entireTimeIntegral (p : Path Entire) (t : Time) :
    entireDeriv (entireTimeIntegral p t) =
      entireTimeIntegral ((⟨entireDeriv, continuous_entireDeriv⟩ : C(Entire, Entire)).comp p) t := by
  apply Subtype.ext
  ext z
  exact (hasDerivAt_entireTimeIntegral p t z).deriv

/-- Commutation for all spatial derivatives, used in equation (20). -/
theorem iteratedDeriv_timeIntegral (p : Path Entire) (t : Time) (k : ℕ) :
    iteratedDeriv k (fun z => timeIntegral (fun r => (p r).1 z) t) =
      fun z => timeIntegral (fun r => iteratedDeriv k ((p r).1 : ℂ → ℂ) z) t := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun z => timeIntegral (fun r => (p r).1 z) t) =
        (fun z => timeIntegral (fun r => (entireDeriv (p r)).1 z) t) from
      funext fun z => (hasDerivAt_entireTimeIntegral p t z).deriv]
    simp only [iteratedDeriv_succ']
    exact ih ((⟨entireDeriv, continuous_entireDeriv⟩ : C(Entire, Entire)).comp p)

/-- Real type is retained by every spectral derivative. -/
theorem deriv_conj_of_real_type {f : ℂ → ℂ} (h : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    deriv f (conj z) = conj (deriv f z) := by
  have hf : conj ∘ f ∘ conj = f := funext fun w => by simp [h]
  have hderiv := congrFun (deriv_conj_conj (f := f)) (conj z)
  rw [hf] at hderiv
  simpa only [Function.comp_apply, starRingEnd_self_apply] using hderiv

theorem signedDrift_conj (a b : ℝ) (g : E) (z : ℂ) :
    signedDrift a b g.1.1 (conj z) = conj (signedDrift a b g.1.1 z) := by
  have hg (w : ℂ) : g.1.1 (conj w) = conj (g.1.1 w) := signed_eval_conj g w
  have hd := deriv_conj_of_real_type hg
  have hd₂ := deriv_conj_of_real_type hd
  simp only [signedDrift, hpDrift, deriv₂, hg, hd, hd₂, map_sub, map_mul, map_add, map_neg, map_pow,
    map_ofNat, Complex.conj_ofReal]

/-- The conjugated evaluation needed to read a real square bracket from the bilinear one. -/
theorem signedResidual_conj {Ω : Type} {X : Ω → Path E} (a b : ℝ) (z : ℂ) (t : Time) (ω : Ω) :
    residual Subtype.val (signedDrift a b) X (conj z) t ω =
      conj (residual Subtype.val (signedDrift a b) X z t ω) := by
  have he (g : E) : g.1.1 (conj z) = conj (g.1.1 z) := signed_eval_conj g z
  unfold residual timeIntegral
  simp only [he, signedDrift_conj, map_sub]
  congr 1
  have hcontinuous : Continuous (fun r : ℝ => signedDrift a b (X ω r.toNNReal).1.1 z) := by
    simp_rw [← signedEntireDrift_apply]
    exact (continuous_eval_const z).comp (continuous_subtype_val.comp
      ((signedEntireDrift a b).continuous.comp
        (continuous_subtype_val.comp ((X ω).continuous.comp continuous_real_toNNReal))))
  exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    (hcontinuous.intervalIntegrable (μ := volume) 0 (t : ℝ))

end LaguerrePolyaEvolutions
