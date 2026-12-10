import GLNSpde.Entire.HuaPickrellFiniteBracketPathLimit
import GLNSpde.Entire.HuaPickrellMarkedExit
import GLNSpde.Stochastic.StoppedPathTests

/-! Finite marked martingale tests on the common signed entire path space. -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace GLNSpde
open Draft

def hpJetDrift (s : ℂ) (ε : ℝ) (i : ZeroIndex) (f : LP (1/2)) : ℝ :=
  hpScaledDriftJet s (ε, f.val, hpMarkedValue i f)

def hpMarkedResidual (s : ℂ) (ε : ℝ) (i : ZeroIndex) (t : Time) (p : Path (LP (1/2))) : ℝ :=
  hpMarkedValue i (p t) - hpMarkedValue i (p 0) - timeIntegral (fun r => hpJetDrift s ε i (p r)) t

def hpMarkedBracket (ε : ℝ) (i j : ZeroIndex) (t : Time) (p : Path (LP (1/2))) : ℝ :=
  if i = j then 2 * timeIntegral (fun r => (hpMarkedValue i (p r))^2 + ε^2) t else 0

def hpPairExit (i j : ZeroIndex) (T : Time) (d : ℝ) (p : Path (LP (1/2))) : Time :=
  ISDE.cappedDownwardHitTime T d (hpMarkedPairMarginPath i j p)

def hpStoppedMarkedResidual (s : ℂ) (ε : ℝ) (k i j : ZeroIndex)
    (T : Time) (d : ℝ) (t : Time) (p : Path (LP (1/2))) : ℝ :=
  hpMarkedResidual s ε k (min t (hpPairExit i j T d p)) p

def hpStoppedMarkedCompensated (s : ℂ) (ε : ℝ) (i j : ZeroIndex)
    (T : Time) (d : ℝ) (t : Time) (p : Path (LP (1/2))) : ℝ :=
  hpStoppedMarkedResidual s ε i i j T d t p * hpStoppedMarkedResidual s ε j i j T d t p -
    hpMarkedBracket ε i j (min t (hpPairExit i j T d p)) p

def hpRawPastTests (μ : Measure (Path (LP (1/2)))) (R : Time → Path (LP (1/2)) → ℝ) : Prop :=
  (∀ t, Integrable (R t) μ) ∧
    ∀ a b, a ≤ b → ∀ A : Set (Path (LP (1/2))), MeasurableSet[pathFiltration a] A →
      (∫ p in A, R b p ∂μ) = ∫ p in A, R a p ∂μ

theorem measurable_uncurry_hpMarkedResidual (s : ℂ) (ε : ℝ) (i : ZeroIndex) :
    Measurable (Function.uncurry (hpMarkedResidual s ε i)) := by
  have hE : Continuous (fun z : Time × Path (LP (1/2)) => z.2 z.1) :=
    continuous_eval.comp (continuous_snd.prodMk continuous_fst)
  have h0 : Continuous (fun z : Time × Path (LP (1/2)) => z.2 0) :=
    (continuous_eval_const 0).comp continuous_snd
  have hD : Measurable (hpJetDrift s ε i) := (measurable_hpScaledDriftJet s).comp
    ((continuous_const.prodMk (continuous_subtype_val.prodMk (continuous_hpMarkedValue i))).measurable)
  have hEval : Continuous (fun z : Path (LP (1/2)) × ℝ => z.1 z.2.toNNReal) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  exact (((continuous_hpMarkedValue i).comp hE).measurable.sub
    ((continuous_hpMarkedValue i).comp h0).measurable).sub
      (measurable_uncurry_timePrimitive (fun (p : Path (LP (1/2))) r => hpJetDrift s ε i (p r.toNNReal))
        (hD.comp hEval.measurable))

theorem measurable_uncurry_hpMarkedBracket (ε : ℝ) (i j : ZeroIndex) :
    Measurable (Function.uncurry (hpMarkedBracket ε i j)) := by
  change Measurable (fun z : Time × Path (LP (1/2)) => hpMarkedBracket ε i j z.1 z.2)
  by_cases h : i = j
  · simp only [hpMarkedBracket, h, ite_true]
    have hRate : Continuous (fun f : LP (1/2) => (hpMarkedValue j f)^2 + ε^2) :=
      ((continuous_hpMarkedValue j).pow 2).add continuous_const
    exact (((continuous_path_timeIntegral hRate).const_mul 2).comp
      (continuous_snd.prodMk continuous_fst)).measurable
  · simp only [hpMarkedBracket, h, ite_false, measurable_const]

theorem measurable_hpPairExit (i j : ZeroIndex) (T : Time) (d : ℝ) :
    Measurable (hpPairExit i j T d) :=
  (ISDE.measurable_cappedDownwardHitTime_joint T).comp
    (measurable_const.prodMk (continuous_hpMarkedPairMarginPath i j).measurable)

theorem measurable_hpStoppedMarkedResidual (s : ℂ) (ε : ℝ) (k i j : ZeroIndex)
    (T : Time) (d : ℝ) (t : Time) :
    Measurable (hpStoppedMarkedResidual s ε k i j T d t) := by
  let q (p : Path (LP (1/2))) := (min t (hpPairExit i j T d p), p)
  have hq : Measurable q :=
    (measurable_const.min (measurable_hpPairExit i j T d)).prodMk measurable_id
  change Measurable ((Function.uncurry (hpMarkedResidual s ε k)) ∘ q)
  exact (measurable_uncurry_hpMarkedResidual s ε k).comp hq

theorem measurable_hpStoppedMarkedCompensated (s : ℂ) (ε : ℝ) (i j : ZeroIndex)
    (T : Time) (d : ℝ) (t : Time) :
    Measurable (hpStoppedMarkedCompensated s ε i j T d t) := by
  let q (p : Path (LP (1/2))) := (min t (hpPairExit i j T d p), p)
  have hq : Measurable q :=
    (measurable_const.min (measurable_hpPairExit i j T d)).prodMk measurable_id
  change Measurable (fun p => hpStoppedMarkedResidual s ε i i j T d t p *
    hpStoppedMarkedResidual s ε j i j T d t p - (Function.uncurry (hpMarkedBracket ε i j) ∘ q) p)
  exact ((measurable_hpStoppedMarkedResidual s ε i i j T d t).mul
    (measurable_hpStoppedMarkedResidual s ε j i j T d t)).sub
      ((measurable_uncurry_hpMarkedBracket ε i j).comp hq)

end GLNSpde
