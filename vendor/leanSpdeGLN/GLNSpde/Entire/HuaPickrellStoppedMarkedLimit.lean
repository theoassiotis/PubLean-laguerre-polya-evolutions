import GLNSpde.Entire.HuaPickrellMarkedTests
import GLNSpde.Entire.TimeIntegralUniformLimit
import ISDE.Characteristic.FiniteResidualConvergence

/-! Deterministic convergence of the canonical signed marked observables at
continuous levels of the common capped pair clock. -/

noncomputable section

open Filter Set
open scoped Topology

namespace GLNSpde
open Draft

private theorem mem_hpMarkedJetChart_of_labels (ε : ℝ) (i : ZeroIndex) (f : LP (1/2))
    {roots : ZeroIndex → ℝ} (h : labelsSignedZeros f.val roots) :
    (ε, f.val, hpMarkedValue i f) ∈ hpMarkedJetChart := by
  have hRoot : roots i ≠ 0 := by
    cases i with
    | inl i => exact (h.2.1 i).ne
    | inr i => exact (h.2.2.2.1 i).ne'
  have hV : hpMarkedValue i f = (roots i)⁻¹ := signedParticle_eq_inv_labelsSignedZeros h i
  refine ⟨?_, ?_⟩
  · change hpMarkedValue i f ≠ 0
    rw [hV]
    exact inv_ne_zero hRoot
  · change deriv f.val.val ((hpMarkedValue i f : ℂ)⁻¹) ≠ 0
    rw [hV, Complex.ofReal_inv, inv_inv]
    exact h.2.2.2.2.2 i

private theorem tendsto_hpPairExit_of_continuousAt (i j : ZeroIndex) (T : Time) (d : ℝ)
    (pN : ℕ → Path (LP (1/2))) (p : Path (LP (1/2))) (hp : Tendsto pN atTop (𝓝 p))
    (hClock : ContinuousAt (ISDE.cappedDownwardHitTime T d) (hpMarkedPairMarginPath i j p)) :
    Tendsto (fun n => hpPairExit i j T d (pN n)) atTop (𝓝 (hpPairExit i j T d p)) :=
  hClock.tendsto.comp ((continuous_hpMarkedPairMarginPath i j).continuousAt.tendsto.comp hp)

private theorem continuous_hpMarkedJetPath_at_labels (s : ℂ) (i : ZeroIndex) (p : Path (LP (1/2)))
    {roots : Time → ZeroIndex → ℝ} (hA : obeysAssumption17 p roots) :
    Continuous (fun t => hpJetDrift s 0 i (p t)) := by
  have hQ : Continuous (fun t : Time => ((0 : ℝ), (p t).val, hpMarkedValue i (p t))) :=
    continuous_const.prodMk ((continuous_subtype_val.prodMk (continuous_hpMarkedValue i)).comp p.continuous)
  rw [← continuousOn_univ]
  exact (continuousOn_hpScaledDriftJet s).comp hQ.continuousOn
    (fun t _ => mem_hpMarkedJetChart_of_labels 0 i (p t) (hA.1 t))

private theorem tendsto_hpStoppedMarkedResidual_at_label (s : ℂ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (pN : ℕ → Path (LP (1/2))) (p : Path (LP (1/2)))
    (hp : Tendsto pN atTop (𝓝 p)) {roots : Time → ZeroIndex → ℝ} (hA : obeysAssumption17 p roots)
    (k i j : ZeroIndex) (T : Time) (d : ℝ)
    (hClock : ContinuousAt (ISDE.cappedDownwardHitTime T d) (hpMarkedPairMarginPath i j p)) (t : Time) :
    Tendsto (fun n => hpStoppedMarkedResidual s (ε n) k i j T d t (pN n))
      atTop (𝓝 (hpStoppedMarkedResidual s 0 k i j T d t p)) := by
  let τn (n : ℕ) := hpPairExit i j T d (pN n)
  let τ := hpPairExit i j T d p
  let Dn (n : ℕ) (r : Time) := hpJetDrift s (ε n) k (pN n r)
  let D (r : Time) := hpJetDrift s 0 k (p r)
  have hτ : Tendsto τn atTop (𝓝 τ) := tendsto_hpPairExit_of_continuousAt i j T d pN p hp hClock
  have hτT (n : ℕ) : τn n ≤ T := ISDE.cappedDownwardHitTime_le_cap _ _ _
  have ht : Tendsto (fun n => min t (τn n)) atTop (𝓝 (min t τ)) := tendsto_const_nhds.min hτ
  have hF : Tendsto (fun n => pN n (min t (τn n))) atTop (𝓝 (p (min t τ))) :=
    continuous_eval.continuousAt.tendsto.comp (hp.prodMk_nhds ht)
  have hG : Tendsto (fun n => pN n 0) atTop (𝓝 (p 0)) :=
    (continuous_eval_const 0).continuousAt.tendsto.comp hp
  have hY : Tendsto (fun n => hpMarkedValue k (pN n (min t (τn n)))) atTop (𝓝 (hpMarkedValue k (p (min t τ)))) :=
    (continuous_hpMarkedValue k).continuousAt.tendsto.comp hF
  have hY0 : Tendsto (fun n => hpMarkedValue k (pN n 0)) atTop (𝓝 (hpMarkedValue k (p 0))) :=
    (continuous_hpMarkedValue k).continuousAt.tendsto.comp hG
  have hObs : TendstoUniformlyOn Dn D atTop (Icc 0 T) ∧
      (∀ᶠ n in atTop, ContinuousOn (Dn n) (Icc 0 T)) ∧ ContinuousOn D (Icc 0 T) :=
    hpScaledDriftJet_compactPrefix_of_paths s k T pN p ε 0 hp hε
      (fun r _ => mem_hpMarkedJetChart_of_labels 0 k (p r) (hA.1 r))
  have hU := tendstoUniformlyOn_timeIntegral_of_eventually_continuousOn T hObs.1 hObs.2.1 hObs.2.2
  have hD : Continuous D := continuous_hpMarkedJetPath_at_labels s k p hA
  have hI : Continuous (timeIntegral D) :=
    (intervalIntegral.continuous_primitive
      (fun a b => (hD.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp NNReal.continuous_coe
  have hPrim : Tendsto (fun n => timeIntegral (Dn n) (min t (τn n))) atTop (𝓝 (timeIntegral D (min t τ))) :=
    ISDE.tendsto_eval_min_of_uniformOn_prefix hτT hτ hI hU t
  exact (hY.sub hY0).sub hPrim

/-- The stopped residual at the first marked particle converges at every
continuous capped pair level on a path satisfying Assumption 1.7. -/
theorem tendsto_hpStoppedMarkedResidual (s : ℂ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (pN : ℕ → Path (LP (1/2))) (p : Path (LP (1/2))) (hp : Tendsto pN atTop (𝓝 p))
    {roots : Time → ZeroIndex → ℝ} (hA : obeysAssumption17 p roots) (i j : ZeroIndex)
    (T : Time) (d : ℝ)
    (hClock : ContinuousAt (ISDE.cappedDownwardHitTime T d) (hpMarkedPairMarginPath i j p)) (t : Time) :
    Tendsto (fun n => hpStoppedMarkedResidual s (ε n) i i j T d t (pN n))
      atTop (𝓝 (hpStoppedMarkedResidual s 0 i i j T d t p)) :=
  tendsto_hpStoppedMarkedResidual_at_label s ε hε pN p hp hA i i j T d hClock t

set_option maxHeartbeats 800000 in
private theorem tendsto_hpMarkedBracket_at_times (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (i j : ZeroIndex) (pN : ℕ → Path (LP (1/2))) (p : Path (LP (1/2))) (hp : Tendsto pN atTop (𝓝 p))
    (tN : ℕ → Time) (t : Time) (ht : Tendsto tN atTop (𝓝 t)) :
    Tendsto (fun n => hpMarkedBracket (ε n) i j (tN n) (pN n)) atTop (𝓝 (hpMarkedBracket 0 i j t p)) := by
  by_cases hij : i = j
  · let qN (n : ℕ) := (ContinuousMap.const Time (ε n)).prodMk (pN n)
    let q := (ContinuousMap.const Time (0 : ℝ)).prodMk p
    have hQ : Tendsto qN atTop (𝓝 q) :=
      ContinuousMap.continuous_prodMk_const.continuousAt.tendsto.comp (hε.prodMk_nhds hp)
    let A (v : ℝ × LP (1/2)) := (hpMarkedValue i v.2)^2 + v.1^2
    have hA : Continuous A := (((continuous_hpMarkedValue i).comp continuous_snd).pow 2).add (continuous_fst.pow 2)
    have hB : Continuous (fun w : Path (ℝ × LP (1/2)) × Time => 2 * timeIntegral (fun r => A (w.1 r)) w.2) :=
      (continuous_path_timeIntegral hA).const_mul 2
    have hJ := (hB.continuousAt (x := (q,t))).tendsto.comp (hQ.prodMk_nhds ht)
    rw [show (fun n => hpMarkedBracket (ε n) i j (tN n) (pN n)) = fun n =>
      2 * timeIntegral (fun r => A (qN n r)) (tN n) from funext (fun n => by
        simp only [hpMarkedBracket, ite_eq_left hij]
        rfl)]
    rw [show hpMarkedBracket 0 i j t p = 2 * timeIntegral (fun r => A (q r)) t from by
      simp only [hpMarkedBracket, ite_eq_left hij]
      rfl]
    exact hJ
  · simp only [hpMarkedBracket, ite_eq_right hij]
    exact tendsto_const_nhds

/-- The stopped bracket-compensated product converges along the same path
sequence and at the same capped pair level as the first test. -/
theorem tendsto_hpStoppedMarkedCompensated (s : ℂ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (pN : ℕ → Path (LP (1/2))) (p : Path (LP (1/2))) (hp : Tendsto pN atTop (𝓝 p))
    {roots : Time → ZeroIndex → ℝ} (hA : obeysAssumption17 p roots) (i j : ZeroIndex)
    (T : Time) (d : ℝ)
    (hClock : ContinuousAt (ISDE.cappedDownwardHitTime T d) (hpMarkedPairMarginPath i j p)) (t : Time) :
    Tendsto (fun n => hpStoppedMarkedCompensated s (ε n) i j T d t (pN n))
      atTop (𝓝 (hpStoppedMarkedCompensated s 0 i j T d t p)) := by
  let τn (n : ℕ) := hpPairExit i j T d (pN n)
  let τ := hpPairExit i j T d p
  have hτ : Tendsto τn atTop (𝓝 τ) := tendsto_hpPairExit_of_continuousAt i j T d pN p hp hClock
  have ht : Tendsto (fun n => min t (τn n)) atTop (𝓝 (min t τ)) := tendsto_const_nhds.min hτ
  have hi := tendsto_hpStoppedMarkedResidual_at_label s ε hε pN p hp hA i i j T d hClock t
  have hj := tendsto_hpStoppedMarkedResidual_at_label s ε hε pN p hp hA j i j T d hClock t
  exact (hi.mul hj).sub (tendsto_hpMarkedBracket_at_times ε hε i j pN p hp _ _ ht)

end GLNSpde
