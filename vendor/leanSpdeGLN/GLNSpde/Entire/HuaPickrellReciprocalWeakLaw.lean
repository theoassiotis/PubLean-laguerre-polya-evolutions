import GLNSpde.Entire.HuaPickrellReciprocalWindows
import GLNSpde.Entire.HuaPickrellReciprocalGraph

/-! The conditional reciprocal-zero martingale problem gives exactly the
weak equation of Proposition 1.8 on the canonical joint graph. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval NNReal Topology
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde
open Draft

/-- The reciprocal coordinate path on the actual joint graph. -/
def huaPickrellReciprocalParticlePath (i : ZeroIndex) (p : Path (LP (1/2))) : Path ℝ :=
  ⟨fun t => (huaPickrellReciprocalGraphPath p t).2 i,
    ((continuous_apply i).comp continuous_snd).comp (huaPickrellReciprocalGraphPath p).continuous⟩

private def scaledReciprocalDiffusionPath {Ω : Type} (y : ZeroIndex → Ω → Path ℝ)
    (i : ZeroIndex) (w : Ω) : Path ℝ :=
  ⟨fun t => Real.sqrt 2 * y i w t, (y i w).continuous.const_mul _⟩

private theorem reciprocalNoiseBracket_sqrt_two {Ω : Type}
    (y : ZeroIndex → Ω → Path ℝ) (i j : ZeroIndex) (t : Time) (w : Ω) :
    reciprocalNoiseBracket (scaledReciprocalDiffusionPath y) i j t w =
      if i = j then 2 * timeIntegral (fun r => y i w r ^ 2) t else 0 := by
  have he : reciprocalNoiseBracket (scaledReciprocalDiffusionPath y) i j t w =
      ISDE.stoppedDiagonalCovariance (fun i r w => Real.sqrt 2 * y i w r) (fun _ => t) i j t w := by
    simp only [reciprocalNoiseBracket, timeIntegral, ISDE.stoppedDiagonalCovariance, min_self]
    rfl
  rw [he, hpStoppedReciprocalCovariance_eq, min_self]

/-- The signed local-martingale tests with the physical scale two give
a single Brownian family for both branches of the reciprocal zeros. -/
theorem exists_hpBrownianFamily_of_reciprocalLocalTests
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F₀ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (J y : ZeroIndex → Ω → Path ℝ)
    (hJ : ∀ i, StronglyAdapted (relativeFiltration P F₀) (fun t w => J i w t))
    (hJ₀ : ∀ᵐ w ∂P, ∀ i, J i w 0 = 0)
    (hy : ∀ i, StronglyAdapted (relativeFiltration P F₀) (fun t w => y i w t))
    (hSign : ∀ᵐ w ∂P, ∀ i t, 0 < hpReciprocalSign i * y i w t)
    (hLocal : ∀ i, isLocalMartingale P (relativeFiltration P F₀) (fun t w => J i w t))
    (hComp : ∀ i j, isLocalMartingale P (relativeFiltration P F₀)
      (fun t w => J i w t * J j w t -
        if i = j then 2 * timeIntegral (fun r => y i w r ^ 2) t else 0)) :
    ∃ B : ZeroIndex → Ω → Path ℝ, isBrownianFamily P (relativeFiltration P F₀) B ∧
      ∀ i t, TendstoInMeasure P
        (fun n => Draft.itoSum (fun r w => Real.sqrt 2 * y i w r) (fun r w => B i w r) t n)
        atTop (fun w => J i w t) := by
  let e := Equiv.natSumNatEquivNat
  let σ := scaledReciprocalDiffusionPath y
  have he (i j : ℕ) : i = j ↔ e.symm i = e.symm j :=
    ⟨congrArg e.symm, fun hij => e.symm.injective hij⟩
  have hs : ∀ᵐ w ∂P, ∀ i t, 0 < hpReciprocalSign (e.symm i) * σ (e.symm i) w t := by
    filter_upwards [hSign] with w hw i t
    change 0 < hpReciprocalSign (e.symm i) * (Real.sqrt 2 * y (e.symm i) w t)
    rw [mul_left_comm]
    exact mul_pos (by positivity) (hw (e.symm i) t)
  have hC (i j : ℕ) : isLocalMartingale P (relativeFiltration P F₀)
      (fun t w => J (e.symm i) w t * J (e.symm j) w t -
        reciprocalNoiseBracket (fun k => σ (e.symm k)) i j t w) := by
    have ho (t : Time) (w : Ω) :
        reciprocalNoiseBracket (fun k => σ (e.symm k)) i j t w =
          reciprocalNoiseBracket σ (e.symm i) (e.symm j) t w := by
      simp only [reciprocalNoiseBracket, he i j]
    simp_rw [ho, show ∀ t w, reciprocalNoiseBracket σ (e.symm i) (e.symm j) t w =
      if e.symm i = e.symm j then 2 * timeIntegral (fun r => y (e.symm i) w r ^ 2) t else 0
      from fun t w => reciprocalNoiseBracket_sqrt_two y (e.symm i) (e.symm j) t w]
    exact hComp (e.symm i) (e.symm j)
  obtain ⟨W, hW, hRep⟩ := exists_brownianFamily_of_signedReciprocalLocalTests P F₀
    (fun i => J (e.symm i)) (fun i => σ (e.symm i)) (fun i => hpReciprocalSign (e.symm i))
    (fun i => hpReciprocalSign_abs (e.symm i)) (fun i => hJ (e.symm i))
    (hJ₀.mono fun _ hw i => hw (e.symm i)) (fun i t => (hy (e.symm i) t).const_mul _)
    hs (fun i => hLocal (e.symm i)) hC
  refine ⟨fun i => W (e i), isBrownianFamily_precomp hW e e.injective, fun i t => ?_⟩
  change TendstoInMeasure P
    (fun n => Draft.itoSum (fun r w => σ i w r) (fun r w => W (e i) w r) t n)
    atTop (fun w => J i w t)
  simpa only [Equiv.symm_apply_apply] using hRep (e i) t

private theorem huaPickrellReciprocalGraphEval_measurable (t : Time) :
    Measurable[pathFiltration t] (fun p : Path (LP (1/2)) => huaPickrellReciprocalGraphPath p t) := by
  let D (f : LP (1/2)) := huaPickrellReciprocalGraphPath (ContinuousMap.const Time f) t
  have hc : Continuous (fun f : LP (1/2) => ContinuousMap.const Time f) :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
  have hD : Continuous D :=
    (continuous_eval_const t).comp (continuous_huaPickrellReciprocalGraphPath.comp hc)
  have he : (fun p : Path (LP (1/2)) => huaPickrellReciprocalGraphPath p t) = fun p => D (p t) := by
    funext p
    rfl
  rw [he]
  exact hD.measurable.comp (pathFiltration_measurable_eval t t le_rfl)

/-- The signed local-martingale tests and integrable drift identify the
weak equation on the canonical joint path law. The drift parameter permits
both the equation (70) and its version after removing the excess term. -/
theorem huaPickrellReciprocalGraph_solvesSDE_of_localTests
    (b : HpJointState (1/2) → ZeroIndex → ℝ) (μ : PathLaw (LP (1/2)))
    (hAss : assumption17 μ) (J : ZeroIndex → Path (LP (1/2)) → Path ℝ)
    (hJ : ∀ i, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => J i p t))
    (hInt : ∀ᵐ p ∂μ.toMeasure, ∀ i (t : ℝ),
      IntervalIntegrable (fun r => b (huaPickrellReciprocalGraphPath p r.toNNReal) i)
        volume 0 t)
    (hResidual : ∀ᵐ p ∂μ.toMeasure, ∀ i t,
      J i p t = huaPickrellReciprocalParticlePath i p t - huaPickrellReciprocalParticlePath i p 0 -
        timeIntegral (fun r => b (huaPickrellReciprocalGraphPath p r) i) t)
    (hLocal : ∀ i, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (fun t p => J i p t))
    (hComp : ∀ i j, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (fun t p => J i p t * J j p t -
        if i = j then 2 * timeIntegral (fun r => huaPickrellReciprocalParticlePath i p r ^ 2) t else 0)) :
    solvesSDE (μ.map huaPickrellReciprocalGraphPath) Prod.snd
      (fun v i => Real.sqrt 2 * v.2 i) b := by
  let P := μ.toMeasure
  let F := relativeFiltration P pathFiltration
  let Y := huaPickrellReciprocalGraphPath
  let y := huaPickrellReciprocalParticlePath
  have hYa (t : Time) : Measurable[F t] (fun p => Y p t) :=
    (huaPickrellReciprocalGraphEval_measurable t).mono
      (le_relativeCompletion P _ (pathFiltration.le t)) le_rfl
  have hy (i : ZeroIndex) : StronglyAdapted F (fun t p => y i p t) := by
    intro t
    exact (((continuous_apply i).comp continuous_snd).measurable.comp (hYa t)).stronglyMeasurable
  have hJ₀ : ∀ᵐ p ∂P, ∀ i, J i p 0 = 0 := by
    filter_upwards [hResidual] with p hp i
    simpa [timeIntegral] using hp i 0
  have hSign : ∀ᵐ p ∂P, ∀ i t, 0 < hpReciprocalSign i * y i p t := by
    obtain ⟨roots, hRoots⟩ := hAss
    filter_upwards [hRoots] with p hp i t
    have he : y i p t = (roots p t i)⁻¹ :=
      signedParticle_eq_inv_labelsSignedZeros (hp.1 t) i
    rw [he, hpReciprocalSign_mul_inv_eq_abs hp]
    apply abs_pos.mpr
    cases i with
    | inl i => exact inv_ne_zero ((hp.1 t).2.1 i).ne
    | inr i => exact inv_ne_zero ((hp.1 t).2.2.2.1 i).ne'
  obtain ⟨B, hB, hRep⟩ := exists_hpBrownianFamily_of_reciprocalLocalTests P pathFiltration
    J y hJ hJ₀ hy hSign hLocal hComp
  refine ⟨Path (LP (1/2)), inferInstance, μ, F, Y, B, continuous_huaPickrellReciprocalGraphPath.measurable,
    rfl, ?_, ?_, hB, hInt, ?_⟩
  · intro t
    let m : MeasurableSpace (HpJointState (1/2)) := inferInstance
    have hm : m = borel (HpJointState (1/2)) := @BorelSpace.measurable_eq _ _ m inferInstance
    exact hm ▸ hYa t
  · intro i t
    exact (hy i t).measurable
  · intro i t
    exact (hRep i t).congr (fun _ => EventuallyEq.rfl)
      (hResidual.mono fun _ hp => hp i t)

/-- The compensated local-martingale tests for the drift in Proposition
1.8 identify the joint law and its weak equation. -/
theorem huaPickrellReciprocalWeakLaw_of_localTests (s : ℂ) (μ : PathLaw (LP (1/2)))
    (hAss : assumption17 μ) (J : ZeroIndex → Path (LP (1/2)) → Path ℝ)
    (hJ : ∀ i, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => J i p t))
    (hInt : ∀ᵐ p ∂μ.toMeasure, ∀ i (t : ℝ),
      IntervalIntegrable (fun r => hpJointDrift s (huaPickrellReciprocalGraphPath p r.toNNReal) i)
        volume 0 t)
    (hResidual : ∀ᵐ p ∂μ.toMeasure, ∀ i t,
      J i p t = huaPickrellReciprocalParticlePath i p t - huaPickrellReciprocalParticlePath i p 0 -
        timeIntegral (fun r => hpJointDrift s (huaPickrellReciprocalGraphPath p r) i) t)
    (hLocal : ∀ i, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (fun t p => J i p t))
    (hComp : ∀ i j, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (fun t p => J i p t * J j p t -
        if i = j then 2 * timeIntegral (fun r => huaPickrellReciprocalParticlePath i p r ^ 2) t else 0)) :
    ∃ ν : PathLaw (HpJointState (1/2)),
      graphLaw (fun p q => ∃ roots, obeysAssumption17 p roots ∧
        ∀ t, (q t).1 = p t ∧ ∀ i, (q t).2 i = (roots t i)⁻¹) μ ν ∧
      solvesSDE ν Prod.snd (fun v i => Real.sqrt 2 * v.2 i) (hpJointDrift s) :=
  ⟨μ.map huaPickrellReciprocalGraphPath, huaPickrellReciprocalGraphLaw μ hAss,
    huaPickrellReciprocalGraph_solvesSDE_of_localTests (hpJointDrift s) μ
      hAss J hJ hInt hResidual hLocal hComp⟩

end GLNSpde
