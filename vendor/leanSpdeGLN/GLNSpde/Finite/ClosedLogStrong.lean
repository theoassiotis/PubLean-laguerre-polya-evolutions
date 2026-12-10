module

public import GLNSpde.Finite.ClosedLogRestart
public import GLNSpde.Finite.StrictGLStrong

/-! The adapted log solution from a tied positive initial row. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal Topology Classical

namespace GLNSpde
open Draft

variable {n : ℕ} {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration Time m} {B : Fin n → Ω → Path ℝ}

private theorem measurableSet_cauchyRows {f : ℕ → Ω → ClosedLogRow n}
    (hf : ∀ k, Measurable (f k)) : MeasurableSet {ω | CauchySeq (fun k => f k ω)} := by
  have he : {ω | CauchySeq (fun k => f k ω)} =
      ⋂ e : ℕ, ⋃ N : ℕ, ⋂ k : ℕ, ⋂ _ : N ≤ k,
        {ω | dist (f k ω) (f N ω) < (1 : ℝ) / ((e : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.cauchySeq_iff']
    constructor
    · intro h e
      exact h _ (by positivity)
    · intro h ε hε
      obtain ⟨e, he⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h e
      exact ⟨N, fun k hk => (hN k hk).trans he⟩
  rw [he]
  exact MeasurableSet.iInter fun e => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt ((hf k).dist (hf N)) measurable_const

def strictLogApproxStrongEval (θ : ℝ) (a : ClosedLogRow n)
    (B : Fin n → Ω → Path ℝ) (k : ℕ) (t : Time) (ω : Ω) : ClosedLogRow n :=
  strictToClosedLogRow (strictLogStrongEval θ (strictLogRowApprox a.val a.property k) B t ω)

/-- A causal limit of the strict processes on the prescribed Brownian basis.
Each evaluation depends only on the noise prefix through its time. -/
def closedLogStrongEval (θ : ℝ) (a : ClosedLogRow n)
    (B : Fin n → Ω → Path ℝ) (t : Time) (ω : Ω) : ClosedLogRow n :=
  letI : Nonempty (ClosedLogRow n) := ⟨a⟩
  if CauchySeq (fun k => strictLogApproxStrongEval θ a B k t ω) then
    limUnder atTop (fun k => strictLogApproxStrongEval θ a B k t ω)
  else a

theorem closedLogStrongEval_adapted (hB : isBrownianFamily P F B) (θ : ℝ) (a : ClosedLogRow n) :
    StronglyAdapted F (closedLogStrongEval θ a B) := by
  intro t
  let : MeasurableSpace Ω := F t
  let f (k : ℕ) := strictLogApproxStrongEval θ a B k t
  have hf (k : ℕ) : Measurable (f k) :=
    (continuous_subtype_val.subtype_mk _).measurable.comp
      (strictLogStrongEval_adapted hB θ (strictLogRowApprox a.val a.property k) t).measurable
  have hc := measurableSet_cauchyRows hf
  apply Measurable.stronglyMeasurable
  apply measurable_of_tendsto_metrizable (f := fun k => Set.piecewise {ω | CauchySeq (fun j => f j ω)}
    (f k) (fun _ => a)) (fun k => (hf k).piecewise hc measurable_const)
  apply tendsto_pi_nhds.mpr
  intro ω
  by_cases hw : CauchySeq (fun k => f k ω)
  · let : Nonempty (ClosedLogRow n) := ⟨a⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hw
    simpa only [closedLogStrongEval, ← show ∀ k, f k = strictLogApproxStrongEval θ a B k t from fun _ => rfl,
      piecewise, mem_ofPred_eq, ite_eq_left hw, hy.limUnder_eq] using hy
  · simpa only [closedLogStrongEval, ← show ∀ k, f k = strictLogApproxStrongEval θ a B k t from fun _ => rfl,
      piecewise, mem_ofPred_eq, ite_eq_right hw] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a))

theorem closedLogStrongEval_eq_of_noise (θ : ℝ) (a : ClosedLogRow n)
    (ω : Ω) (hw : jointBrownianLogPath B ω ∈ closedLogNoiseSet θ a.val a.property) (t : Time) :
    closedLogStrongEval θ a B t ω = closedLogStateSolution θ a (jointBrownianLogPath B ω) t := by
  let w : ClosedLogNoiseSpace θ a.val a.property := ⟨jointBrownianLogPath B ω, hw⟩
  have he (k : ℕ) :
      (strictLogApproxStrongEval θ a B k t ω).val = closedLogApproxPath θ a.val a.property k w t := by
    let x := strictLogRowApprox a.val a.property k
    obtain ⟨p, hp⟩ := mem_iInter.mp hw k
    change (strictLogStrongEval θ x B t ω).val = (totalCanonicalLogReadout θ x (jointBrownianLogPath B ω)).val.val t
    rw [strictLogStrongEval, ← hp, totalCanonicalLogPrefixReadout_noise, totalCanonicalLogReadout_noise]
    change (clipContinuousPath t p.val.val) t = p.val.val t
    rw [clipContinuousPath_apply, min_self]
  have hT : Tendsto (fun k => strictLogApproxStrongEval θ a B k t ω) atTop
      (𝓝 (closedLogStateSolution θ a (jointBrownianLogPath B ω) t)) := by
    apply Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr
    simp only [Function.comp_def, he]
    have hh : (closedLogStateSolution θ a (jointBrownianLogPath B ω) t).val =
        closedLogLimitPath θ a.val a.property w t := by
      change closedLogSolutionMap θ a (jointBrownianLogPath B ω) t = _
      rw [closedLogSolutionMap, dite_eq_left hw]
    rw [hh]
    exact (closedLogLimitPath_uniform θ a.val a.property w).tendsto_at t
  let : Nonempty (ClosedLogRow n) := ⟨a⟩
  rw [closedLogStrongEval, ite_eq_left hT.cauchySeq, hT.limUnder_eq]

variable [IsProbabilityMeasure P]

theorem jointBrownianLogPath_closedLogNoiseSet_ae (hB : isBrownianFamily P F B) (θ : ℝ)
    (a : ClosedLogRow n) :
    ∀ᵐ ω ∂P, jointBrownianLogPath B ω ∈ closedLogNoiseSet θ a.val a.property := by
  apply ae_of_ae_map (measurable_jointBrownianLogPath hB.1).aemeasurable
  rw [jointBrownianLogPath_map hB]
  exact closedLogNoiseSet_full θ a.val a.property

/-- The coupled limit solves the additive logarithmic system on the same
Brownian basis, with an integrable drift through the tied start and strict
order at every positive time on one event. -/
theorem closedLogStrongEval_equation (hB : isBrownianFamily P F B) (θ : ℝ)
    (a : ClosedLogRow n) :
    ∀ᵐ ω ∂P, Continuous (fun t => closedLogStrongEval θ a B t ω) ∧
      (∀ t : Time, 0 < t → StrictMono (closedLogStrongEval θ a B t ω).val) ∧
      ∀ (i : Fin n) (t : Time),
        IntervalIntegrable (fun r : ℝ => glLogParticleDrift θ (closedLogStrongEval θ a B r.toNNReal ω).val i)
          volume 0 (t : ℝ) ∧
        (closedLogStrongEval θ a B t ω).val i - a.val i -
          timeIntegral (fun r => glLogParticleDrift θ (closedLogStrongEval θ a B r ω).val i) t =
            B i ω t - B i ω 0 := by
  have hLaw : P.map (fun ω => closedLogStateSolution θ a (jointBrownianLogPath B ω)) =
      (closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))) := by
    change P.map (closedLogStateSolution θ a ∘ jointBrownianLogPath B) = _
    rw [← Measure.map_map (closedLogStateSolution_measurable θ a)
      (measurable_jointBrownianLogPath hB.1), jointBrownianLogPath_map hB]
    rfl
  have hStrict := closedLogStatePathLaw_ae_strict_after_zero θ a
  rw [← hLaw] at hStrict
  have hm := (closedLogStateSolution_measurable θ a).comp (measurable_jointBrownianLogPath hB.1)
  filter_upwards [jointBrownianLogPath_closedLogNoiseSet_ae hB θ a,
    ae_of_ae_map hm.aemeasurable hStrict] with ω hw hs
  simp_rw [closedLogStrongEval_eq_of_noise θ a ω hw]
  refine ⟨(closedLogStateSolution θ a _).continuous, hs, ?_⟩
  let w : ClosedLogNoiseSpace θ a.val a.property := ⟨jointBrownianLogPath B ω, hw⟩
  have he (t : Time) : (closedLogStateSolution θ a (jointBrownianLogPath B ω) t).val =
      closedLogLimitPath θ a.val a.property w t := by
    change closedLogSolutionMap θ a (jointBrownianLogPath B ω) t = _
    rw [closedLogSolutionMap, dite_eq_left hw]
  change (∀ t : Time, 0 < t → StrictMono (closedLogStateSolution θ a (jointBrownianLogPath B ω) t).val) at hs
  intro i t
  simp_rw [he] at hs ⊢
  exact ⟨closedLogLimitPath_glLogParticleDrift_integrable θ a.val a.property w i t,
    closedLogLimitPath_equation_of_strict_after_zero θ a.val a.property w i t
      (fun u hu => hs u hu.1)⟩

end GLNSpde
