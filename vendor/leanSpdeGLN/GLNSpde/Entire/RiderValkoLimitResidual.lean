module

public import GLNSpde.Entire.PositivePathLimit
public import GLNSpde.Finite.RiderValkoItoLaw
public import GLNSpde.Entire.HPLimitTransfer

/-! A fixed continuous residual on the augmented inverse-rank/LP state.
At inverse rank zero it is exactly the limiting Rider–Valkó SPDE residual. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace GLNSpde

open Draft

abbrev RVApproxState := ℝ × LPPlus

 
noncomputable def rvLimitApproxDrift (u : ℝ) (ν : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  rvDrift ν f z + (u : ℂ) * z ^ 2 / 2 * deriv f z

theorem rvLimitApproxDrift_rank (n : ℕ) (ν : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    rvLimitApproxDrift (1 / (n : ℝ)) ν f z = finiteRVDrift n ν f z := by
  unfold rvLimitApproxDrift finiteRVDrift
  push_cast
  ring

@[simp] theorem rvLimitApproxDrift_zero (ν : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    rvLimitApproxDrift 0 ν f z = rvDrift ν f z := by simp [rvLimitApproxDrift]

noncomputable def rvLimitApproxDriftEntire (ν : ℝ) (q : ℝ × Entire) : Entire := by
  have hf := q.2.2
  have hd := (entireDeriv q.2).2
  have hdd := (entireDeriv (entireDeriv q.2)).2
  have h : Differentiable ℂ (rvLimitApproxDrift q.1 ν q.2.1) := by
    unfold rvLimitApproxDrift rvDrift deriv₂
    fun_prop
  exact ⟨⟨_, h.continuous⟩, h⟩

theorem continuous_rvLimitApproxDriftEntire (ν : ℝ) : Continuous (rvLimitApproxDriftEntire ν) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × Entire) × ℂ => rvLimitApproxDrift p.1.1 ν p.1.2.1 p.2)
  have hf : Continuous (fun p : (ℝ × Entire) × ℂ => p.1.2) := continuous_snd.comp continuous_fst
  have hz : Continuous (fun p : (ℝ × Entire) × ℂ => p.2) := continuous_snd
  have h₀ : Continuous (fun p : (ℝ × Entire) × ℂ => p.1.2.1 p.2) :=
    continuous_entire_eval.comp (hf.prodMk hz)
  have h₁ : Continuous (fun p : (ℝ × Entire) × ℂ => deriv p.1.2.1 p.2) :=
    continuous_entire_eval.comp ((continuous_entireDeriv.comp hf).prodMk hz)
  have h₂ : Continuous (fun p : (ℝ × Entire) × ℂ => deriv (deriv p.1.2.1) p.2) :=
    continuous_entire_eval.comp
      (((continuous_entireDeriv.comp continuous_entireDeriv).comp hf).prodMk hz)
  have hu : Continuous (fun p : (ℝ × Entire) × ℂ => (p.1.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)
  unfold rvLimitApproxDrift rvDrift deriv₂
  fun_prop

noncomputable def rvLimitAugDriftPath (ν : ℝ) (p : Path RVApproxState) : Path Entire :=
  (⟨fun q : RVApproxState => rvLimitApproxDriftEntire ν (q.1, q.2.1),
    (continuous_rvLimitApproxDriftEntire ν).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩ :
      C(RVApproxState, Entire)).comp p

theorem continuous_rvLimitAugDriftPath (ν : ℝ) : Continuous (rvLimitAugDriftPath ν) :=
  ContinuousMap.continuous_postcomp _

noncomputable def rvLimitAugResidualAt (ν : ℝ) (p : Path RVApproxState) (t : Time) : Entire := by
  let q := entireTimeIntegral (rvLimitAugDriftPath ν p) t
  have hd : Differentiable ℂ (fun z => (p t).2.1.1 z - (p 0).2.1.1 z - q.1 z) :=
    (((p t).2.1.2).sub (p 0).2.1.2).sub q.2
  exact ⟨⟨_, hd.continuous⟩, hd⟩

theorem rvLimitAugResidualAt_eval (ν : ℝ) (p : Path RVApproxState) (t : Time) (z : ℂ) :
    (rvLimitAugResidualAt ν p t).1 z = (p t).2.1.1 z - (p 0).2.1.1 z -
      timeIntegral (fun r => rvLimitApproxDrift (p r).1 ν (p r).2.1.1 z) t := rfl

theorem continuous_rvLimitAugResidualAt (ν : ℝ) :
    Continuous (fun q : Path RVApproxState × Time => rvLimitAugResidualAt ν q.1 q.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun q : Path RVApproxState × Time =>
    (q.1 q.2).2.1.1 - (q.1 0).2.1.1 - (entireTimeIntegral (rvLimitAugDriftPath ν q.1) q.2).1)
  have he (g : Path RVApproxState × Time → Time) (hg : Continuous g) :
      Continuous (fun q : Path RVApproxState × Time => (q.1 (g q)).2.1.1) :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).comp
      (continuous_eval.comp (continuous_fst.prodMk hg))
  have hi : Continuous (fun q : Path RVApproxState × Time =>
      (entireTimeIntegral (rvLimitAugDriftPath ν q.1) q.2).1) :=
    continuous_subtype_val.comp (continuous_entireTimeIntegral.comp
      (((continuous_rvLimitAugDriftPath ν).comp continuous_fst).prodMk continuous_snd))
  exact ((he _ continuous_snd).sub (he _ continuous_const)).sub hi

noncomputable def rvLimitAugResidualPath (ν : ℝ) (p : Path RVApproxState) : Path Entire :=
  ⟨rvLimitAugResidualAt ν p,
    Continuous.comp (g := fun q : Path RVApproxState × Time => rvLimitAugResidualAt ν q.1 q.2)
      (f := fun t : Time => (p, t)) (continuous_rvLimitAugResidualAt ν) (continuous_const.prodMk continuous_id)⟩

theorem continuous_rvLimitAugResidualPath (ν : ℝ) : Continuous (rvLimitAugResidualPath ν) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_rvLimitAugResidualAt ν)

theorem rvLimitAugResidualPath_eval (ν : ℝ) (p : Path RVApproxState) (t : Time) (z : ℂ) :
    (rvLimitAugResidualPath ν p t).1 z = (p t).2.1.1 z - (p 0).2.1.1 z -
      timeIntegral (fun r => rvLimitApproxDrift (p r).1 ν (p r).2.1.1 z) t := rfl

theorem rvLimitAugResidualPath_zero (ν : ℝ) (p : Path RVApproxState) (z : ℂ) :
    (rvLimitAugResidualPath ν p 0).1 z = 0 := by rw [rvLimitAugResidualPath_eval]; simp [timeIntegral]

theorem continuous_rvLimitAugDrift_eval (ν : ℝ) (z : ℂ) :
    Continuous (fun q : RVApproxState => rvLimitApproxDrift q.1 ν q.2.1.1 z) :=
  (continuous_eval_const z).comp (continuous_subtype_val.comp
    ((continuous_rvLimitApproxDriftEntire ν).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))

theorem measurable_rvLimitAugResidual_eval (ν : ℝ) (z : ℂ) (t : Time) :
    Measurable[pathFiltration t] (fun p : Path RVApproxState => (rvLimitAugResidualPath ν p t).1 z) := by
  simp_rw [rvLimitAugResidualPath_eval]
  have he (r : Time) (hr : r ≤ t) : Measurable[pathFiltration t]
      (fun p : Path RVApproxState => (p r).2.1.1 z) :=
    ((continuous_eval_const z).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))).measurable.comp (pathFiltration_measurable_eval r t hr)
  exact ((he t le_rfl).sub (he 0 bot_le)).sub
    (pathFiltration_measurable_timeIntegral (continuous_rvLimitAugDrift_eval ν z) t)

noncomputable def rvLimitAugBracketValue (z w : ℂ) (q : RVApproxState) : ℂ :=
  covariationDensity q.2.1.1 z w

theorem continuous_rvLimitAugBracketValue (z w : ℂ) : Continuous (rvLimitAugBracketValue z w) := by
  have hf : Continuous (fun q : RVApproxState => q.2.1) := continuous_subtype_val.comp continuous_snd
  exact continuous_covariationDensity_entire.comp (hf.prodMk (show Continuous (fun _ : RVApproxState => (z, w)) from continuous_const))

noncomputable def rvLimitAugCompensatedBracket (ν : ℝ) (z w : ℂ) (t : Time) (p : Path RVApproxState) : ℂ :=
  (rvLimitAugResidualPath ν p t).1 z * (rvLimitAugResidualPath ν p t).1 w -
    timeIntegral (fun r => rvLimitAugBracketValue z w (p r)) t

theorem continuous_rvLimitAugResidual_eval (ν : ℝ) (z : ℂ) :
    Continuous (fun q : Path RVApproxState × Time => (rvLimitAugResidualPath ν q.1 q.2).1 z) :=
  (continuous_eval_const z).comp (continuous_subtype_val.comp (continuous_rvLimitAugResidualAt ν))

theorem continuous_rvLimitAugCompensatedBracket (ν : ℝ) (z w : ℂ) :
    Continuous (fun q : Path RVApproxState × Time => rvLimitAugCompensatedBracket ν z w q.2 q.1) :=
  ((continuous_rvLimitAugResidual_eval ν z).mul (continuous_rvLimitAugResidual_eval ν w)).sub
    (continuous_path_timeIntegral (continuous_rvLimitAugBracketValue z w))

theorem measurable_rvLimitAugCompensatedBracket (ν : ℝ) (z w : ℂ) (t : Time) :
    Measurable[pathFiltration t] (rvLimitAugCompensatedBracket ν z w t) :=
  ((measurable_rvLimitAugResidual_eval ν z t).mul (measurable_rvLimitAugResidual_eval ν w t)).sub
    (pathFiltration_measurable_timeIntegral (continuous_rvLimitAugBracketValue z w) t)

theorem rvLimitAugCompensatedBracket_zero (ν : ℝ) (z w : ℂ) (p : Path RVApproxState) :
    rvLimitAugCompensatedBracket ν z w 0 p = 0 := by
  simp [rvLimitAugCompensatedBracket, rvLimitAugResidualPath_zero, timeIntegral]

theorem continuous_rvLimitAugResidual_path (ν : ℝ) (z : ℂ) (p : Path RVApproxState) :
    Continuous (fun t => (rvLimitAugResidualPath ν p t).1 z) :=
  Continuous.comp (g := fun q : Path RVApproxState × Time => (rvLimitAugResidualPath ν q.1 q.2).1 z)
    (f := fun t : Time => (p, t)) (continuous_rvLimitAugResidual_eval ν z)
      (continuous_const.prodMk continuous_id)

theorem continuous_rvLimitAugCompensatedBracket_path (ν : ℝ) (z w : ℂ) (p : Path RVApproxState) :
    Continuous (fun t => rvLimitAugCompensatedBracket ν z w t p) :=
  Continuous.comp (g := fun q : Path RVApproxState × Time => rvLimitAugCompensatedBracket ν z w q.2 q.1)
    (f := fun t : Time => (p, t)) (continuous_rvLimitAugCompensatedBracket ν z w)
      (continuous_const.prodMk continuous_id)

/-- Attach a constant inverse rank to an LP path. -/
noncomputable def rvLimitAugPath (u : ℝ) (p : Path (LPPlus)) : Path RVApproxState :=
  ⟨fun t => (u, p t), continuous_const.prodMk p.continuous⟩

theorem continuous_rvLimitAugPath : Continuous (fun q : ℝ × Path (LPPlus) => rvLimitAugPath q.1 q.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_fst.comp continuous_fst).prodMk
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem continuous_rvLimitAugPath_const (u : ℝ) : Continuous (rvLimitAugPath u) :=
  Continuous.comp (g := fun q : ℝ × Path (LPPlus) => rvLimitAugPath q.1 q.2)
    (f := fun p : Path (LPPlus) => (u, p)) continuous_rvLimitAugPath (continuous_const.prodMk continuous_id)

noncomputable def rvLimitAugLaw (u : ℝ) (μ : PathLaw (LPPlus)) : PathLaw RVApproxState :=
  μ.map (rvLimitAugPath u)

end GLNSpde
