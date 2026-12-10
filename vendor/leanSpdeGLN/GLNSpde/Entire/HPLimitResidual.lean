module

public import GLNSpde.Entire.SignedCanonicalPath
public import GLNSpde.Finite.HPPolynomialItoEntire
public import GLNSpde.Finite.HPPolynomialItoError

/-! A fixed continuous residual on the augmented inverse-rank/LP state.
At inverse rank zero it is exactly the limiting Cauchy SPDE residual. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace GLNSpde

open Draft

abbrev HPApproxState := ℝ × LP (1 / 2)

 
noncomputable def hpApproxDrift (u : ℝ) (s : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  hpDrift s f z + (u : ℂ) * z ^ 2 * f z +
    (2 * (s.im : ℂ) * (u : ℂ) * z ^ 2 + 2 * z ^ 3 * ((u : ℂ) - (u : ℂ) ^ 2)) * deriv f z -
    (u : ℂ) ^ 2 * z ^ 4 * deriv₂ f z

theorem hpApproxDrift_rank (n : ℕ) (s : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    hpApproxDrift (1 / (n : ℝ)) s f z = finiteHPDriftProposed n s f z := by
  unfold hpApproxDrift finiteHPDriftProposed
  push_cast
  by_cases hn : (n : ℂ) = 0
  · simp [hn]
  · field_simp

@[simp] theorem hpApproxDrift_zero (s : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    hpApproxDrift 0 s f z = hpDrift s f z := by simp [hpApproxDrift]

noncomputable def hpApproxDriftEntire (s : ℂ) (q : ℝ × Entire) : Entire := by
  have hf := q.2.2
  have hd := (entireDeriv q.2).2
  have hdd := (entireDeriv (entireDeriv q.2)).2
  have h : Differentiable ℂ (hpApproxDrift q.1 s q.2.1) := by
    unfold hpApproxDrift hpDrift deriv₂
    fun_prop
  exact ⟨⟨_, h.continuous⟩, h⟩

theorem continuous_hpApproxDriftEntire (s : ℂ) : Continuous (hpApproxDriftEntire s) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × Entire) × ℂ => hpApproxDrift p.1.1 s p.1.2.1 p.2)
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
  unfold hpApproxDrift hpDrift deriv₂
  fun_prop

noncomputable def hpAugDriftPath (s : ℂ) (p : Path HPApproxState) : Path Entire :=
  (⟨fun q : HPApproxState => hpApproxDriftEntire s (q.1, q.2.1),
    (continuous_hpApproxDriftEntire s).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩ :
      C(HPApproxState, Entire)).comp p

theorem continuous_hpAugDriftPath (s : ℂ) : Continuous (hpAugDriftPath s) :=
  ContinuousMap.continuous_postcomp _

noncomputable def hpAugResidualAt (s : ℂ) (p : Path HPApproxState) (t : Time) : Entire := by
  let q := entireTimeIntegral (hpAugDriftPath s p) t
  have hd : Differentiable ℂ (fun z => (p t).2.1.1 z - (p 0).2.1.1 z - q.1 z) :=
    (((p t).2.1.2).sub (p 0).2.1.2).sub q.2
  exact ⟨⟨_, hd.continuous⟩, hd⟩

theorem hpAugResidualAt_eval (s : ℂ) (p : Path HPApproxState) (t : Time) (z : ℂ) :
    (hpAugResidualAt s p t).1 z = (p t).2.1.1 z - (p 0).2.1.1 z -
      timeIntegral (fun r => hpApproxDrift (p r).1 s (p r).2.1.1 z) t := rfl

theorem continuous_hpAugResidualAt (s : ℂ) :
    Continuous (fun q : Path HPApproxState × Time => hpAugResidualAt s q.1 q.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun q : Path HPApproxState × Time =>
    (q.1 q.2).2.1.1 - (q.1 0).2.1.1 - (entireTimeIntegral (hpAugDriftPath s q.1) q.2).1)
  have he (g : Path HPApproxState × Time → Time) (hg : Continuous g) :
      Continuous (fun q : Path HPApproxState × Time => (q.1 (g q)).2.1.1) :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).comp
      (continuous_eval.comp (continuous_fst.prodMk hg))
  have hi : Continuous (fun q : Path HPApproxState × Time =>
      (entireTimeIntegral (hpAugDriftPath s q.1) q.2).1) :=
    continuous_subtype_val.comp (continuous_entireTimeIntegral.comp
      (((continuous_hpAugDriftPath s).comp continuous_fst).prodMk continuous_snd))
  exact ((he _ continuous_snd).sub (he _ continuous_const)).sub hi

noncomputable def hpAugResidualPath (s : ℂ) (p : Path HPApproxState) : Path Entire :=
  ⟨hpAugResidualAt s p,
    Continuous.comp (g := fun q : Path HPApproxState × Time => hpAugResidualAt s q.1 q.2)
      (f := fun t : Time => (p, t)) (continuous_hpAugResidualAt s) (continuous_const.prodMk continuous_id)⟩

theorem continuous_hpAugResidualPath (s : ℂ) : Continuous (hpAugResidualPath s) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_hpAugResidualAt s)

theorem hpAugResidualPath_eval (s : ℂ) (p : Path HPApproxState) (t : Time) (z : ℂ) :
    (hpAugResidualPath s p t).1 z = (p t).2.1.1 z - (p 0).2.1.1 z -
      timeIntegral (fun r => hpApproxDrift (p r).1 s (p r).2.1.1 z) t := rfl

theorem hpAugResidualPath_zero (s : ℂ) (p : Path HPApproxState) (z : ℂ) :
    (hpAugResidualPath s p 0).1 z = 0 := by rw [hpAugResidualPath_eval]; simp [timeIntegral]

theorem continuous_hpAugDrift_eval (s z : ℂ) :
    Continuous (fun q : HPApproxState => hpApproxDrift q.1 s q.2.1.1 z) :=
  (continuous_eval_const z).comp (continuous_subtype_val.comp
    ((continuous_hpApproxDriftEntire s).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))

theorem measurable_hpAugResidual_eval (s z : ℂ) (t : Time) :
    Measurable[pathFiltration t] (fun p : Path HPApproxState => (hpAugResidualPath s p t).1 z) := by
  simp_rw [hpAugResidualPath_eval]
  have he (r : Time) (hr : r ≤ t) : Measurable[pathFiltration t]
      (fun p : Path HPApproxState => (p r).2.1.1 z) :=
    ((continuous_eval_const z).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))).measurable.comp (pathFiltration_measurable_eval r t hr)
  exact ((he t le_rfl).sub (he 0 bot_le)).sub
    (pathFiltration_measurable_timeIntegral (continuous_hpAugDrift_eval s z) t)

noncomputable def hpAugBracketValue (z w : ℂ) (q : HPApproxState) : ℂ :=
  2 * covariationDensity q.2.1.1 z w + hpBracketCorrection q.1 q.2.1 z w

theorem continuous_hpAugBracketValue (z w : ℂ) : Continuous (hpAugBracketValue z w) := by
  have hf : Continuous (fun q : HPApproxState => q.2.1) := continuous_subtype_val.comp continuous_snd
  unfold hpAugBracketValue
  have hzw : Continuous (fun _ : HPApproxState => (z, w)) := continuous_const
  exact (continuous_const.mul (continuous_covariationDensity_entire.comp (hf.prodMk hzw))).add
    (continuous_hpBracketCorrection.comp ((continuous_fst.prodMk hf).prodMk hzw))

noncomputable def hpAugCompensatedBracket (s z w : ℂ) (t : Time) (p : Path HPApproxState) : ℂ :=
  (hpAugResidualPath s p t).1 z * (hpAugResidualPath s p t).1 w -
    timeIntegral (fun r => hpAugBracketValue z w (p r)) t

theorem continuous_hpAugResidual_eval (s z : ℂ) :
    Continuous (fun q : Path HPApproxState × Time => (hpAugResidualPath s q.1 q.2).1 z) :=
  (continuous_eval_const z).comp (continuous_subtype_val.comp (continuous_hpAugResidualAt s))

theorem continuous_hpAugCompensatedBracket (s z w : ℂ) :
    Continuous (fun q : Path HPApproxState × Time => hpAugCompensatedBracket s z w q.2 q.1) :=
  ((continuous_hpAugResidual_eval s z).mul (continuous_hpAugResidual_eval s w)).sub
    (continuous_path_timeIntegral (continuous_hpAugBracketValue z w))

theorem measurable_hpAugCompensatedBracket (s z w : ℂ) (t : Time) :
    Measurable[pathFiltration t] (hpAugCompensatedBracket s z w t) :=
  ((measurable_hpAugResidual_eval s z t).mul (measurable_hpAugResidual_eval s w t)).sub
    (pathFiltration_measurable_timeIntegral (continuous_hpAugBracketValue z w) t)

theorem hpAugCompensatedBracket_zero (s z w : ℂ) (p : Path HPApproxState) :
    hpAugCompensatedBracket s z w 0 p = 0 := by
  simp [hpAugCompensatedBracket, hpAugResidualPath_zero, timeIntegral]

theorem continuous_hpAugResidual_path (s z : ℂ) (p : Path HPApproxState) :
    Continuous (fun t => (hpAugResidualPath s p t).1 z) :=
  Continuous.comp (g := fun q : Path HPApproxState × Time => (hpAugResidualPath s q.1 q.2).1 z)
    (f := fun t : Time => (p, t)) (continuous_hpAugResidual_eval s z)
      (continuous_const.prodMk continuous_id)

theorem continuous_hpAugCompensatedBracket_path (s z w : ℂ) (p : Path HPApproxState) :
    Continuous (fun t => hpAugCompensatedBracket s z w t p) :=
  Continuous.comp (g := fun q : Path HPApproxState × Time => hpAugCompensatedBracket s z w q.2 q.1)
    (f := fun t : Time => (p, t)) (continuous_hpAugCompensatedBracket s z w)
      (continuous_const.prodMk continuous_id)

/-- Attach a constant inverse rank to an LP path. -/
noncomputable def hpAugPath (u : ℝ) (p : Path (LP (1 / 2))) : Path HPApproxState :=
  ⟨fun t => (u, p t), continuous_const.prodMk p.continuous⟩

theorem continuous_hpAugPath : Continuous (fun q : ℝ × Path (LP (1 / 2)) => hpAugPath q.1 q.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_fst.comp continuous_fst).prodMk
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem continuous_hpAugPath_const (u : ℝ) : Continuous (hpAugPath u) :=
  Continuous.comp (g := fun q : ℝ × Path (LP (1 / 2)) => hpAugPath q.1 q.2)
    (f := fun p : Path (LP (1 / 2)) => (u, p)) continuous_hpAugPath (continuous_const.prodMk continuous_id)

noncomputable def hpAugLaw (u : ℝ) (μ : PathLaw (LP (1 / 2))) : PathLaw HPApproxState :=
  μ.map (hpAugPath u)

end GLNSpde
