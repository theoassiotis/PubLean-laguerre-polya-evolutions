module

public import GLNSpde.Finite.StrictGLStrong

/-! The strict finite physical SDE on the supplied Brownian basis. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal
open LaguerreGeneral.Internal

namespace GLNSpde

open Draft

variable {n : ℕ} {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration Time m} {B : Fin n → Ω → Path ℝ}

/-- The causal physical row. The driving coordinate in decreasing order is
the correspondingly reversed input Brownian motion. -/
def strictPhysicalStrongEval (θ : ℝ) (x : StrictY n) (B : Fin n → Ω → Path ℝ)
    (t : Time) (ω : Ω) : WPlus n :=
  (expReverseRow (strictLogStrongEval θ x B t ω)).val

theorem strictPhysicalStrongEval_adapted (hB : isBrownianFamily P F B) (θ : ℝ) (x : StrictY n) :
    StronglyAdapted F (strictPhysicalStrongEval θ x B) := fun t =>
  (continuous_subtype_val.comp (positiveLogChamberHomeomorph n).continuous).comp_stronglyMeasurable
    (strictLogStrongEval_adapted hB θ x t)

theorem strictPhysicalStrongEval_initial (θ : ℝ) (x : StrictY n) (ω : Ω) :
    strictPhysicalStrongEval θ x B 0 ω = (expReverseRow x).val := by
  rw [strictPhysicalStrongEval, strictLogStrongEval_initial]

/-- The physical drift is the reversed log drift with the exponential Itô correction. -/
theorem glFiniteDrift_expReverse (θ : ℝ) (x : StrictY n) (i : Fin n) :
    glFiniteDrift θ (expReverseRow x).val.val i =
      Real.exp (x.val i.rev) * (glLogParticleDrift θ x.val i.rev + 1 / 2) := by
  change glFiniteDrift θ (fun j => Real.exp (x.val j.rev)) i = _
  refine (glFiniteDrift_comp_equiv θ (fun j => Real.exp (x.val j))
    (⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ : Fin n ≃ Fin n) i).trans ?_
  have h := glFiniteDrift_exp_div θ x.val i.rev
  have hp : Real.exp (x.val i.rev) ≠ 0 := Real.exp_ne_zero _
  field_simp [hp] at h
  change glFiniteDrift θ (fun j => Real.exp (x.val j)) i.rev = _
  linarith

variable [IsProbabilityMeasure P]

theorem strictPhysicalStrongEval_ae_eq_path (hB : isBrownianFamily P F B)
    (θ : ℝ) (x : StrictY n) :
    ∀ᵐ ω ∂P, ∀ t,
      strictPhysicalStrongEval θ x B t ω = expReverseLogPath (strictLogStrongPath θ x B ω) t := by
  filter_upwards [strictLogStrongEval_ae_eq_path hB θ x] with ω hω
  intro t
  rw [strictPhysicalStrongEval, hω t]
  rfl

/-- On the supplied space the adapted process solves the exact physical
equation (7), with the dyadic approximation used in the source-facing weak
SDE interface. Its sample paths are continuous almost surely. -/
theorem strictPhysicalStrongEval_equation (hB : isBrownianFamily P F B) (θ : ℝ) (x : StrictY n) :
    (∀ᵐ ω ∂P, Continuous (fun t => strictPhysicalStrongEval θ x B t ω)) ∧
    ∀ i T, TendstoInMeasure P
      (fun k => itoSum (fun r ω => (strictPhysicalStrongEval θ x B r ω).val i)
        (fun r ω => B i.rev ω r) T k) atTop
      (fun ω => (strictPhysicalStrongEval θ x B T ω).val i - (expReverseRow x).val.val i -
        timeIntegral (fun r => glFiniteDrift θ (strictPhysicalStrongEval θ x B r ω).val i) T) := by
  have hZ := strictLogStrongEval_equation hB θ x
  refine ⟨hZ.mono fun _ h => ?_, ?_⟩
  · exact (continuous_subtype_val.comp (positiveLogChamberHomeomorph n).continuous).comp h.1
  intro i T
  let U : Process Ω ℝ := fun r ω => (strictLogStrongEval θ x B r ω).val i.rev
  let a : Process Ω ℝ := fun r ω => glLogParticleDrift θ (strictLogStrongEval θ x B r ω).val i.rev
  let D : Process Ω ℝ := fun r ω => B i.rev ω r
  have hUa : StronglyAdapted F U := fun t =>
    ((continuous_apply i.rev).comp continuous_subtype_val).comp_stronglyMeasurable
      (strictLogStrongEval_adapted hB θ x t)
  have hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := hZ.mono fun _ h =>
    ((continuous_apply i.rev).comp continuous_subtype_val).comp h.1
  have ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t := by
    filter_upwards [hZ] with ω h s t
    exact (((continuous_glLogParticleDrift_strict θ i.rev).comp h.1).comp
      continuous_real_toNNReal).intervalIntegrable s t
  have hU (t : Time) : (fun ω => U t ω - U 0 ω - ∫ r in Ioc (0 : ℝ) (t : ℝ),
      a r.toNNReal ω) =ᵐ[P] fun ω => D t ω - D 0 ω := by
    filter_upwards [hZ] with ω h
    simpa only [U, a, D, strictLogStrongEval_initial, timeIntegral,
      intervalIntegral.integral_of_le t.coe_nonneg] using h.2 i.rev t
  have hDa := isBrownianFamily_stronglyAdapted hB i.rev
  have hDi := isBrownianFamily_increment_indep hB i.rev
  have hExp := exp_of_additiveBrownian_residual (hB.2.2.1 i.rev) F hDa hDi hUa hUc ha hU T
  have hLim := dyadicItoSum_tendstoInMeasure (hB.2.2.1 i.rev) F hDa hDi
    (fun t ω => Real.exp (U t ω))
    (fun t => Real.continuous_exp.comp_stronglyMeasurable (hUa t))
    (hUc.mono fun _ hc => Real.continuous_exp.comp hc) T
  apply hLim.congr_right
  filter_upwards [hExp] with ω hω
  rw [← hω]
  simp only [U, a, strictPhysicalStrongEval, glFiniteDrift_expReverse,
    strictLogStrongEval_initial, timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg]
  rfl

/-- The continuous version of the strong physical process has the already
constructed strict path law, with the exact finite kernel (25). -/
theorem strictPhysicalStrongPath_law (hB : isBrownianFamily P F B) (θ : ℝ) (x : StrictY n) :
    P.map (fun ω => expReverseLogPath (strictLogStrongPath θ x B ω)) =
      (strictCanonicalPhysicalLaw θ x : Measure (Path (WPlus n))) := by
  change P.map (expReverseLogPath ∘ strictLogStrongPath θ x B) = _
  rw [← Measure.map_map (measurable_expReverseLogPath n) (measurable_strictLogStrongPath hB θ x),
    strictLogStrongPath_law hB]
  change ((strictLogPathMeasure θ x).map strictLogPath).map expReverseLogPath = _
  rw [Measure.map_map (measurable_expReverseLogPath n) strictLogPath_measurable]
  rfl

end GLNSpde
