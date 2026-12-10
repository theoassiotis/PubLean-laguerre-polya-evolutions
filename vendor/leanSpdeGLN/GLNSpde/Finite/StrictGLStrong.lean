module

public import GLNSpde.Finite.StrictGLContinuity

/-! A causal strong realization of the positive simple logarithmic system
on any supplied Brownian basis. The actual noise prefix determines the
strict solution prefix through the measurable inverse readout. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal

namespace GLNSpde

open Draft

variable {n : ℕ} {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration Time m} {B : Fin n → Ω → Path ℝ}

private theorem measurable_jointBrownianLogPath_clipped (hB : isBrownianFamily P F B) (t : Time) :
    Measurable[F t] (fun ω => clipContinuousPath t (jointBrownianLogPath B ω)) := by
  letI : MeasurableSpace Ω := F t
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  apply Measurable.of_eval
  intro i
  exact (hB.2.2.2.1 i (min u t)).mono (F.mono (min_le_right _ _)) le_rfl

/-- The causal, adapted strict log process on the supplied Brownian basis.
Each value uses only the noise's restriction through that time. -/
def strictLogStrongEval (θ : ℝ) (x : StrictY n) (B : Fin n → Ω → Path ℝ)
    (t : Time) (ω : Ω) : StrictY n :=
  strictLogPathEval t (totalCanonicalLogPrefixReadout θ x t (jointBrownianLogPath B ω)).val

theorem strictLogStrongEval_adapted (hB : isBrownianFamily P F B) (θ : ℝ) (x : StrictY n) :
    StronglyAdapted F (strictLogStrongEval θ x B) := by
  intro t
  have he : Measurable (strictLogPathEval (n := n) t) :=
    ((strictLogPathEval_adapted (n := n) t).mono ((strictLogPathFiltration n).le t)).measurable
  have hm := (canonicalLogNoisePrefix_measurableEmbedding θ x t).measurable_invFun
  exact ((he.comp (measurable_subtype_coe.comp hm)).comp
    (measurable_jointBrownianLogPath_clipped hB t)).stronglyMeasurable

theorem strictLogStrongEval_initial (θ : ℝ) (x : StrictY n) (ω : Ω) :
    strictLogStrongEval θ x B 0 ω = x := by
  apply Subtype.ext
  exact (totalCanonicalLogPrefixReadout θ x 0 (jointBrownianLogPath B ω)).property.1

/-- An everywhere continuous path version of the causal process. Each
evaluation agrees with the causal process on one common probability-one
event. -/
def strictLogStrongPath (θ : ℝ) (x : StrictY n) (B : Fin n → Ω → Path ℝ)
    (ω : Ω) : Path (StrictY n) :=
  strictLogPath (totalCanonicalLogReadout θ x (jointBrownianLogPath B ω)).val

theorem measurable_strictLogStrongPath (hB : isBrownianFamily P F B) (θ : ℝ) (x : StrictY n) :
    Measurable (strictLogStrongPath θ x B) :=
  strictLogPath_measurable.comp ((measurable_subtype_coe.comp
    (totalCanonicalLogReadout_measurable θ x)).comp (measurable_jointBrownianLogPath hB.1))

private theorem strictLogStrongEval_eq_of_noise (θ : ℝ) (x : StrictY n) (ω : Ω)
    (p : StrictLogPathsFrom x)
    (hp : canonicalLogNoiseFrom θ x p = jointBrownianLogPath B ω) (t : Time) :
    strictLogStrongEval θ x B t ω = strictLogPathEval t p.val := by
  unfold strictLogStrongEval
  rw [← hp, totalCanonicalLogPrefixReadout_noise]
  apply Subtype.ext
  change (clipContinuousPath t p.val.val) t = p.val.val t
  rw [clipContinuousPath_apply, min_self]

variable [IsProbabilityMeasure P]

private theorem jointBrownianLogPath_in_range_ae (hB : isBrownianFamily P F B)
    (θ : ℝ) (x : StrictY n) :
    ∀ᵐ ω ∂P, jointBrownianLogPath B ω ∈ range (canonicalLogNoiseFrom θ x) := by
  apply ae_of_ae_map (measurable_jointBrownianLogPath hB.1).aemeasurable
  rw [jointBrownianLogPath_map hB]
  exact logWienerPathMeasure_ae_realizable θ x

/-- The adapted process and the measurable continuous version agree for all
times on one event. -/
theorem strictLogStrongEval_ae_eq_path (hB : isBrownianFamily P F B) (θ : ℝ) (x : StrictY n) :
    ∀ᵐ ω ∂P, ∀ t, strictLogStrongEval θ x B t ω = strictLogStrongPath θ x B ω t := by
  filter_upwards [jointBrownianLogPath_in_range_ae hB θ x] with ω hω
  obtain ⟨p, hp⟩ := hω
  intro t
  rw [strictLogStrongEval_eq_of_noise θ x ω p hp t, strictLogStrongPath, ← hp,
    totalCanonicalLogReadout_noise]
  rfl

/-- The causal process satisfies the full additive log SDE on the prescribed
Brownian basis, with one event for all times and all coordinates. -/
theorem strictLogStrongEval_equation (hB : isBrownianFamily P F B) (θ : ℝ) (x : StrictY n) :
    ∀ᵐ ω ∂P, Continuous (fun t => strictLogStrongEval θ x B t ω) ∧
      ∀ i t,
        (strictLogStrongEval θ x B t ω).val i - x.val i -
          timeIntegral (fun r => glLogParticleDrift θ (strictLogStrongEval θ x B r ω).val i) t =
            B i ω t - B i ω 0 := by
  have h0 (i : Fin n) : ∀ᵐ ω ∂P, B i ω 0 = 0 :=
    (hB.2.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [jointBrownianLogPath_in_range_ae hB θ x, ae_all_iff.mpr h0] with ω hω hz
  obtain ⟨p, hp⟩ := hω
  have he := strictLogStrongEval_eq_of_noise θ x ω p hp
  constructor
  · exact (strictLogPath p.val).continuous.congr (fun t => (he t).symm)
  · intro i t
    simp_rw [he]
    rw [hz i, sub_zero]
    have hnoise : strictCanonicalLogDriver θ t p.val i = B i ω t :=
      congrArg (fun w : LogRowPath n => w t i) hp
    rw [← hnoise]
    have h := strictCanonicalLogDriver_equation θ p.val i t
    have hp₀ : (strictLogPath p.val 0).val = x.val := p.property
    change (strictLogPath p.val t).val i - x.val i -
      timeIntegral (fun r => glLogParticleDrift θ (strictLogPath p.val r).val i) t = _
    simpa only [hp₀, strictCanonicalLogDriver_zero, Pi.zero_apply, sub_zero] using h

/-- The causal realization on any supplied Brownian basis has exactly the
global strict Doob path law. -/
theorem strictLogStrongPath_law (hB : isBrownianFamily P F B) (θ : ℝ) (x : StrictY n) :
    P.map (strictLogStrongPath θ x B) = (strictLogPathLaw θ x : Measure (Path (StrictY n))) := by
  have hm : Measurable (fun w => (totalCanonicalLogReadout θ x w).val) :=
    measurable_subtype_coe.comp (totalCanonicalLogReadout_measurable θ x)
  have h := canonicalLogNoiseLaw_readout θ x
  rw [canonicalLogNoiseLaw, canonicalLogNoisePath_map θ x] at h
  change P.map ((strictLogPath ∘ (fun w => (totalCanonicalLogReadout θ x w).val)) ∘
    jointBrownianLogPath B) = (strictLogPathMeasure θ x).map strictLogPath
  rw [← Measure.map_map (strictLogPath_measurable.comp hm) (measurable_jointBrownianLogPath hB.1),
    jointBrownianLogPath_map hB, ← Measure.map_map strictLogPath_measurable hm, h]

end GLNSpde
