module

public import GLNSpde.Finite.ClosedGLPathwise
public import GLNSpde.Finite.GLSymmetricDynkin
public import GLNSpde.Stochastic.ScalarMultiplicativeFactor

/-! Uniqueness for every finite weak GL law of equation (7). -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal
open LaguerreGeneral.Internal

namespace GLNSpde
open Draft

variable {n : ℕ}

set_option maxHeartbeats 800000 in
/-- Every supplied finite weak law from an everywhere positive row is the
constructed entry law. The comparison uses its own driving Brownian motions
and allows positive starting ties. -/
theorem positiveFiniteEntryPathLaw_unique (θ : ℝ) (x : PositiveFiniteRow n)
    (ν : PathLaw (WPlus n)) (hstart : startsAt ν x.val)
    (hSDE : solvesSDE ν (fun y i => y.val i) (fun y i => y.val i)
      (fun y i => glFiniteDrift θ y.val i)) :
    ν = positiveFiniteEntryPathLaw θ x := by
  obtain ⟨Ω, m, P, F, X, B, hX, hXlaw, hXa, _, hB, hXi, hXI⟩ := hSDE
  let : MeasurableSpace Ω := m
  let μ : Measure Ω := P
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (P : Measure Ω))
  let V : Process Ω (Fin n → ℝ) := fun t ω => (X ω t).val
  have hXa' (t : Time) : Measurable[F t] (fun ω => X ω t) := by
    rw [BorelSpace.measurable_eq (α := WPlus n)]
    exact hXa t
  have hVa : StronglyAdapted F V := fun t =>
    (measurable_subtype_coe.comp (hXa' t)).stronglyMeasurable
  have hVc : ∀ᵐ ω ∂μ, Continuous (fun t => V t ω) :=
    ae_of_all _ fun ω => continuous_subtype_val.comp (X ω).continuous
  let A (i : Fin n) : Process Ω ℝ := fun t ω => glFiniteDrift θ (V t ω) i
  have hAi (i : Fin n) : ∀ᵐ ω ∂μ, ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => A i r.toNNReal ω) volume s t := by
    filter_upwards [hXi] with ω hω s t
    exact (hω i s).symm.trans (hω i t)
  have hTies (T : Time) : ∀ᵐ ω ∂μ, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ i j, i ≠ j → V r.toNNReal ω i = V r.toNNReal ω j → V r.toNNReal ω i = 0 :=
    finiteGL_nonzero_ties_time_null hB θ V hVa hVc hAi
      (glFinite_diagonalParticle_residual θ X hB hXa' hXI) T
  have hFactor (i : Fin n) : ∀ᵐ ω ∂μ, ∀ T : Time,
      V T ω i * Real.exp (-B i ω T + (T : ℝ) / 2) -
          V 0 ω i * Real.exp (-B i ω 0) =
        timeIntegral (fun r => Real.exp (-B i ω r + (r : ℝ) / 2) * A i r ω) T := by
    let Ba := isBrownianFamily_stronglyAdapted hB i
    let Bi := isBrownianFamily_increment_indep hB i
    let hia : StronglyAdapted F (fun t ω => V t ω i) :=
      fun t => (continuous_apply i).comp_stronglyMeasurable (hVa t)
    let hic : ∀ᵐ ω ∂μ, Continuous (fun t => V t ω i) :=
      hVc.mono fun _ hc => (continuous_apply i).comp hc
    apply multiplicativeBrownian_integratingFactor (hB.2.2.1 i) F Ba Bi
      (fun t ω => V t ω i) (A i) hia hic (hAi i)
    intro T
    simpa only [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg] using
      dyadicItoSum_ae_eq_continuousLocalIto (hB.2.2.1 i) F Ba Bi
        (fun t ω => V t ω i) hia hic T (hXI i T)
  let a := (closedPositiveLogHomeomorph n).symm x
  let C (i : Fin n) := B i.rev
  have hC : isBrownianFamily μ F C := isBrownianFamily_reverse hB
  let Y (ω : Ω) := closedLogStateSolution θ a (jointBrownianLogPath C ω)
  let Z (ω : Ω) := forgetPositiveFinitePath (closedPositiveStatePath (Y ω))
  have hY : Measurable Y := (closedLogStateSolution_measurable θ a).comp (measurable_jointBrownianLogPath hC.1)
  have hP : Measurable (closedPositiveStatePath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  have hForget : Measurable (forgetPositiveFinitePath (n := n)) := (ContinuousMap.continuous_postcomp _).measurable
  have hZ : Measurable Z := (hForget.comp hP).comp hY
  have hYlaw : μ.map Y = (closedLogStatePathLaw θ a : Measure (Path (ClosedLogRow n))) := by
    change μ.map (closedLogStateSolution θ a ∘ jointBrownianLogPath C) = _
    rw [← Measure.map_map (closedLogStateSolution_measurable θ a)
      (measurable_jointBrownianLogPath hC.1), jointBrownianLogPath_map hC]
    rfl
  have hZlaw : μ.map Z = (positiveFiniteEntryPathLaw θ x : Measure (Path (WPlus n))) := by
    change μ.map ((forgetPositiveFinitePath ∘ closedPositiveStatePath) ∘ Y) = _
    rw [← Measure.map_map (hForget.comp hP) hY, ← Measure.map_map hForget hP, hYlaw]
    exact positiveFiniteStatePathLaw_forget θ x
  have hStart : ∀ᵐ ω ∂μ, X ω 0 = x.val := by
    change ∀ᵐ p ∂(ν : Measure (Path (WPlus n))), p 0 = x.val at hstart
    rw [← hXlaw] at hstart
    exact ae_of_ae_map hX.aemeasurable hstart
  have hEq : X =ᵐ[μ] Z := by
    filter_upwards [hStart, hXi, ae_all_iff.mpr hFactor, ae_all_iff.mpr fun k : ℕ => hTies (k : Time),
      jointBrownianLogPath_closedLogNoiseSet_ae hC θ a, closedLogStrongEval_equation hC θ a]
      with ω hstart' hi hf hs hw hy
    have hye (t : Time) : closedLogStrongEval θ a C t ω = Y ω t :=
      closedLogStrongEval_eq_of_noise θ a ω hw t
    simp_rw [hye] at hy
    have hY0 : Y ω 0 = a := closedLogStateSolution_initial θ a _
    have h0 : X ω 0 = closedExpReverseRow (Y ω 0) := by
      rw [hstart', hY0]
      exact congrArg Subtype.val ((closedPositiveLogHomeomorph n).apply_symm_apply x).symm
    have hs' (T : Time) : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
        ∀ i j, i ≠ j → V r.toNNReal ω i = V r.toNNReal ω j → V r.toNNReal ω i = 0 := by
      obtain ⟨k, hk⟩ := exists_nat_ge T
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (by exact_mod_cast hk)) (hs k)
    apply ContinuousMap.ext
    intro t
    change X ω t = closedExpReverseRow (Y ω t)
    apply glFinite_pathwise_of_integratingFactor θ (X ω) (Y ω) (fun i => B i ω) h0
      (fun i t => hi i (t : ℝ)) hf hs' (fun i t => (hy.2.2 i t).1) _ hy.2.1 t
    intro i t
    rw [hY0]
    simpa only [C, Fin.rev_rev] using (hy.2.2 i t).2
  apply ProbabilityMeasure.toMeasure_injective
  rw [← hXlaw, Measure.map_congr hEq, hZlaw]

/-- The closed finite GL law is unique, including all tied and singular
starts. The checked zero-tail absorption and lower-rank projection remove
exactly the initially zero coordinates. -/
theorem closedGLFiniteLaw_unique (θ : ℝ) (x : WPlus n)
    (ν : PathLaw (WPlus n)) (hstart : startsAt ν x)
    (hSDE : solvesSDE ν (fun y i => y.val i) (fun y i => y.val i)
      (fun y i => glFiniteDrift θ y.val i)) :
    ν = closedGLFiniteLaw θ x := by
  let r := glPositiveRank x
  let h := glPositiveRank_le x
  let a := glPositivePrefix x
  have hz (i : Fin n) (hi : r ≤ i.val) : x.val i = 0 := glPositiveRank_tail x i hi
  have hproj := positiveFiniteEntryPathLaw_unique θ a (glPrefixLaw h ν)
    (glPrefixLaw_startsAt h ν x hstart) (finiteGL_prefixLaw_solvesSDE θ h ν x hstart hSDE hz)
  have htail := finiteGL_zero_tail_absorbing θ ν x hstart hSDE r hz
  have hpath : (glZeroExtendPath h ∘ glPrefixPath h) =ᵐ[(ν : Measure (Path (WPlus n)))] id := by
    filter_upwards [htail] with p hp
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    funext i
    change (glZeroExtendRow h (glPrefixRow h (p t))).val i = (p t).val i
    by_cases hip : i.val < r
    · let j : Fin r := ⟨i.val, hip⟩
      have he : Fin.castLE h j = i := Fin.ext rfl
      rw [← he, glZeroExtendRow_prefix]
      rfl
    · rw [glZeroExtendRow_tail _ _ _ (Nat.le_of_not_gt hip), hp t i (Nat.le_of_not_gt hip)]
  have he : glZeroExtendLaw h (glPrefixLaw h ν) = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [glZeroExtendLaw, glPrefixLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (continuous_glZeroExtendPath h).measurable (continuous_glPrefixPath h).measurable,
      Measure.map_congr hpath, Measure.map_id]
  rw [hproj] at he
  exact he.symm

/-- Exact finite weak-law specification used by Theorem 1.4 and Proposition 2.17. -/
theorem closedGLFiniteFamily_specifiesFiniteLaws (θ : ℝ) :
    specifiesFiniteLaws (fun x => x.val) (fun x => glFiniteDrift θ x.val) (fun x => x.val)
      (fun _ x => closedGLFiniteLaw θ x) := by
  intro n x μ
  constructor
  · rintro ⟨h0, hSDE⟩
    exact closedGLFiniteLaw_unique θ x μ h0 hSDE
  · rintro rfl
    exact ⟨closedGLFiniteLaw_start θ x, closedGLFiniteLaw_solvesSDE θ x⟩

end GLNSpde
