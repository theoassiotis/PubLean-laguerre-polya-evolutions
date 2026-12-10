module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallPicardStep
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePrefix
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixUniqueness
public import InterlacingDiffusions.Analysis.ScalarDiffusionLipschitz

/-! Whole capped-path laws of the actual fixed-wall reflected solutions. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection
open MatrixBougerol.JointInMeasureConvergence

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}

/-- The genuine fixed-wall prefix and the convergent iterates producing it.
Every iterate carries the canonical input of the actual reflected map. -/
structure FixedWallPicardPrefix
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (hσ : Continuous σ) (l u : ℝ) (T : ℝ≥0) (ξ : Ω → ℝ) where
  solution : ReflectedPrefixEquation P B hB ℱ hBa hind σ b
    (fun _ => ContinuousMap.const _ l) (fun _ => ContinuousMap.const _ u) (fun _ => T)
  initial : ∀ ω, solution.path 0 ω = ξ ω
  continuous_path : ∀ ω, Continuous (fun t => solution.path t ω)
  path_mem : ∀ ω t, solution.path t ω ∈ Icc l u
  iterate : ℕ → ℝ≥0 → Ω → ℝ
  data : ℕ → Ω → GlobalData
  iterate_zero : iterate 0 = fun _ => ξ
  iterate_initial : ∀ n ω, iterate n 0 ω = ξ ω
  iterate_succ : ∀ n, iterate (n+1) = additiveReflectedPath (data n)
  iterate_adapted : ∀ n, StronglyAdapted ℱ (iterate n)
  iterate_continuous : ∀ n ω, Continuous (fun t => iterate n t ω)
  data_walls : ∀ n ω, (data n ω).lower = ContinuousMap.const _ l ∧
    (data n ω).upper = ContinuousMap.const _ u
  data_input : ∀ᵐ ω ∂P, ∀ n t, (data n ω).input t = iterate n 0 ω +
    (∫ r in Ioc (0 : ℝ) (t : ℝ), b (iterate n r.toNNReal ω)) +
    continuousLocalIto hB ℱ hBa hind (fun s ω => σ (iterate n s ω))
      (fun s => hσ.comp_stronglyMeasurable (iterate_adapted n s))
      (Eventually.of_forall fun ω => hσ.comp (iterate_continuous n ω)) t ω
  iterate_limit : ∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun n => iterate n t ω) atTop
    (𝓝 (solution.path t ω))

/-- The existing actual Picard construction with constant barriers
provides the source witnesses and path convergence on any finite cap. -/
theorem exists_fixedWallPicardPrefix
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (σ b : ℝ → ℝ) (Lσ Lb Cσ Cb : ℝ≥0)
    (hσ : LipschitzWith Lσ σ) (hb : LipschitzWith Lb b)
    (hσb : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ)) (hbb : ∀ z, ‖b z‖ ≤ (Cb : ℝ))
    (l u : ℝ) (hlu : l < u) (T : ℝ≥0) (ξ : Ω → ℝ)
    (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ : ∀ ω, ξ ω ∈ Icc l u) :
    Nonempty (FixedWallPicardPrefix P B hB ℱ hBa hind σ b hσ.continuous l u T ξ) := by
  have hξbound (ω : Ω) : ‖ξ ω‖ ≤ ‖l‖+‖u‖ := by
    simp only [Real.norm_eq_abs]
    have hL : l ≤ ξ ω := (hξ ω).1
    have hU : ξ ω ≤ u := (hξ ω).2
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [hL, neg_abs_le l, abs_nonneg u]
    · linarith only [hU, le_abs_self u, abs_nonneg l]
  have hξ2 : MemLp ξ 2 P :=
    MemLp.of_bound (hξa.mono (ℱ.le 0)).aestronglyMeasurable (‖l‖+‖u‖)
      (Eventually.of_forall hξbound)
  let wl : Ω → C(ℝ≥0,ℝ) := fun _ => ContinuousMap.const _ l
  let wu : Ω → C(ℝ≥0,ℝ) := fun _ => ContinuousMap.const _ u
  obtain ⟨D,J,hwall,hXa,hnet,hinit,_,_,hJc,_,heq,hraw,X,Dk,Jk,hX0,hXsucc,hXka,hXkc,hXk0,
    hwallk,hDkin,hJkc,hJkt,hLim⟩ :=
    exists_bounded_lipschitz_reflected_on_arbitrary_prefix_with_picard
      hB ℱ hBa hind hnull b σ Lb Lσ Cb Cσ hb hσ hbb hσb ξ hξa hξ2 wl wu
      (fun _ => measurable_const) (fun _ => measurable_const) T (fun _ _ _ => hlu)
      (fun ω => (hξ ω).1) (fun ω => (hξ ω).2) (fun _ => ‖l‖+‖u‖) (memLp_const _)
      (fun _ _ _ => le_rfl)
  have hrec : ∀ᵐ ω ∂P, ∀ t, t ≤ T → additiveReflectedPath D t ω - additiveReflectedPath D 0 ω -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath D r.toNNReal ω)) -
      (additiveReflectedLower D ω t - additiveReflectedUpper D ω t) = J t ω := by
    filter_upwards [heq] with ω h t ht
    rw [hinit ω]
    linarith only [h t ht]
  let S := reflectedPrefixEquationOfBoundedNoiseData (hB := hB) b σ hb.continuous hσ.continuous Cσ
    wl wu T D (fun _ _ => hσb _) hwall hXa hnet J hJc hrec hraw
  have hConst (a : ℝ) : stoppedContinuous (ContinuousMap.const (ℝ≥0) a) T =
      ContinuousMap.const (ℝ≥0) a := by
    ext t
    rfl
  have hmem : ∀ ω t, S.path t ω ∈ Icc l u := by
    intro ω t
    have hL := (globalSolution (D ω)).lower_bound t
    have hU := (globalSolution (D ω)).upper_bound t
    change (D ω).lower t ≤ S.path t ω at hL
    change S.path t ω ≤ (D ω).upper t at hU
    exact ⟨by simpa only [(hwall ω).1,wl,hConst,ContinuousMap.const_apply] using hL,
      by simpa only [(hwall ω).2,wu,hConst,ContinuousMap.const_apply] using hU⟩
  have hJk (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Jk n t ω =
      continuousLocalIto hB ℱ hBa hind (fun s ω => σ (X n s ω))
        (fun s => hσ.continuous.comp_stronglyMeasurable (hXka n s))
        (Eventually.of_forall fun ω => hσ.continuous.comp (hXkc n ω)) t ω := by
    let K := fun s ω => σ (X n s ω)
    have hKa : StronglyAdapted ℱ K := fun s => hσ.continuous.comp_stronglyMeasurable (hXka n s)
    have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
      Eventually.of_forall fun ω => hσ.continuous.comp (hXkc n ω)
    have hcan := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1
    apply continuous_process_indistinguishable _ _ (hJkc n) hcan
    intro t
    have hc := continuousLocalIto_bounded_prefix_terminal_agreement (hB := hB)
      K hKa hKc Cσ (Eventually.of_forall fun _ _ => hσb _) (Jk n) (hJkc n) t
      (fun s _ => hJkt n s)
    exact hc.mono fun _ h => (h t le_rfl).symm
  refine ⟨⟨S,hinit,(fun ω => (globalMap (D ω)).continuous),hmem,X,Dk,hX0,hXk0,hXsucc,hXka,hXkc,
    ?_,?_,hLim⟩⟩
  · intro n ω
    simpa only [wl,wu,hConst] using hwallk n ω
  · filter_upwards [hDkin,ae_all_iff.mpr hJk] with ω hd hj n t
    rw [hd n t,hj n t,hXk0 n ω]

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {𝒢 : Filtration ℝ≥0 mΩ'} {C : ℝ≥0 → Ω' → ℝ}
  {hC : IsBrownianReal C Q} {hCa : StronglyAdapted 𝒢 C}
  {hinc : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => C t ω-C s ω) inferInstance) (𝒢 s) Q}
  {σ b : ℝ → ℝ} {hσ : Continuous σ} {l u : ℝ} {T : ℝ≥0}
  {ξ : Ω → ℝ} {η : Ω' → ℝ}

/-- Equal joint laws of the driver and the initial state determine
the whole capped path from the produced fixed-wall reflected equation. -/
theorem fixedWallPicardPrefix_joint_identDistrib
    [P.IsComplete] [Q.IsComplete] (hb : Continuous b) (hlu : l < u)
    (X : FixedWallPicardPrefix P B hB ℱ hBa hind σ b hσ l u T ξ)
    (Y : FixedWallPicardPrefix Q C hC 𝒢 hCa hinc σ b hσ l u T η)
    (hLaw : IdentDistrib (fun ω => ((fun t => B t ω),ξ ω))
      (fun ω => ((fun t => C t ω),η ω)) P Q) :
    IdentDistrib (fun ω => ((fun t => B t ω),(fun t => X.solution.path (min t T) ω)))
      (fun ω => ((fun t => C t ω),(fun t => Y.solution.path (min t T) ω))) P Q := by
  have hStep (n : ℕ) : IdentDistrib (fun ω => ((fun t => B t ω),(fun t => X.iterate n t ω)))
      (fun ω => ((fun t => C t ω),(fun t => Y.iterate n t ω))) P Q := by
    induction n with
    | zero =>
      rw [X.iterate_zero,Y.iterate_zero]
      exact hLaw.comp (measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd))
    | succ n ih =>
      rw [X.iterate_succ,Y.iterate_succ]
      exact fixedWallPicard_step_identDistrib hB ℱ hBa hind hC 𝒢 hCa hinc σ b hσ hb
        (X.iterate n) (Y.iterate n) (X.iterate_adapted n) (Y.iterate_adapted n)
        (Eventually.of_forall (X.iterate_continuous n)) (Eventually.of_forall (Y.iterate_continuous n))
        (X.data n) (Y.data n) l u hlu (X.data_walls n) (Y.data_walls n)
        (X.data_input.mono fun _ h => h n) (Y.data_input.mono fun _ h => h n) ih
  let A := fun n ω (i : ℝ≥0 ⊕ ℝ≥0) =>
    Sum.elim (fun t => B t ω) (fun t => X.iterate n (min t T) ω) i
  let A' := fun n ω (i : ℝ≥0 ⊕ ℝ≥0) =>
    Sum.elim (fun t => C t ω) (fun t => Y.iterate n (min t T) ω) i
  let F := fun ω (i : ℝ≥0 ⊕ ℝ≥0) =>
    Sum.elim (fun t => B t ω) (fun t => X.solution.path (min t T) ω) i
  let F' := fun ω (i : ℝ≥0 ⊕ ℝ≥0) =>
    Sum.elim (fun t => C t ω) (fun t => Y.solution.path (min t T) ω) i
  have hAB (n : ℕ) : IdentDistrib (A n) (A' n) P Q := by
    apply (hStep n).comp (u := fun w (i : ℝ≥0 ⊕ ℝ≥0) =>
      Sum.elim w.1 (fun t => w.2 (min t T)) i)
    apply Measurable.of_eval
    rintro (t|t)
    · exact (measurable_pi_apply t).comp measurable_fst
    · exact (measurable_pi_apply (min t T)).comp measurable_snd
  have hFm : Measurable F := by
    apply Measurable.of_eval
    rintro (t|t)
    · exact ((hBa t).mono (ℱ.le t)).measurable
    · exact ((X.solution.adapted (min t T)).mono (ℱ.le (min t T))).measurable
  have hF'm : Measurable F' := by
    apply Measurable.of_eval
    rintro (t|t)
    · exact ((hCa t).mono (𝒢.le t)).measurable
    · exact ((Y.solution.adapted (min t T)).mono (𝒢.le (min t T))).measurable
  have hF : IdentDistrib F F' P Q := by
    apply identDistrib_of_finite_restrictions _ _ hFm.aemeasurable hF'm.aemeasurable
    intro s
    have hs : Measurable (fun f : (ℝ≥0 ⊕ ℝ≥0) → ℝ => s.restrict f) :=
      Measurable.of_eval fun i : s => measurable_pi_apply i.1
    have hseq (n : ℕ) := (hAB n).comp hs
    apply MatrixBougerol.IdentDistribInMeasureLimit.identDistrib_of_tendstoInMeasure
      (fun n ω => s.restrict (A n ω)) (fun n ω => s.restrict (A' n ω))
      (fun ω => s.restrict (F ω)) (fun ω => s.restrict (F' ω))
      hseq
    · apply tendstoInMeasure_of_tendsto_ae (fun n => (hseq n).aemeasurable_fst.aestronglyMeasurable)
      filter_upwards [X.iterate_limit] with ω hω
      apply tendsto_pi_nhds.mpr
      rintro ⟨t|t,ht⟩
      · exact tendsto_const_nhds
      · exact hω (min t T) (min_le_right _ _)
    · apply tendstoInMeasure_of_tendsto_ae (fun n => (hseq n).aemeasurable_snd.aestronglyMeasurable)
      filter_upwards [Y.iterate_limit] with ω hω
      apply tendsto_pi_nhds.mpr
      rintro ⟨t|t,ht⟩
      · exact tendsto_const_nhds
      · exact hω (min t T) (min_le_right _ _)
  exact hF.comp (u := fun f : (ℝ≥0 ⊕ ℝ≥0) → ℝ =>
    ((fun t => f (.inl t)), (fun t => f (.inr t))))
    ((Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ => measurable_pi_apply _))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
