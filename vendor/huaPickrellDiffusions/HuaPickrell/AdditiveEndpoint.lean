module

public import HuaPickrell.AdditiveRestart
public import HuaPickrell.EndpointSemigroup
public import HuaPickrell.AdditiveEuler
import HuaPickrell.FiniteInvariant
import Mathlib.Tactic

/-! Measurable endpoints for the additive equations and their closed-chamber limits. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HuaPickrell
namespace AdditiveEndpoint

open CoincidentStarts

variable {n : ℕ}

/-- A continuous strict path has a uniform gap over each compact time prefix. -/
theorem exists_uniform_gap_on_prefix {Y : Time → Chamber n} (hY : Continuous Y) (T : Time)
    (hStrict : ∀ t ≤ T, Strict (Y t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ≤ T, ∀ i j : Fin n, i < j → δ ≤ (Y t).val j - (Y t).val i := by
  let J := Icc (0 : Time) T
  have hJ : IsCompact J := isCompact_Icc
  have hJne : J.Nonempty := ⟨0, le_rfl, bot_le⟩
  let radius := fun t => additiveRadiusSq (Y t).val
  have hRad : Continuous radius := additiveRadiusSq_contDiff.continuous.comp (continuous_subtype_val.comp hY)
  obtain ⟨t₀, _, hmax⟩ := hJ.exists_isMaxOn hJne hRad.continuousOn
  let R := radius t₀ + 1
  let g := fun t => additiveExitSensor 0 R (Y t).val
  have hg : Continuous g := (continuous_additiveExitSensor 0 R).comp (continuous_subtype_val.comp hY)
  have hpos (u : Time) (hu : u ∈ J) : 0 < g u := by
    apply (additiveExitSensor_pos_iff 0 R (Y u).val).mpr
    exact ⟨(hmax hu).trans_lt (lt_add_one _), fun i j hij => sub_pos.mpr (hStrict u hu.2 hij)⟩
  obtain ⟨δ, hδ, hmin⟩ := hJ.exists_forall_le' hg.continuousOn hpos
  refine ⟨δ, hδ, fun u hu i j hij => ?_⟩
  have h' := (hmin u ⟨bot_le, hu⟩).trans (additiveExitSensor_le_gap 0 R (Y u).val hij)
  simpa only [sub_zero] using h'

noncomputable def chamberRetract (n : ℕ) (z : Fin n → ℝ) : Chamber n :=
  Function.extend (Subtype.val : Chamber n → Fin n → ℝ) id
    (fun _ => ⟨fun _ => 0, monotone_const⟩) z

private theorem measurable_chamberRetract (n : ℕ) : Measurable (chamberRetract n) :=
  (measurableEmbedding_chamber_val n).measurable_extend measurable_id measurable_const

private theorem chamberRetract_val (z : Chamber n) : chamberRetract n z.val = z :=
  (measurableEmbedding_chamber_val n).injective.extend_apply _ _ _

noncomputable def rowLimit {α : Type*} (f : ℕ → α → Fin n → ℝ) (x : α) : Chamber n :=
  chamberRetract n (fun i => limsup (fun k => f k x i) atTop)

private theorem measurable_rowLimit {α : Type*} [MeasurableSpace α] {f : ℕ → α → Fin n → ℝ}
    (hf : ∀ k, Measurable (f k)) : Measurable (rowLimit f) :=
  (measurable_chamberRetract n).comp (Measurable.of_eval fun i =>
    Measurable.limsup fun k => (measurable_pi_apply i).comp (hf k))

private theorem rowLimit_eq {α : Type*} {f : ℕ → α → Fin n → ℝ} {a : α} {x : Chamber n}
    (h : ∀ i, Tendsto (fun k => f k a i) atTop (𝓝 (x.val i))) : rowLimit f a = x := by
  have he : (fun i => limsup (fun k => f k a i) atTop) = x.val :=
    funext fun i => (h i).limsup_eq
  unfold rowLimit
  rw [he, chamberRetract_val]

private theorem continuous_strictApprox (k : ℕ) :
    Continuous (fun x : Chamber n => strictApprox x k) := by
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp continuous_subtype_val).add continuous_const

open EndpointSemigroup

/-- Evaluation against the actual additive equation on a strictly ordered prefix. -/
def EvaluatesStrictPrefix (s : ℂ)
    (f : Time → Chamber n × BrownianField n → Chamber n) : Prop :=
  ∀ (T : Time) (x : Chamber n) (Y : Time → Chamber n) (W : BrownianField n),
    Continuous Y → (∀ u ≤ T, Strict (Y u)) →
    (∀ u ≤ T, ∀ i, (Y u).val i = x.val i + Real.sqrt 2 * (W u i - W 0 i) +
      ∫ r in Ioc (0 : ℝ) (u : ℝ), additiveParticleDrift s i (Y r.toNNReal)) →
    f T (x, W) = Y T

open scoped Classical in
/-- Extend the strict evaluator by the same strict-start approximations as the SDE construction. -/
noncomputable def completeEndpoint (f : Time → Chamber n × BrownianField n → Chamber n)
    (t : Time) (z : Chamber n × BrownianField n) : Chamber n :=
  if Strict z.1 then f t z else
    rowLimit (fun k p => (f t (strictApprox p.1 k, p.2)).val) z

theorem measurable_completeEndpoint
    {f : Time → Chamber n × BrownianField n → Chamber n} (hf : ∀ t, Measurable (f t))
    (t : Time) : Measurable (completeEndpoint f t) := by
  classical
  have hS : MeasurableSet {z : Chamber n × BrownianField n | Strict z.1} :=
    measurable_fst (isOpen_setOf_strict n).measurableSet
  have hL : Measurable (rowLimit (fun k (p : Chamber n × BrownianField n) =>
      (f t (strictApprox p.1 k, p.2)).val)) :=
    measurable_rowLimit (fun k => measurable_subtype_coe.comp ((hf t).comp
      (((continuous_strictApprox k).measurable.comp measurable_fst).prodMk measurable_snd)))
  exact (hf t).ite hS hL

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem additive_pathwise_unique {s : ℂ} (D : BrownianBasis n Ω μ)
    {x : Chamber n} {X Y : Time → Ω → Chamber n}
    (hX : IsAdditiveHPSolution s D x X) (hY : IsAdditiveHPSolution s D x Y) :
    ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω := by
  exact (isHPSolution_pathwise_unique D (isHPSolution_sinh D hX) (isHPSolution_sinh D hY)).mono
    fun _ h t => (Function.LeftInverse.injective (@arsinhChamber_sinhChamber n)) (h t)

theorem completeEndpoint_eq_of_path {s : ℂ} {f : Time → Chamber n × BrownianField n → Chamber n}
    (hf : EvaluatesStrictPrefix s f) (D : BrownianBasis n Ω μ)
    {x : Chamber n} {Y : Time → Ω → Chamber n} (hY : IsAdditiveHPSolution s D x Y)
    (hEntry : ∀ᵐ ω ∂μ, ∀ t : Time, 0 < t → Strict (Y t ω)) :
    ∀ᵐ ω ∂μ, ∀ T : Time, completeEndpoint f T (x, field D ω) = Y T ω := by
  classical
  by_cases hx : Strict x
  · filter_upwards [hY.initial, hY.continuous, hY.equation, hEntry] with ω h₀ hc he hs
    intro T
    rw [completeEndpoint, ite_eq_left hx]
    exact hf T x (fun t => Y t ω) (field D ω) hc (fun t _ => by
      rcases eq_or_ne t 0 with rfl | ht
      · rw [h₀]
        exact hx
      · exact hs t (pos_of_ne_zero ht)) (fun t _ i => he t i)
  · choose X hX hs using fun k => exists_strictAdditive s D (strictApprox x k) (strictApprox_strict x k)
    obtain ⟨Z, hZ, hlim⟩ := exists_entranceCandidate_of_strict_family s D x X hX
    have hZs := entranceCandidate_strict_positive D hZ
    have hZa := hZ.to_solution_of_strict_positive hZs
    have hZeq := additive_pathwise_unique D hZa hY
    filter_upwards [hlim, hZeq, ae_all_iff.mpr (fun k => (hX k).continuous),
      ae_all_iff.mpr (fun k => (hX k).equation), ae_all_iff.mpr hs] with ω hL hE hC hQ hS
    intro T
    rw [completeEndpoint, ite_eq_right hx]
    apply rowLimit_eq
    intro i
    have hCoord := (((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto.comp (hL.1 T))
    rw [hE T] at hCoord
    apply hCoord.congr'
    filter_upwards with k
    exact congrArg (fun z : Chamber n => z.val i)
      (hf T (strictApprox x k) (fun t => X k t ω) (field D ω) (hC k)
        (fun t _ => hS k t) (fun t _ j => hQ k t j)).symm

omit [IsProbabilityMeasure μ] in
/-- Restart an actual additive trajectory at a deterministic time on the shifted basis. -/
theorem shift_additive_solution {s : ℂ} (D : BrownianBasis n Ω μ)
    {x : Chamber n} {Y : Time → Ω → Chamber n} (hY : IsAdditiveHPSolution s D x Y)
    (hEntry : ∀ᵐ ω ∂μ, ∀ t : Time, 0 < t → Strict (Y t ω)) (r : Time) :
    IsAdditiveHPSolutionFrom s (D.shift r) (Y r) (fun t ω => Y (r + t) ω) := by
  have hAdapt (t : Time) : StronglyMeasurable[(D.shift r).filtration t] (Y (r + t)) :=
    hY.adapted (r + t)
  refine ⟨Eventually.of_forall (fun _ => by simp only [add_zero]), hAdapt,
    hY.continuous.mono (fun _ hc => hc.comp (continuous_const.add continuous_id)), ?_, ?_, ?_⟩
  · filter_upwards [hY.driftIntegrable] with ω hi
    exact fun t i => (shift_additive_drift_data s (fun u => Y u ω) r t i (fun v => hi v i)).1
  · filter_upwards [hY.driftIntegrable, hY.equation] with ω hi he
    intro t i
    have hrt : (r : ℝ) ≤ ((r + t : Time) : ℝ) := NNReal.coe_le_coe.mpr le_self_add
    have heR := he r i
    have heRT := he (r + t) i
    have hInt := intervalIntegral.integral_add_adjacent_intervals (hi r i)
      ((hi r i).symm.trans (hi (r + t) i))
    rw [intervalIntegral.integral_of_le r.coe_nonneg, intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le (r + t).coe_nonneg] at hInt
    rw [BrownianBasis.shift_B_sub, add_zero,
      (shift_additive_drift_data s (fun u => Y u ω) r t i (fun v => hi v i)).2]
    linarith only [heR, heRT, hInt]
  · filter_upwards [hEntry] with ω hs
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have ht : 0 < u.toNNReal := Real.toNNReal_pos.mpr hu
    exact hs _ (lt_of_lt_of_le ht le_add_self)

theorem isEndpointTrajectory_of_strictEvaluator {s : ℂ}
    {f : Time → Chamber n × BrownianField n → Chamber n}
    (hf : EvaluatesStrictPrefix s f) (D : BrownianBasis n Ω μ)
    {x : Chamber n} {Y : Time → Ω → Chamber n} (hY : IsAdditiveHPSolution s D x Y)
    (hEntry : ∀ᵐ ω ∂μ, ∀ t : Time, 0 < t → Strict (Y t ω)) :
    IsEndpointTrajectory D (completeEndpoint f) x Y := by
  refine ⟨fun t => (hY.adapted t).measurable, hY.initial, ?_⟩
  intro r t
  rcases eq_or_ne r 0 with rfl | hr
  · let Z := fun u ω => Y (0 + u) ω
    have hz := shift_additive_solution D hY hEntry 0
    have hZ : IsAdditiveHPSolution s (D.shift 0) x Z := by
      refine ⟨hz.initial.trans hY.initial, hz.adapted, hz.continuous, hz.driftIntegrable, ?_, hz.strict⟩
      filter_upwards [hz.equation, hY.initial] with ω hEq h₀
      intro u i
      simpa only [h₀] using hEq u i
    have hZs : ∀ᵐ ω ∂μ, ∀ u : Time, 0 < u → Strict (Z u ω) := by
      simpa only [Z, zero_add] using hEntry
    filter_upwards [completeEndpoint_eq_of_path hf (D.shift 0) hZ hZs, hY.initial] with ω h h₀
    change Z t ω = completeEndpoint f t (Y 0 ω, field (D.shift 0) ω)
    rw [h₀]
    exact (h t).symm
  · have hShift := shift_additive_solution D hY hEntry r
    filter_upwards [hShift.continuous, hShift.equation, hEntry] with ω hC hQ hs
    have hPos : 0 < r := pos_of_ne_zero hr
    have hSr : Strict (Y r ω) := hs r hPos
    change Y (r + t) ω = completeEndpoint f t (Y r ω, field (D.shift r) ω)
    rw [completeEndpoint, ite_eq_left hSr]
    exact (hf t (Y r ω) (fun u => Y (r + u) ω) (field (D.shift r) ω) hC
      (fun u _ => hs _ (hPos.trans_le le_self_add)) (fun u _ i => hQ u i)).symm

noncomputable def gapClip (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem gapClip_pos (k : ℕ) : 0 < gapClip k := by unfold gapClip; positivity

noncomputable def clippedVector (s : ℂ) (n : ℕ) (k : ℕ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => clippedParticleDrift s n (gapClip k) i z

private theorem clippedVector_lipschitz (s : ℂ) (n k : ℕ) :
    ∃ L : ℝ≥0, LipschitzWith L (clippedVector s n k) := by
  classical
  choose L hL using clippedParticleDrift_lipschitz (n := n) s (gapClip_pos k)
  let C : ℝ≥0 := ∑ i, L i
  refine ⟨C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg C.coe_nonneg dist_nonneg)).mpr
  intro i
  have hi : L i ≤ C := Finset.single_le_sum (fun j _ => show (0 : ℝ≥0) ≤ L j from bot_le)
    (Finset.mem_univ i)
  rw [Pi.sub_apply, ← dist_eq_norm]
  exact ((hL i).dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) dist_nonneg)

noncomputable def scaleField (W : BrownianField n) : BrownianField n :=
  fun t i => Real.sqrt 2 * W t i

private theorem measurable_scaleField (n : ℕ) : Measurable (scaleField (n := n)) :=
  Measurable.of_eval fun t => Measurable.of_eval fun i => measurable_const.mul
    ((measurable_pi_apply i).comp (measurable_pi_apply t))

/-- Measurable cutoff endpoint on the strict chamber at positive horizons. -/
noncomputable def strictEndpoint (s : ℂ) (n : ℕ) (t : Time)
    (z : Chamber n × BrownianField n) : Chamber n :=
  rowLimit (fun k p => AdditiveEuler.endpoint (clippedVector s n k) (t, p.1.val, scaleField p.2)) z

theorem measurable_strictEndpoint (s : ℂ) (n : ℕ) (t : Time) : Measurable (strictEndpoint s n t) := by
  apply measurable_rowLimit
  intro k
  obtain ⟨L, hL⟩ := clippedVector_lipschitz s n k
  exact (AdditiveEuler.measurable_endpoint_of_lipschitz hL).comp
    (measurable_const.prodMk ((measurable_subtype_coe.comp measurable_fst).prodMk
      ((measurable_scaleField n).comp measurable_snd)))

theorem strictEndpoint_evaluates (s : ℂ) (n : ℕ) : EvaluatesStrictPrefix s (strictEndpoint s n) := by
  intro T x Y W hY hS hEq
  obtain ⟨δ, hδ, hGap⟩ := exists_uniform_gap_on_prefix hY T hS
  apply rowLimit_eq
  intro i
  apply tendsto_const_nhds.congr'
  have hClip : Tendsto gapClip atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hClip.eventually (gt_mem_nhds hδ)] with k hk
  obtain ⟨L, hL⟩ := clippedVector_lipschitz s n k
  have he (u : Time) (hu : u ≤ T) (j : Fin n) :
      (Y u).val j = x.val j + ((scaleField W) u j - (scaleField W) 0 j) +
        ∫ r in Ioc (0 : ℝ) (u : ℝ), clippedVector s n k (Y r.toNNReal).val j := by
    have hIntegral : (∫ r in Ioc (0 : ℝ) (u : ℝ), clippedVector s n k (Y r.toNNReal).val j) =
        ∫ r in Ioc (0 : ℝ) (u : ℝ), additiveParticleDrift s j (Y r.toNNReal) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact clippedParticleDrift_agrees s j (Y r.toNNReal) (fun a b hab =>
        hk.le.trans (hGap r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hu) a b hab))
    rw [hIntegral]
    simpa only [scaleField, mul_sub] using hEq u hu j
  have hVal := AdditiveEuler.endpoint_eq_of_coordinate_equations hL (continuous_subtype_val.comp hY) he
  exact (congrFun hVal i).symm

end AdditiveEndpoint

open EndpointSemigroup AdditiveEndpoint

/-- The endpoint in the paper's original Hua–Pickrell coordinates. -/
noncomputable def hpEndpoint (s : ℂ) (n : ℕ) (t : Time)
    (z : Chamber n × BrownianField n) : Chamber n :=
  sinhChamber (completeEndpoint (strictEndpoint s n) t (arsinhChamber z.1, z.2))

theorem measurable_hpEndpoint (s : ℂ) (n : ℕ) (t : Time) : Measurable (hpEndpoint s n t) :=
  (continuous_sinhChamber n).measurable.comp
    ((measurable_completeEndpoint (measurable_strictEndpoint s n) t).comp
      (((continuous_arsinhChamber n).measurable.comp measurable_fst).prodMk measurable_snd))

theorem isEndpointTrajectory_hp {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : ℂ} (D : BrownianBasis n Ω μ)
    {x : Chamber n} {X : Time → Ω → Chamber n} (hX : IsStrongHPPath s D x X) :
    IsEndpointTrajectory D (hpEndpoint s n) x X := by
  have hAdd := isAdditiveHPSolution_arsinh D hX.1
  have hEntry := hX.2.1.mono fun _ h t ht => Real.arsinh_strictMono.comp (h t ht)
  have hE := isEndpointTrajectory_of_strictEvaluator (strictEndpoint_evaluates s n) D hAdd hEntry
  refine ⟨fun t => (hX.1.1.adapted t).measurable, hX.1.1.initial, ?_⟩
  intro r t
  filter_upwards [hE.restart r t] with ω hω
  have h := congrArg sinhChamber hω
  simpa only [hpEndpoint, sinhChamber_arsinhChamber] using h

theorem hpEndpointTrajectories_reference (s : ℂ) (n : ℕ) (hn : 0 < n) (x : Chamber n) :
    ∃ X : Time → (Fin n → Time → ℝ) → Chamber n,
      IsEndpointTrajectory (referenceBasis n) (hpEndpoint s n) x X := by
  obtain ⟨X, hX⟩ := singularStartInput.{0} s n hn (Fin n → Time → ℝ)
    (referenceMeasure n) (referenceBasis n) x
  exact ⟨X, isEndpointTrajectory_hp (referenceBasis n) hX⟩

/-- The actual conservative finite-level Hua–Pickrell semigroup, constructed from its SDE. -/
noncomputable def hpMarkovSemigroup (s : ℂ) (n : ℕ) (hn : 0 < n) : MarkovSemigroup (Chamber n) :=
  canonicalMarkovSemigroup (hpEndpoint s n) (measurable_hpEndpoint s n)
    (hpEndpointTrajectories_reference s n hn)

universe u

/-- The finite semigroup is the Markov transition law on every supplied Brownian basis. -/
theorem realizes_hpMarkovSemigroup (s : ℂ) (n : ℕ) (hn : 0 < n) :
    RealizesHPSDE.{u} s n (hpMarkovSemigroup s n hn) := by
  intro Ω _ μ _ D x
  obtain ⟨X, hX⟩ := singularStartInput.{u} s n hn Ω μ D x
  exact ⟨X, hX, hasTransitionLaw_canonical_of_endpoint (hpEndpoint s n) (measurable_hpEndpoint s n)
    (hpEndpointTrajectories_reference s n hn) D (isEndpointTrajectory_hp D hX)⟩



theorem lemma42_of_canonicalInteriorDensities
    (h : ∀ (s : ℂ) (n : ℕ) (hn : 0 < n),
      ∃ (p : TransitionDensity) (P : MarkovSemigroup ℝ),
        IsScalarDiffusion.{u} (drift s n) P p ∧ HasHPInteriorDensity s p (hpMarkovSemigroup s n hn)) :
    Lemma42.{u} := by
  intro s n hn
  obtain ⟨p, P, hp, hd⟩ := h s n hn
  have hHP : IsFiniteHPSemigroup.{u} s n (hpMarkovSemigroup s n hn) :=
    ⟨p, P, hp, hd, realizes_hpMarkovSemigroup s n hn⟩
  exact ⟨_, hHP, fun _ hQ => finiteHPSemigroup_unique hQ hHP⟩

end HuaPickrell
