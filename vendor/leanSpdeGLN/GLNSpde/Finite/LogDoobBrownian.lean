module

public import GLNSpde.Finite.LogDoobRestart
public import GLNSpde.Finite.KilledLogConstruction

/-! The actual family of finite-horizon Doob laws, with the strict
Proposition 2.1 transition rule at every deterministic restart. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open InterlacingDiffusions.Stochastic
open scoped NNReal ENNReal

namespace GLNSpde

private theorem continuousMap_comap_coe {n : ℕ} :
    (inferInstance : MeasurableSpace (LogRowPath n)) =
      MeasurableSpace.comap (fun p : LogRowPath n => fun t => p t) MeasurableSpace.pi := by
  calc
    _ = ⨆ t : ℝ≥0, (inferInstance : MeasurableSpace (Fin n → ℝ)).comap
        (fun p : LogRowPath n => p t) := ContinuousMap.measurableSpace_eq_iSup_comap_eval
    _ = _ := by
      change _ = MeasurableSpace.comap (fun p : LogRowPath n => fun t => p t)
        (⨆ t : ℝ≥0, (inferInstance : MeasurableSpace (Fin n → ℝ)).comap
          (fun f : ℝ≥0 → Fin n → ℝ => f t))
      simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]

theorem map_logRowPath_eq_of_eval_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {n : ℕ} {P : Measure Ω} {Q : Measure Ω'} {U : Ω → LogRowPath n} {V : Ω' → LogRowPath n}
    (hU : Measurable U) (hV : Measurable V)
    (hEq : P.map (fun ω t => U ω t) = Q.map (fun ω t => V ω t)) :
    P.map U = Q.map V := by
  apply Measure.ext
  intro S hS
  have hS' : @MeasurableSet (LogRowPath n)
      (MeasurableSpace.comap (fun p : LogRowPath n => fun t => p t) MeasurableSpace.pi) S :=
    (continuousMap_comap_coe (n := n)) ▸ hS
  obtain ⟨A, hA, rfl⟩ := hS'
  rw [Measure.map_apply hU ((Measurable.of_eval
      (fun t => ContinuousMap.measurable_eval t)) hA),
    Measure.map_apply hV ((Measurable.of_eval (fun t => ContinuousMap.measurable_eval t)) hA)]
  change P ((fun ω t => U ω t) ⁻¹' A) = Q ((fun ω t => V ω t) ⁻¹' A)
  have hUm : Measurable (fun ω t => U ω t) :=
    Measurable.of_eval (fun t => (ContinuousMap.measurable_eval t).comp hU)
  have hVm : Measurable (fun ω t => V ω t) :=
    Measurable.of_eval (fun t => (ContinuousMap.measurable_eval t).comp hV)
  rw [← Measure.map_apply hUm hA, hEq, Measure.map_apply hVm hA]

variable {n : ℕ}

/-- The concrete continuous path of independent log increments including
the common constant drift, initially zero. -/
abbrev constructedLogIncrementPath (θ : ℝ) : ConstructedLogBrownianSpace n → LogRowPath n :=
  constructedIndependentLogBrownianPath θ 0

theorem measurable_constructedLogIncrementPath (θ : ℝ) :
    Measurable (constructedLogIncrementPath (n := n) θ) :=
  constructedIndependentLogBrownianPath_measurable θ 0

theorem constructedLogFuture_indep (θ : ℝ) (x : Fin n → ℝ) (s : ℝ≥0) :
    Indep (MeasurableSpace.comap
      (glLogFuturePath (constructedIndependentLogBrownian_continuous θ x) s) inferInstance)
      (constructedLogBrownianFiltration n s) (constructedLogBrownianMeasure n) := by
  apply indep_glLogFuturePath
    (independentLogBrownian_adapted (constructedLogBrownianDriver_adapted n) θ x).adapted
    (constructedIndependentLogBrownian_continuous θ x) _ s
  intro u t hu
  apply indep_of_indep_of_le_left
    (constructedLogBrownianDriver_vector_increment_indep n u t hu)
  refine MeasurableSpace.comap_le_comap_of_eq_comp
    (fun v : Fin n → ℝ => fun i => glLogDrift θ n * ((t - u : ℝ≥0) : ℝ) + v i)
    (Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i)) ?_
  funext ω i
  dsimp [constructedIndependentLogBrownian, independentLogBrownian]
  rw [NNReal.coe_sub hu]
  ring

/-- Stationarity of the entire recentered log path in the compact-open Borel
space, obtained from the checked finite-family Brownian restart. -/
theorem constructedLogFuture_map (θ : ℝ) (x : Fin n → ℝ) (s : ℝ≥0) :
    (constructedLogBrownianMeasure n).map
      (glLogFuturePath (constructedIndependentLogBrownian_continuous θ x) s) =
      (constructedLogBrownianMeasure n).map (constructedLogIncrementPath θ) := by
  apply map_logRowPath_eq_of_eval_map_eq
  · apply measurable_glLogFuturePath
    intro t
    exact ((independentLogBrownian_adapted (constructedLogBrownianDriver_adapted n) θ x t).mono
      ((constructedLogBrownianFiltration n).le t)).measurable
  · exact measurable_constructedLogIncrementPath θ
  have h := brownianVectorFuture_identDistrib_const (constructedLogBrownianDriver_brownian n)
    (fun i t => ((constructedLogBrownianDriver_adapted n i t).mono
      ((constructedLogBrownianFiltration n).le t)).measurable)
    (constructedLogBrownianDriver_independent n) s
  let addDrift (b : ℝ≥0 → Fin n → ℝ) (t : ℝ≥0) (i : Fin n) : ℝ :=
    glLogDrift θ n * (t : ℝ) + b t i
  have hD : Measurable addDrift := Measurable.of_eval fun t => Measurable.of_eval fun i =>
    measurable_const.add ((measurable_pi_apply i).comp (measurable_pi_apply t))
  have hmap := (h.comp hD).map_eq
  convert hmap using 2
  · funext ω t i
    change x i + glLogDrift θ n * ((s + t : ℝ≥0) : ℝ) +
        constructedLogBrownianDriver n i (s + t) ω -
        (x i + glLogDrift θ n * (s : ℝ) + constructedLogBrownianDriver n i s ω) =
      glLogDrift θ n * (t : ℝ) + (constructedLogBrownianDriver n i (s + t) ω -
        constructedLogBrownianDriver n i s ω)
    rw [NNReal.coe_add]
    ring
  · funext ω t i
    change 0 + glLogDrift θ n * (t : ℝ) + constructedLogBrownianDriver n i t ω = _
    rw [zero_add]
    rfl

/-- The actual horizon change of law for a fixed strictly ordered log row. -/
def constructedLogDoobMeasure (θ : ℝ) (x : StrictY n) (T : ℝ≥0) :
    Measure (ConstructedLogBrownianSpace n) :=
  glLogDoobPathMeasure θ (constructedLogBrownianMeasure n)
    (constructedIndependentLogBrownian θ x.val) T x

private theorem constructedLogDoobMeasure_zero (θ : ℝ) (x : StrictY n) :
    constructedLogDoobMeasure θ x 0 = constructedLogBrownianMeasure n := by
  have hs : (collisionEvent (constructedIndependentLogBrownian θ x.val) 0)ᶜ = univ := by
    ext ω
    simp only [mem_compl_iff, mem_univ, iff_true]
    rintro ⟨t, ht, hbad⟩
    have he : t = 0 := le_antisymm ht bot_le
    rw [he, constructedIndependentLogBrownian_zero] at hbad
    exact hbad x.property.injective
  have hw : (fun ω => glLogDoobWeight θ 0 x.val
      (constructedIndependentLogBrownian θ x.val 0 ω)) = fun _ => 1 := by
    funext ω
    rw [constructedIndependentLogBrownian_zero]
    have hxv : 0 < glLogVandermonde x.val := vandermonde_pos
      (Real.exp_strictMono.comp x.property)
    simp [glLogDoobWeight, hxv.ne']
  rw [constructedLogDoobMeasure, glLogDoobPathMeasure, hs, Measure.restrict_univ, hw]
  exact withDensity_one

theorem constructedLogDoobMeasure_terminal (θ : ℝ) (x : StrictY n) (T : ℝ≥0) :
    (constructedLogDoobMeasure θ x T).map (constructedIndependentLogBrownian θ x.val T) =
      (glLogDoobKernel θ n T x).map Subtype.val := by
  by_cases ht : T = 0
  · subst T
    rw [constructedLogDoobMeasure_zero, glLogDoobKernel, ite_eq_left rfl, Kernel.id_apply,
      Measure.map_dirac' measurable_subtype_coe]
    have hX : constructedIndependentLogBrownian θ x.val 0 = fun _ => x.val :=
      funext (constructedIndependentLogBrownian_zero θ x.val)
    rw [hX, Measure.map_const, measure_univ, one_smul]
  have ha := independentLogBrownian_adapted (constructedLogBrownianDriver_adapted n) θ x.val
  have hc := constructedIndependentLogBrownian_continuous θ x.val
  exact map_glLogDoobPathMeasure_terminal θ (constructedLogBrownianMeasure n)
    (constructedIndependentLogBrownian θ x.val) ht x
    (ae_of_all _ (constructedIndependentLogBrownian_zero θ x.val)) (ae_of_all _ hc)
    ((constructedLogBrownianFiltration n).le T _
      (measurableSet_collisionEvent (constructedLogBrownianFiltration n) _ ha hc T))
    (((ha T).mono ((constructedLogBrownianFiltration n).le T)).measurable)
    (constructedIndependentLogBrownian_killed_chamberLaw θ x.val x.property ht)

instance constructedLogDoobMeasure_isProbability (θ : ℝ) (x : StrictY n) (T : ℝ≥0) :
    IsProbabilityMeasure (constructedLogDoobMeasure θ x T) := by
  have hX : Measurable (constructedIndependentLogBrownian θ x.val T) :=
    ((constructedIndependentLogBrownian_adapted θ x.val T).mono
      ((constructedLogBrownianFiltration n).le T)).measurable
  constructor
  calc
    _ = ((constructedLogDoobMeasure θ x T).map
        (constructedIndependentLogBrownian θ x.val T)) univ := by
      rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ]
    _ = 1 := by
      rw [constructedLogDoobMeasure_terminal, Measure.map_apply measurable_subtype_coe
        MeasurableSet.univ, preimage_univ, measure_univ]

theorem constructedLogDoobMeasure_ae_strictMono (θ : ℝ) (x : StrictY n) (T : ℝ≥0) :
    ∀ᵐ ω ∂constructedLogDoobMeasure θ x T, ∀ t ≤ T,
      StrictMono (constructedIndependentLogBrownian θ x.val t ω) := by
  have ha := independentLogBrownian_adapted (constructedLogBrownianDriver_adapted n) θ x.val
  have hc := constructedIndependentLogBrownian_continuous θ x.val
  exact glLogDoobPathMeasure_ae_strictMono θ (constructedLogBrownianMeasure n)
    (constructedIndependentLogBrownian θ x.val) T x
    (ae_of_all _ (constructedIndependentLogBrownian_zero θ x.val)) (ae_of_all _ hc)
    ((constructedLogBrownianFiltration n).le T _
      (measurableSet_collisionEvent (constructedLogBrownianFiltration n) _ ha hc T))

/-- Evaluation of the restarted path test against the checked Gaussian
input path law. It agrees with the strict Doob kernel at all horizons. -/
theorem lintegral_glLogRestartPayoff_constructed (θ : ℝ) (z : StrictY n) (T : ℝ≥0)
    {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, glLogRestartPayoff θ T f (z.val, p)
      ∂(constructedLogBrownianMeasure n).map (constructedLogIncrementPath θ)) =
      ∫⁻ y : StrictY n, f y.val ∂glLogDoobKernel θ n T z := by
  let X := constructedIndependentLogBrownian θ z.val
  let P := constructedLogBrownianMeasure n
  let W := constructedLogIncrementPath (n := n) θ
  let F := constructedLogBrownianFiltration n
  have ha := independentLogBrownian_adapted (constructedLogBrownianDriver_adapted n) θ z.val
  have hX : Measurable (X T) := ((ha T).mono (F.le T)).measurable
  have hC : MeasurableSet (collisionEvent X T) := F.le T _
    (measurableSet_collisionEvent F X ha (constructedIndependentLogBrownian_continuous θ z.val) T)
  have hw : Measurable W := measurable_constructedLogIncrementPath θ
  have hra (t : ℝ≥0) (ω : ConstructedLogBrownianSpace n) :
      glLogRestartedOnPair t (z.val, W ω) = X t ω := by
    funext i
    change z.val i + (0 + glLogDrift θ n * (t : ℝ) + constructedLogBrownianDriver n i t ω) =
      z.val i + glLogDrift θ n * (t : ℝ) + constructedLogBrownianDriver n i t ω
    rw [zero_add, add_assoc]
  have hset (ω : ConstructedLogBrownianSpace n) :
      (z.val, W ω) ∈ (collisionEvent glLogRestartedOnPair T)ᶜ ↔
        ω ∈ (collisionEvent X T)ᶜ := by
    simp only [mem_compl_iff, collisionEvent, mem_ofPred_eq, hra]
  have hmap : (∫⁻ p, glLogRestartPayoff θ T f (z.val, p) ∂P.map W) =
      ∫⁻ ω, glLogRestartPayoff θ T f (z.val, W ω) ∂P := by
    have hpay : Measurable (fun p : LogRowPath n => glLogRestartPayoff θ T f (z.val, p)) :=
      (measurable_glLogRestartPayoff θ T hf).comp (measurable_const.prodMk measurable_id)
    exact lintegral_map hpay hw
  rw [hmap]
  calc
    _ = ∫⁻ ω, f (X T ω) ∂constructedLogDoobMeasure θ z T := by
      have hwgt : Measurable (fun ω => glLogDoobWeight θ T z.val (X T ω)) :=
        (measurable_glLogDoobWeight θ T z.val).comp hX
      have htest : Measurable (fun ω => f (X T ω)) := hf.comp hX
      change _ = ∫⁻ ω, f (X T ω) ∂(P.restrict (collisionEvent X T)ᶜ).withDensity
          (fun ω => glLogDoobWeight θ T z.val (X T ω))
      rw [lintegral_withDensity_eq_lintegral_mul _ hwgt htest, ← lintegral_indicator hC.compl]
      apply lintegral_congr
      intro ω
      unfold glLogRestartPayoff
      by_cases hω : ω ∈ (collisionEvent X T)ᶜ
      · rw [indicator_of_mem hω, indicator_of_mem ((hset ω).mpr hω), hra]
        rfl
      · rw [indicator_of_notMem hω, indicator_of_notMem (mt (hset ω).mp hω)]
    _ = ∫⁻ y, f y ∂(constructedLogDoobMeasure θ z T).map (X T) := (lintegral_map hf hX).symm
    _ = _ := by
      rw [constructedLogDoobMeasure_terminal, lintegral_map hf measurable_subtype_coe]

/-- Earlier events have exactly the same probability under all longer
finite-horizon Doob laws. -/
theorem constructedLogDoobMeasure_consistent (θ : ℝ) (x : StrictY n)
    {s T : ℝ≥0} (hsT : s ≤ T) {A : Set (ConstructedLogBrownianSpace n)}
    (hA : MeasurableSet[constructedLogBrownianFiltration n s] A) :
    constructedLogDoobMeasure θ x T A = constructedLogDoobMeasure θ x s A := by
  let X := constructedIndependentLogBrownian θ x.val
  let F := constructedLogBrownianFiltration n
  have ha := independentLogBrownian_adapted (constructedLogBrownianDriver_adapted n) θ x.val
  have hc := constructedIndependentLogBrownian_continuous θ x.val
  have h := glLogDoobPathMeasure_restart θ (constructedLogBrownianMeasure n) F X ha hc x
    (ae_of_all _ (constructedIndependentLogBrownian_zero θ x.val)) hsT
    (constructedLogFuture_indep θ x.val s) hA (f := fun _ => 1) measurable_const
  change (∫⁻ ω in A, (1 : ℝ≥0∞) ∂constructedLogDoobMeasure θ x T) =
    ∫⁻ ω in A, (∫⁻ p, glLogRestartPayoff θ (T - s) (fun _ => 1) (X s ω, p)
      ∂(constructedLogBrownianMeasure n).map (glLogFuturePath hc s))
      ∂constructedLogDoobMeasure θ x s at h
  rw [constructedLogFuture_map] at h
  have hone (u : ℝ≥0) : (∫⁻ ω in A, (1 : ℝ≥0∞) ∂constructedLogDoobMeasure θ x u) =
      constructedLogDoobMeasure θ x u A := by
    rw [lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  calc
    _ = (∫⁻ ω in A, (1 : ℝ≥0∞) ∂constructedLogDoobMeasure θ x T) := (hone T).symm
    _ = _ := h
    _ = (∫⁻ ω in A, (1 : ℝ≥0∞) ∂constructedLogDoobMeasure θ x s) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (constructedLogDoobMeasure_ae_strictMono θ x s)]
        with ω hω
      let z : StrictY n := ⟨X s ω, hω s le_rfl⟩
      change (∫⁻ p, glLogRestartPayoff θ (T - s) (fun _ => 1) (z.val, p)
        ∂(constructedLogBrownianMeasure n).map (constructedLogIncrementPath θ)) = 1
      rw [lintegral_glLogRestartPayoff_constructed θ z _ measurable_const, lintegral_one, measure_univ]
    _ = _ := hone s

end GLNSpde
