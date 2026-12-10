module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartCountable
public import LaguerreEvolution.Internal.CountableStoppingApproximation
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The whole actual scalar Brownian future at a finite stopping time, with
the law and independence obtained by countable upward clock approximation. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction

namespace InterlacingDiffusions.Stochastic

private theorem upwardTimeGrid_range_countable {Ω : Type*}
    (r : Ω → ℝ≥0) (n : ℕ) : (range (fun ω => upwardTimeGrid n (r ω))).Countable := by
  apply (countable_range (fun j : ℕ => (j : ℝ≥0) / ((n : ℝ≥0) + 1))).mono
  rintro _ ⟨ω, rfl⟩
  exact ⟨Nat.ceil (((n : ℝ≥0) + 1) * r ω), rfl⟩

private theorem brownianFuture_upwardTimeGrid_tendsto
    {Ω E : Type*} [NormedAddCommGroup E] {B : ℝ≥0 → Ω → E} {r : Ω → ℝ≥0} {ω : Ω}
    (hc : Continuous (B · ω)) (t : ℝ≥0) :
    Tendsto (fun n => brownianFuture B (fun z => upwardTimeGrid n (r z)) ω t)
      atTop (𝓝 (brownianFuture B r ω t)) := by
  have h := upwardTimeGrid_tendsto (r ω)
  exact ((hc.tendsto _).comp (h.add tendsto_const_nhds)).sub ((hc.tendsto _).comp h)

/-- Evaluation after an actual finite stopping time is almost everywhere
measurable as one entire raw path. A common event of path continuity
suffices even on the uncountable product of observation times. -/
theorem brownianFuture_aemeasurable_of_stoppingTime
    {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 m}
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {B : ℝ≥0 → Ω → E} (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    AEMeasurable (brownianFuture B r) P := by
  let X (n : ℕ) := brownianFuture B (fun ω => upwardTimeGrid n (r ω))
  have hX (n : ℕ) : Measurable (X n) :=
    brownianFuture_measurable_of_countable_range hBm
      (stopping_time_nnreal_measurable (upwardTimeGrid_isStoppingTime ℱ r hr n))
      (upwardTimeGrid_range_countable r n)
  let Y (ω : Ω) (t : ℝ≥0) := limUnder atTop (fun n => X n ω t)
  have hYm : Measurable Y := .of_eval fun t =>
    (StronglyMeasurable.limUnder
      (fun n => ((measurable_pi_apply t).comp (hX n)).stronglyMeasurable)).measurable
  refine hYm.aemeasurable.congr ?_
  filter_upwards [hBc] with ω hc
  funext t
  exact (brownianFuture_upwardTimeGrid_tendsto hc t).limUnder_eq

/-- Continuous vector-valued processes with the deterministic future-law
factorization inherit it at every finite stopping clock. -/
theorem brownianFuture_map_restrict_of_stoppingTime_of_deterministic
    {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → E}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hLaw : ∀ a : ℝ≥0, IdentDistrib (brownianFuture B (fun _ => a)) (fun ω t => B t ω) P P)
    (hInd : ∀ a : ℝ≥0,
      Indep (MeasurableSpace.comap (brownianFuture B (fun _ => a)) inferInstance) (ℱ a) P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    (P.restrict A).map (brownianFuture B r) = P A • P.map (fun ω t => B t ω) := by
  let X := brownianFuture B r
  let Xn (n : ℕ) := brownianFuture B (fun ω => upwardTimeGrid n (r ω))
  let ν := P A • P.map (fun ω t => B t ω)
  have hStop (n : ℕ) : IsStoppingTime ℱ (fun ω => (upwardTimeGrid n (r ω) : WithTop ℝ≥0)) :=
    upwardTimeGrid_isStoppingTime ℱ r hr n
  have hXn (n : ℕ) : Measurable (Xn n) :=
    brownianFuture_measurable_of_countable_range hBm (stopping_time_nnreal_measurable (hStop n))
      (upwardTimeGrid_range_countable r n)
  have hXm : AEMeasurable X (P.restrict A) :=
    (brownianFuture_aemeasurable_of_stoppingTime hBm hBc hr).mono_measure Measure.restrict_le_self
  have hSeq (n : ℕ) : (P.restrict A).map (Xn n) = ν :=
    brownianFuture_map_restrict_countable hBm hLaw hInd
      (hStop n) (upwardTimeGrid_range_countable r n)
      ((hr.measurableSpace_mono (hStop n)
        (fun ω => WithTop.coe_le_coe.mpr (upwardTimeGrid_bounds n (r ω)).1)) A hA)
  have hFin : IsFiniteMeasure ν := hSeq 0 ▸ inferInstance
  let F (I : Finset ℝ≥0) := ν.map I.restrict
  have hI : IsProjectiveLimit ((P.restrict A).map X) F := by
    intro J
    have hR : Measurable (J.restrict : (ℝ≥0 → E) → (J → E)) :=
      Measurable.of_eval fun j => measurable_pi_apply j.1
    rw [AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hXm]
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have hXR : AEMeasurable (J.restrict ∘ X) (P.restrict A) := hR.comp_aemeasurable hXm
    rw [integral_map hXR f.continuous.aestronglyMeasurable]
    have hBcr : ∀ᵐ ω ∂(P.restrict A), Continuous (B · ω) :=
      ae_mono Measure.restrict_le_self hBc
    have hConv := tendsto_integral_of_dominated_convergence (μ := P.restrict A)
      (F := fun n ω => f (J.restrict (Xn n ω))) (f := fun ω => f (J.restrict (X ω)))
      (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (hR.comp (hXn n))).aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _)
      (hBcr.mono fun ω hc => (f.continuous.tendsto _).comp
        (tendsto_pi_nhds.mpr fun t => brownianFuture_upwardTimeGrid_tendsto hc t.1))
    have hInt (n : ℕ) :
        ∫ ω, f (J.restrict (Xn n ω)) ∂(P.restrict A) = ∫ x, f x ∂(F J) := by
      change (∫ ω, f ((J.restrict ∘ Xn n) ω) ∂(P.restrict A)) = _
      rw [← integral_map (hR.comp (hXn n)).aemeasurable f.continuous.aestronglyMeasurable,
        ← Measure.map_map hR (hXn n), hSeq n]
    simp_rw [hInt] at hConv
    exact tendsto_nhds_unique hConv tendsto_const_nhds
  change (P.restrict A).map X = ν
  exact hI.unique (fun _ => rfl)

/-- Conditional future-law factorization at a finite stopping clock with
respect to its actual stopped sigma algebra. The map uses the literal
recentered Brownian path on the original sample space. -/
theorem brownianFuture_map_restrict_of_stoppingTime
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (ℱ s) P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    (P.restrict A).map (brownianFuture B r) = P A • P.map (fun ω t => B t ω) := by
  have hBm (t) : Measurable (B t) := ((hBa t).mono (ℱ.le t)).measurable
  exact brownianFuture_map_restrict_of_stoppingTime_of_deterministic hBm hB.cont
    (brownianFuture_identDistrib_const hB hBm) (brownianFuture_indep_const hBa hind) hr hA

/-- The deterministic future-law factorization implies whole-path
independence from the supplied past at each finite stopping clock. -/
theorem brownianFuture_indep_of_stoppingTime_of_deterministic
    {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → E}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hLaw : ∀ a : ℝ≥0, IdentDistrib (brownianFuture B (fun _ => a)) (fun ω t => B t ω) P P)
    (hInd : ∀ a : ℝ≥0,
      Indep (MeasurableSpace.comap (brownianFuture B (fun _ => a)) inferInstance) (ℱ a) P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    Indep (MeasurableSpace.comap (brownianFuture B r) inferInstance) hr.measurableSpace P := by
  simp only [Indep, Kernel.Indep, Kernel.IndepSets, ae_dirac_eq, eventually_pure, Kernel.const_apply]
  rintro U A ⟨C, hC, rfl⟩ hA
  have hx := brownianFuture_aemeasurable_of_stoppingTime hBm hBc hr
  have hmap A (hA : MeasurableSet[hr.measurableSpace] A) :
      P ((brownianFuture B r ⁻¹' C) ∩ A) = P A * (P.map (fun ω t => B t ω)) C := by
    have h := congrArg (fun ν : Measure (ℝ≥0 → E) => ν C)
      (brownianFuture_map_restrict_of_stoppingTime_of_deterministic hBm hBc hLaw hInd hr hA)
    have hxr := hx.mono_measure (Measure.restrict_le_self (s := A))
    simpa only [Measure.map_apply_of_aemeasurable hxr hC,
      Measure.restrict_apply₀' ((hr.measurableSpace_le A hA).nullMeasurableSet),
      Measure.smul_apply, smul_eq_mul] using h
  have hMass := hmap univ MeasurableSet.univ
  rw [inter_univ, measure_univ, one_mul] at hMass
  rw [hmap A hA, hMass, mul_comm]

/-- The literal whole recentered Brownian path is independent of the
original filtration stopped at the actual finite clock. -/
theorem brownianFuture_indep_of_stoppingTime
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (ℱ s) P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    Indep (MeasurableSpace.comap (brownianFuture B r) inferInstance) hr.measurableSpace P := by
  have hBm (t) : Measurable (B t) := ((hBa t).mono (ℱ.le t)).measurable
  exact brownianFuture_indep_of_stoppingTime_of_deterministic hBm hB.cont
    (brownianFuture_identDistrib_const hB hBm) (brownianFuture_indep_const hBa hind) hr

/-- The actual recentered future path at a finite stopping time has the
same product-path law as the original Brownian motion. -/
theorem brownianFuture_identDistrib_of_stoppingTime
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (ℱ s) P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    IdentDistrib (brownianFuture B r) (fun ω t => B t ω) P P := by
  have hBm (t) : Measurable (B t) := ((hBa t).mono (ℱ.le t)).measurable
  refine ⟨brownianFuture_aemeasurable_of_stoppingTime hBm hB.cont hr,
    (Measurable.of_eval hBm).aemeasurable, ?_⟩
  simpa using brownianFuture_map_restrict_of_stoppingTime hB hBa hind hr
    (A := univ) MeasurableSet.univ

/-- The actual recentered process at a finite stopping time is Brownian
on the original probability space. -/
theorem brownianFuture_isBrownianReal_of_stoppingTime
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (ℱ s) P)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    IsBrownianReal (fun t ω => B (r ω + t) ω - B (r ω) ω) P := by
  have hX := brownianFuture_identDistrib_of_stoppingTime hB hBa hind hr
  refine ⟨⟨fun I => ?_⟩, ?_⟩
  · have hR : Measurable (I.restrict : (ℝ≥0 → ℝ) → (I → ℝ)) :=
      Measurable.of_eval fun j => measurable_pi_apply j.1
    exact ⟨hR.comp_aemeasurable hX.aemeasurable_fst,
      (hX.comp hR).map_eq.trans (hB.hasLaw I).map_eq⟩
  · filter_upwards [hB.cont] with ω hc
    exact (hc.comp (continuous_const.add continuous_id)).sub continuous_const

end InterlacingDiffusions.Stochastic
