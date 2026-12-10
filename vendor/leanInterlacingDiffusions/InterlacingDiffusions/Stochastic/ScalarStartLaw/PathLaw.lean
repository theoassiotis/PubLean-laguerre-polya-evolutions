module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Sequences
public import LaguerreEvolution.Internal.CountableStoppingApproximation
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.PathExitStop

/-! Path-law and compact killing measurability from coordinatewise initial-state
stability. Evaluation at a variable time uses the countable grids. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The actual whole product-path law is measurably parametrised when all
finite observed path laws are. The individual coordinate maps must be
measurable in the sample. Joint parameter/sample measurability is unnecessary. -/
theorem measurable_path_law_of_measurable_finite_marginals
    {A Ω ι : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : A → Ω → ι → ℝ) (hX : ∀ a i, Measurable (fun ω => X a ω i))
    (hFin : ∀ s : Finset ι, Measurable (fun a =>
      Measure.map (fun ω (i : s) => X a ω i.val) P)) :
    Measurable (fun a => Measure.map (X a) P) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_measurableCylinders (α := fun _ : ι => ℝ)).symm
    isPiSystem_measurableCylinders
  intro G hG
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders G).mp hG
  have hEq : (fun a => Measure.map (X a) P (cylinder s S)) =
      (fun a => Measure.map (fun ω (i : s) => X a ω i.val) P S) := by
    funext a
    rw [Measure.map_apply (Measurable.of_eval (hX a)) hS.cylinder,
      Measure.map_apply (Measurable.of_eval (fun i => hX a i.val)) hS]
    rfl
  rw [hEq]
  exact (Measure.measurable_coe hS).comp (hFin s)

/-- A finite collection of scalar observations converges jointly in
measure when each observation does. -/
theorem tendstoInMeasure_finite_observations
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {X : ℕ → Ω → ι → ℝ} {Y : Ω → ι → ℝ}
    (h : ∀ i, TendstoInMeasure P (fun n ω => X n ω i) atTop (fun ω => Y ω i)) :
    TendstoInMeasure P X atTop Y := by
  classical
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let U (n : ℕ) (i : ι) := {ω | ε ≤ ‖X n ω i - Y ω i‖}
  have hC (i : ι) : Tendsto (fun n => P (U n i)) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_norm.mp (h i)) ε hε
  have hSum : Tendsto (fun n => ∑ i, P (U n i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hC i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => bot_le)
  intro n
  have hCover : {ω | ε ≤ ‖X n ω - Y ω‖} ⊆ ⋃ i, U n i := by
    intro ω hw
    by_contra hh
    have hh' : ∀ i, ‖(X n ω - Y ω) i‖ < ε := by
      intro i
      exact lt_of_not_ge (fun hi => hh (mem_iUnion.mpr ⟨i,hi⟩))
    exact (not_lt_of_ge hw) ((pi_norm_lt_iff hε).mpr hh')
  exact (measure_mono hCover).trans (by simpa only [tsum_fintype] using measure_iUnion_le (U n))

/-- Coordinatewise probabilistic continuity in a starting parameter
provides a measurable whole product-path law through its finite cylinders. -/
theorem measurable_path_law_of_coordinate_tendstoInMeasure
    {A Ω ι : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    [MeasurableSpace A] [OpensMeasurableSpace A] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : A → Ω → ι → ℝ) (hX : ∀ a i, Measurable (fun ω => X a ω i))
    (hT : ∀ (s : ℕ → A) a, Tendsto s atTop (𝓝 a) → ∀ i,
      TendstoInMeasure P (fun n ω => X (s n) ω i) atTop (fun ω => X a ω i)) :
    Measurable (fun a => Measure.map (X a) P) := by
  apply measurable_path_law_of_measurable_finite_marginals X hX
  intro s
  let L (a : A) : ProbabilityMeasure (s → ℝ) :=
    ⟨Measure.map (fun ω (i : s) => X a ω i.val) P,inferInstance⟩
  have hL : Continuous L := by
    apply continuous_iff_seqContinuous.mpr
    intro xs x hx
    have hC : TendstoInMeasure P (fun n ω (i : s) => X (xs n) ω i.val)
        atTop (fun ω (i : s) => X x ω i.val) :=
      tendstoInMeasure_finite_observations (fun i => hT xs x hx i.val)
    exact (hC.tendstoInDistribution (fun n =>
      (Measurable.of_eval (fun (i : s) => hX (xs n) i.val)).aemeasurable)).tendsto
  change Measurable (fun a => (L a : Measure (s → ℝ)))
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq (α := s → ℝ)) isPiSystem_isOpen
  intro G hG
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro x
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hL.tendsto x) hG

open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

/-- Evaluation on the time/path product sigma-algebra, defined through
countable rounded observation times. -/
def measurablePathEvaluation (q : ℝ≥0 × RealPath) : ℝ :=
  limsup (fun n => q.2 (upwardTimeGrid n q.1)) atTop

theorem measurable_measurablePathEvaluation : Measurable measurablePathEvaluation := by
  apply Measurable.limsup
  intro n
  have hm : Measurable (upwardTimeGrid n) := by
    apply measurable_of_Iic
    intro u
    let v : ℝ≥0 := (Nat.floor (u * ((n : ℝ≥0)+1)) : ℝ≥0)/((n : ℝ≥0)+1)
    have he : (upwardTimeGrid n) ⁻¹' Iic u = Iic v := by
      ext t
      exact upwardTimeGrid_le_iff n t u
    rw [he]
    exact measurableSet_Iic
  let D := range (upwardTimeGrid n)
  have hc : D.Countable :=
    (countable_range (fun j : ℕ => (j : ℝ≥0) / ((n : ℝ≥0)+1))).mono (by
      rintro _ ⟨t,rfl⟩
      exact ⟨Nat.ceil (((n : ℝ≥0)+1)*t),rfl⟩)
  let : Countable D := hc.to_subtype
  have hE : Measurable (fun q : D × RealPath => q.2 q.1.val) :=
    measurable_from_prod_countable_right (fun u => measurable_pi_apply u.val)
  have hG : Measurable (fun q : ℝ≥0 × RealPath =>
      (⟨upwardTimeGrid n q.1,mem_range_self q.1⟩ : D)) :=
    (hm.comp measurable_fst).subtype_mk
  exact hE.comp (hG.prodMk measurable_snd)

theorem measurablePathEvaluation_eq (w : RealPath) (hw : Continuous w) (t : ℝ≥0) :
    measurablePathEvaluation (t,w) = w t :=
  (hw.continuousAt.tendsto.comp (upwardTimeGrid_tendsto t)).limsup_eq

/-- A family of actual continuous sample paths with a measurable raw path
law has jointly measurable compact killed marginals in its parameter and
observation time. The compact exit clock is the literal capped clock. -/
theorem measurable_compact_killed_law_of_pathLaw
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : A → ℝ≥0 → Ω → ℝ) (hX : ∀ a t, Measurable (X a t))
    (hC : ∀ a, ∀ᵐ ω ∂P, Continuous (fun s => X a s ω))
    (hLaw : Measurable (fun a => Measure.map (fun ω s => X a s ω) P))
    (l u : ℝ) (T : ℝ≥0) :
    Measurable (fun q : A × ℝ≥0 => Measure.map (X q.1 q.2)
      (P.restrict {ω | q.2 < scalarInteriorExit (X q.1) l u T ω})) := by
  let κ : Kernel (A × ℝ≥0) RealPath :=
    ⟨fun q => Measure.map (fun ω s => X q.1 s ω) P,hLaw.comp measurable_fst⟩
  let : IsMarkovKernel κ := ⟨fun q => inferInstanceAs
    (IsProbabilityMeasure (Measure.map (fun ω s => X q.1 s ω) P))⟩
  apply Measure.measurable_of_measurable_coe
  intro S hS
  let D : Set ((A × ℝ≥0) × RealPath) := {p |
    measurablePathEvaluation (p.1.2,p.2) ∈ S ∧ p.1.2 < pathExit l u T p.2}
  have hTime : Measurable (fun p : (A × ℝ≥0) × RealPath => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hClock : Measurable (fun p : (A × ℝ≥0) × RealPath => pathExit l u T p.2) :=
    (pathExit_measurable l u T).comp measurable_snd
  have hD : MeasurableSet D :=
    (hS.preimage (measurable_measurablePathEvaluation.comp (hTime.prodMk measurable_snd))).inter
      (measurableSet_lt (α := ℝ≥0) hTime hClock)
  have hEq : (fun q : A × ℝ≥0 => Measure.map (X q.1 q.2)
      (P.restrict {ω | q.2 < scalarInteriorExit (X q.1) l u T ω}) S) =
      fun q => κ q (Prod.mk q ⁻¹' D) := by
    funext q
    have hm := hX q.1 q.2
    rw [Measure.map_apply hm hS,Measure.restrict_apply (hm hS)]
    change _ = Measure.map (fun ω s => X q.1 s ω) P (Prod.mk q ⁻¹' D)
    rw [Measure.map_apply (Measurable.of_eval (hX q.1)) (measurable_prodMk_left hD)]
    apply measure_congr
    filter_upwards [hC q.1] with ω hw
    have hEval := measurablePathEvaluation_eq (fun s => X q.1 s ω) hw q.2
    have hExit : pathExit l u T (fun s => X q.1 s ω) = scalarInteriorExit (X q.1) l u T ω :=
      pathExit_eq l u T _ hw
    change (X q.1 q.2 ω ∈ S ∧ q.2 < scalarInteriorExit (X q.1) l u T ω) =
      (measurablePathEvaluation (q.2,fun s => X q.1 s ω) ∈ S ∧
        q.2 < pathExit l u T (fun s => X q.1 s ω))
    rw [hEval,hExit]
  rw [hEq]
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) hD

end InterlacingDiffusions.Stochastic.ScalarStartLaw
