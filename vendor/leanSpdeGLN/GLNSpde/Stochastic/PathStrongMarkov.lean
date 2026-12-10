module

public import GLNSpde.Entire.GLResidual
public import LaguerreEvolution.Internal.CountableStoppingApproximation
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.Metrizable.ContinuousMap

/-! Strong Markov laws on continuous canonical path spaces from the
deterministic Markov law and continuity of bounded continuous actions. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology BoundedContinuousFunction Function
open LaguerreGeneral.Internal

namespace GLNSpde
open Draft

private def stoppingTimeGrid (k : ℕ) (t : WithTop Time) : WithTop Time :=
  WithTop.map (upwardTimeGrid k) t

private theorem stoppingTimeGrid_coe (k : ℕ) (t : Time) :
    stoppingTimeGrid k (t : WithTop Time) = (upwardTimeGrid k t : WithTop Time) := rfl

private theorem stoppingTimeGrid_top (k : ℕ) : stoppingTimeGrid k ⊤ = ⊤ := rfl

private theorem stoppingTimeGrid_ge (k : ℕ) (t : WithTop Time) : t ≤ stoppingTimeGrid k t := by
  cases t using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe t => exact WithTop.coe_le_coe.mpr (upwardTimeGrid_bounds k t).1

private theorem stoppingTimeGrid_isStoppingTime {Ω : Type} {m : MeasurableSpace Ω}
    {F : Filtration Time m} {τ : Ω → WithTop Time} (hτ : IsStoppingTime F τ) (k : ℕ) :
    IsStoppingTime F (fun ω => stoppingTimeGrid k (τ ω)) := by
  intro s
  let a : Time := (Nat.floor (s * ((k : Time) + 1)) : Time) / ((k : Time) + 1)
  have ha : a ≤ s := (div_le_iff₀ (by positivity : 0 < (k : Time) + 1)).mpr
    (Nat.floor_le (by positivity))
  have he : {ω | stoppingTimeGrid k (τ ω) ≤ (s : WithTop Time)} =
      {ω | τ ω ≤ (a : WithTop Time)} := by
    ext ω
    cases h : τ ω using WithTop.recTopCoe with
    | top =>
      simp only [h, stoppingTimeGrid_top, mem_ofPred_eq]
      exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top s))
        (not_le_of_gt (WithTop.coe_lt_top a))
    | coe t =>
      simp only [h, mem_ofPred_eq, stoppingTimeGrid_coe, WithTop.coe_le_coe]
      exact upwardTimeGrid_le_iff k t s
  rw [he]
  exact F.mono ha _ (hτ a)

private theorem stoppingTimeGrid_countable {Ω : Type} (τ : Ω → WithTop Time) (k : ℕ) :
    (range (fun ω => (stoppingTimeGrid k (τ ω)).untopA)).Countable := by
  apply ((countable_range (fun j : ℕ => (j : Time) / ((k : Time) + 1))).insert
    ((⊤ : WithTop Time).untopA)).mono
  rintro t ⟨ω, rfl⟩
  cases h : τ ω using WithTop.recTopCoe with
  | top => simpa only [h, stoppingTimeGrid_top] using
      (mem_insert ((⊤ : WithTop Time).untopA)
        (range (fun j : ℕ => (j : Time) / ((k : Time) + 1))))
  | coe t =>
    apply mem_insert_of_mem
    exact mem_range.mpr ⟨Nat.ceil (((k : Time) + 1) * t), by
      simp only [h, stoppingTimeGrid_coe, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      rfl⟩

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S] [PseudoMetrizableSpace S]

private theorem measurable_stoppedPath {τ : Path S → WithTop Time}
    (hτ : IsStoppingTime pathFiltration τ) :
    Measurable[hτ.measurableSpace] (fun p : Path S => p (τ p).untopA) := by
  have ha : StronglyAdapted pathFiltration (fun t (p : Path S) => p t) :=
    fun t => (pathFiltration_measurable_eval t t le_rfl).stronglyMeasurable
  exact measurable_stoppedValue (ha.isStronglyProgressive_of_continuous (fun p => p.continuous)) hτ

omit [SecondCountableTopology S] in
private theorem measurable_futurePath {τ : Path S → WithTop Time}
    (hτ : IsStoppingTime pathFiltration τ) (u : Time) :
    Measurable (fun p : Path S => p ((τ p).untopA + u)) :=
  continuous_eval.measurable.comp (measurable_id.prodMk (hτ.measurable'.untopA.add_const u))

omit [TopologicalSpace S] [BorelSpace S] [SecondCountableTopology S] [PseudoMetrizableSpace S] in
private theorem kernel_action_bound {K : Kernel S S} [IsMarkovKernel K]
    {f : S → ℝ} (C : ℝ) (hf : ∀ x, ‖f x‖ ≤ C) (x : S) :
    ‖∫ y, f y ∂K x‖ ≤ C := by
  simpa using
    norm_integral_le_of_norm_le_const (μ := K x) (ae_of_all _ hf)

private theorem markov_setIntegral_countable {μ : PathLaw S} {K : Time → Kernel S S}
    (hMarkov : isMarkovLaw K μ) (hK : ∀ u, IsMarkovKernel (K u))
    {τ : Path S → WithTop Time} (hτ : IsStoppingTime pathFiltration τ)
    (hfin : ∀ᵐ p ∂(μ : Measure (Path S)), τ p ≠ ⊤)
    (hcnt : (range (fun p => (τ p).untopA)).Countable)
    (u : Time) (f : S → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C)
    {A : Set (Path S)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ p in A, f (p ((τ p).untopA + u)) ∂(μ : Measure (Path S))) =
      ∫ p in A, (∫ y, f y ∂K u (p (τ p).untopA)) ∂(μ : Measure (Path S)) := by
  classical
  let P : Measure (Path S) := μ
  let _ := hK u
  let : Countable (range (fun p => (τ p).untopA)) := hcnt.to_subtype
  let D (a : range (fun p => (τ p).untopA)) := A ∩ {p | τ p = (a.val : WithTop Time)}
  have hD (a : range (fun p => (τ p).untopA)) : MeasurableSet[pathFiltration a.val] (D a) :=
    (hτ.measurableSet_inter_eq_iff A a.val).mp (hA.inter (hτ.measurableSet_eq' a.val))
  have hDm (a : range (fun p => (τ p).untopA)) : MeasurableSet (D a) :=
    pathFiltration.le _ _ (hD a)
  have hDis : Pairwise (Disjoint on D) := by
    intro a b hab
    apply disjoint_left.mpr
    intro p ha hb
    exact hab (Subtype.ext (WithTop.coe_injective (ha.2.symm.trans hb.2)))
  have hUnion : A =ᵐ[P] ⋃ a, D a := by
    filter_upwards [hfin] with p hp
    apply propext
    constructor
    · intro h
      apply mem_iUnion.mpr
      refine ⟨⟨(τ p).untopA, mem_range_self p⟩, h, ?_⟩
      change τ p = ((τ p).untopA : WithTop Time)
      rw [WithTop.untopA_eq_untop hp, WithTop.coe_untop]
    · intro hp
      obtain ⟨a, ha⟩ := mem_iUnion.mp hp
      exact ha.1
  let F (p : Path S) := f (p ((τ p).untopA + u))
  let G (p : Path S) := ∫ y, f y ∂K u (p (τ p).untopA)
  have hF : Measurable F := hf.comp (measurable_futurePath hτ u)
  have hG : Measurable G := hf.stronglyMeasurable.integral_kernel.measurable.comp
    ((measurable_stoppedPath hτ).mono hτ.measurableSpace_le le_rfl)
  have hFI : Integrable F P := (integrable_const C).mono' hF.aestronglyMeasurable (ae_of_all _ fun p => hb _)
  have hGI : Integrable G P := (integrable_const C).mono' hG.aestronglyMeasurable
    (ae_of_all _ fun p => kernel_action_bound C hb _)
  rw [setIntegral_congr_set hUnion, setIntegral_congr_set hUnion,
    integral_iUnion hDm hDis hFI.integrableOn, integral_iUnion hDm hDis hGI.integrableOn]
  apply tsum_congr
  intro a
  have he (p : Path S) (hp : p ∈ D a) : (τ p).untopA = a.val := by
    rw [hp.2, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hm := hMarkov a.val u f hf ⟨C, fun x => by simpa only [Real.norm_eq_abs] using hb x⟩
  rw [setIntegral_congr_fun (hDm a) (fun p hp => congrArg (fun t => f (p (t+u))) (he p hp)),
    setIntegral_congr_fun (hDm a) (fun p hp => congrArg (fun t => ∫ y, f y ∂K u (p t)) (he p hp))]
  have hI : Integrable (fun p : Path S => f (p (a.val + u))) P :=
    (integrable_const C).mono' (hf.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
      (ae_of_all _ fun p => hb _)
  rw [← setIntegral_condExp (pathFiltration.le a.val) hI (hD a)]
  exact setIntegral_congr_ae (hDm a) (hm.mono fun _ h _ => h)


/-- Bounded continuous terminal tests satisfy the Markov conditional
integral identity at every almost surely finite stopping time. -/
theorem markov_setIntegral_stopping_continuous {μ : PathLaw S} {K : Time → Kernel S S}
    (hMarkov : isMarkovLaw K μ) (hK : ∀ u, IsMarkovKernel (K u))
    (hact : ∀ (u : Time) (f : S →ᵇ ℝ), Continuous (fun x => ∫ y, f y ∂K u x))
    {τ : Path S → WithTop Time} (hτ : IsStoppingTime pathFiltration τ)
    (hfin : ∀ᵐ p ∂(μ : Measure (Path S)), τ p ≠ ⊤)
    (u : Time) (f : S →ᵇ ℝ) {A : Set (Path S)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ p in A, f (p ((τ p).untopA + u)) ∂(μ : Measure (Path S))) =
      ∫ p in A, (∫ y, f y ∂K u (p (τ p).untopA)) ∂(μ : Measure (Path S)) := by
  let P : Measure (Path S) := μ
  let _ := hK u
  let σ (k : ℕ) (p : Path S) := stoppingTimeGrid k (τ p)
  have hσ (k : ℕ) : IsStoppingTime pathFiltration (σ k) := stoppingTimeGrid_isStoppingTime hτ k
  have hfinite (k : ℕ) : ∀ᵐ p ∂P, σ k p ≠ ⊤ := hfin.mono fun p hp => by
    change WithTop.map (upwardTimeGrid k) (τ p) ≠ ⊤
    exact fun h => hp (WithTop.map_eq_top_iff.mp h)
  let F (k : ℕ) (p : Path S) := f (p ((σ k p).untopA + u))
  let G (k : ℕ) (p : Path S) := ∫ y, f y ∂K u (p (σ k p).untopA)
  have hEq (k : ℕ) : (∫ p in A, F k p ∂P) = ∫ p in A, G k p ∂P :=
    markov_setIntegral_countable hMarkov hK (hσ k) (hfinite k) (stoppingTimeGrid_countable τ k)
      u f f.continuous.measurable ‖f‖ f.norm_coe_le_norm
      ((hτ.measurableSpace_mono (hσ k) (fun p => stoppingTimeGrid_ge k (τ p))) _ hA)
  have hClock (p : Path S) (hp : τ p ≠ ⊤) :
      Tendsto (fun k => (σ k p).untopA) atTop (𝓝 (τ p).untopA) := by
    let t := (τ p).untop hp
    have ht : τ p = (t : WithTop Time) := (WithTop.coe_untop _ hp).symm
    simp only [σ, ht, stoppingTimeGrid_coe, WithTop.untopA_eq_untop WithTop.coe_ne_top,
      WithTop.untop_coe]
    exact upwardTimeGrid_tendsto t
  have hF : Tendsto (fun k => ∫ p in A, F k p ∂P) atTop
      (𝓝 (∫ p in A, f (p ((τ p).untopA + u)) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · intro k
      exact (f.continuous.measurable.comp (measurable_futurePath (hσ k) u)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun k => ae_of_all _ fun p => f.norm_coe_le_norm _
    · apply ae_restrict_of_ae
      filter_upwards [hfin] with p hp
      exact f.continuous.continuousAt.tendsto.comp
        (p.continuous.continuousAt.tendsto.comp ((hClock p hp).add_const u))
  have hG : Tendsto (fun k => ∫ p in A, G k p ∂P) atTop
      (𝓝 (∫ p in A, (∫ y, f y ∂K u (p (τ p).untopA)) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · intro k
      exact ((hact u f).measurable.comp
        ((measurable_stoppedPath (hσ k)).mono (hσ k).measurableSpace_le le_rfl)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun k => ae_of_all _ fun p => kernel_action_bound ‖f‖ f.norm_coe_le_norm _
    · apply ae_restrict_of_ae
      filter_upwards [hfin] with p hp
      exact (hact u f).continuousAt.tendsto.comp
        (p.continuous.continuousAt.tendsto.comp (hClock p hp))
  simp_rw [hEq] at hF
  exact tendsto_nhds_unique hF hG

omit [TopologicalSpace S] [BorelSpace S] [SecondCountableTopology S] [PseudoMetrizableSpace S] in
private theorem integral_measure_kernel_comp {ν : Measure S} [IsFiniteMeasure ν]
    {K : Kernel S S} [IsMarkovKernel K] {f : S → ℝ} (hf : Measurable f)
    (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C) :
    (∫ y, f y ∂K ∘ₘ ν) = ∫ x, (∫ y, f y ∂K x) ∂ν := by
  have hi : Integrable f (K ∘ₘ ν) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  exact Kernel.integral_comp (κ := Kernel.const Unit ν) (η := K) (a := ()) hi

/-- The actual stopped terminal distribution, restricted to any stopped
past event, is the transition kernel from the actual stopped state. -/
theorem markov_stopping_terminal_measure {μ : PathLaw S} {K : Time → Kernel S S}
    (hMarkov : isMarkovLaw K μ) (hK : ∀ u, IsMarkovKernel (K u))
    (hact : ∀ (u : Time) (f : S →ᵇ ℝ), Continuous (fun x => ∫ y, f y ∂K u x))
    {τ : Path S → WithTop Time} (hτ : IsStoppingTime pathFiltration τ)
    (hfin : ∀ᵐ p ∂(μ : Measure (Path S)), τ p ≠ ⊤)
    (u : Time) {A : Set (Path S)} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((μ : Measure (Path S)).restrict A).map (fun p => p ((τ p).untopA + u)) =
      K u ∘ₘ ((μ : Measure (Path S)).restrict A).map (fun p => p (τ p).untopA) := by
  let _ := hK u
  have hX := measurable_futurePath hτ u
  have hZ := (measurable_stoppedPath hτ).mono hτ.measurableSpace_le le_rfl
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hX.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_measure_kernel_comp f.continuous.measurable ‖f‖ f.norm_coe_le_norm,
    integral_map hZ.aemeasurable f.continuous.measurable.stronglyMeasurable.integral_kernel.aestronglyMeasurable]
  exact markov_setIntegral_stopping_continuous hMarkov hK hact hτ hfin u f hA

/-- Continuity of the bounded continuous transition actions upgrades a
continuous canonical Markov law to the strong Markov law in its raw
canonical filtration, at every almost surely finite stopping time. -/
theorem isStrongMarkovLaw_of_isMarkovLaw {μ : PathLaw S} {K : Time → Kernel S S}
    (hMarkov : isMarkovLaw K μ) (hK : ∀ u, IsMarkovKernel (K u))
    (hact : ∀ (u : Time) (f : S →ᵇ ℝ), Continuous (fun x => ∫ y, f y ∂K u x)) :
    isStrongMarkovLaw K μ := by
  intro τ hτ hfin u f hf hB
  obtain ⟨C, hb⟩ := hB
  have hb' (x : S) : ‖f x‖ ≤ C := by simpa only [Real.norm_eq_abs] using hb x
  let P : Measure (Path S) := μ
  let _ := hK u
  let X (p : Path S) := p ((τ p).untopA + u)
  let Z (p : Path S) := p (τ p).untopA
  let F (p : Path S) := f (X p)
  let G (p : Path S) := ∫ y, f y ∂K u (Z p)
  have hX : Measurable X := measurable_futurePath hτ u
  have hZ : Measurable[hτ.measurableSpace] Z := measurable_stoppedPath hτ
  have hF : Measurable F := hf.comp hX
  have hG : StronglyMeasurable[hτ.measurableSpace] G :=
    hf.stronglyMeasurable.integral_kernel.comp_measurable hZ
  have hFI : Integrable F P :=
    (integrable_const C).mono' hF.aestronglyMeasurable (ae_of_all _ fun p => hb' _)
  have hGI : Integrable G P :=
    (integrable_const C).mono' (hG.mono hτ.measurableSpace_le).aestronglyMeasurable
      (ae_of_all _ fun p => kernel_action_bound C hb' _)
  apply (ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hFI
    (fun _ _ _ => hGI.integrableOn) _ hG.aestronglyMeasurable).symm
  intro A hA _
  have hM := markov_stopping_terminal_measure hMarkov hK hact hτ hfin u hA
  have he := congrArg (fun ν : Measure S => ∫ y, f y ∂ν) hM
  rw [integral_map hX.aemeasurable hf.aestronglyMeasurable,
    integral_measure_kernel_comp hf C hb',
    integral_map ((hZ.mono hτ.measurableSpace_le le_rfl).aemeasurable)
      hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable] at he
  exact he.symm

end GLNSpde
