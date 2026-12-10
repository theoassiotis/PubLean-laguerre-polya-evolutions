module

public import MatrixBougerol.GeneralSDETransitionLaw
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Actual fixed-time transition kernels obtained from continuous solution
laws. No Chapman–Kolmogorov or invariant-measure assertion is made. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace MatrixBougerol.GeneralSDETransitionLaw

/-- Weakly continuous probability families on finite real state space are
measurable as Giry-measure-valued maps. -/
theorem measurable_measure_of_continuous_probability_law
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    {n : ℕ} (L : A → ProbabilityMeasure (Fin n → ℝ)) (hL : Continuous L) :
    Measurable (fun x => (L x : Measure (Fin n → ℝ))) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq (α := Fin n → ℝ)) isPiSystem_isOpen
  intro s hs
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro x
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hL.tendsto x) hs

/-- The actual Markov kernel of a weakly continuous probability-law family. -/
noncomputable def kernelOfContinuousLaw
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    {n : ℕ} (L : A → ProbabilityMeasure (Fin n → ℝ)) (hL : Continuous L) :
    Kernel A (Fin n → ℝ) :=
  ⟨fun x => (L x : Measure (Fin n → ℝ)),
    measurable_measure_of_continuous_probability_law L hL⟩

instance kernelOfContinuousLaw_isMarkovKernel
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    {n : ℕ} (L : A → ProbabilityMeasure (Fin n → ℝ)) (hL : Continuous L) :
    IsMarkovKernel (kernelOfContinuousLaw L hL) :=
  ⟨fun x => (L x).prop⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
  (hind : ∀ a s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ a c, a ≠ c → ∀ s t, s ≤ t →
    IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B c t ω - B c s ω) P)
  (hjoint : ∀ a c, a ≠ c → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
    (fun ω => (B a t ω - B a s ω, B c t ω - B c s ω)) inferInstance) (ℱ s) P)
  (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
  (Lb Lσ : ℝ≥0) (hb : ∀ i, LipschitzWith Lb (fun z => b z i))
  (hσ : ∀ i a, LipschitzWith Lσ (fun z => σ z i a))



include hcross hjoint hb

/-- A single genuine Brownian model constructs strong solutions for all
starts and actual fixed-time Markov kernels, with weakly continuous laws.
No joint start/sample measurability or kernel law is assumed. -/
theorem exists_continuous_transition_kernels :
    ∃ X : (Fin n → ℝ) → ℝ≥0 → Ω → Fin n → ℝ,
    ∃ hXa : ∀ x, StronglyAdapted ℱ (X x),
    ∃ hXc : ∀ x, ∀ᵐ ω ∂P, Continuous (fun t => X x t ω),
      (∀ x i T, (fun ω => X x T ω i) =ᵐ[P] fun ω => x i +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X x r.toNNReal ω) i) +
        ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
          (fun t ω => σ (X x t ω) i a)
          (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hXa x t))
          ((hXc x).mono fun _ hc => (hσ i a).continuous.comp hc) T ω) ∧
      ∃ κ : ℝ≥0 → Kernel (Fin n → ℝ) (Fin n → ℝ),
        (∀ T, IsMarkovKernel (κ T)) ∧
        (∀ T x, κ T x = P.map (X x T)) ∧
        ∀ T, Continuous (fun x => lawAt (P := P) (X x) T) := by
  obtain ⟨X,hXa,hXc,hXeq,hcont⟩ := exists_continuous_solution_laws n m B hB ℱ hBa hind
    hcross hjoint b σ Lb Lσ hb hσ
  refine ⟨X,hXa,hXc,hXeq,(fun T => kernelOfContinuousLaw _ (hcont T)),?_,?_,hcont⟩
  · intro T
    infer_instance
  · intro T x
    rfl

end MatrixBougerol.GeneralSDETransitionLaw
