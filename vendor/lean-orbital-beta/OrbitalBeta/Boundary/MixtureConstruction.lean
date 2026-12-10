module

public import OrbitalBeta.Boundary.MixtureRecovery
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Actual probability mixtures of eventwise measurable pure families.
Coherence is preserved; no classification, pure recovery, or decomposition
surjectivity is assumed or proved by this construction. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace OrbitalBeta
open Draft Foundations

def PureMeasurable (pure : Omega → Law) : Prop :=
  ∀ E : Set Array, MeasurableSet E → Measurable (fun ω => (pure ω : Measure Array) E)

def pureKernel (pure : Omega → Law) (hm : PureMeasurable pure) : Kernel Omega Array where
  toFun ω := (pure ω : Measure Array)
  measurable' := Measure.measurable_of_measurable_coe _ hm

instance pureKernel_isMarkov (pure : Omega → Law) (hm : PureMeasurable pure) :
    IsMarkovKernel (pureKernel pure hm) := by
  constructor
  intro ω
  change IsProbabilityMeasure (pure ω : Measure Array)
  infer_instance

def mixtureLaw (pure : Omega → Law) (hm : PureMeasurable pure)
    (ν : ProbabilityMeasure Omega) : Law :=
  ⟨pureKernel pure hm ∘ₘ (ν : Measure Omega), inferInstance⟩

lemma mixtureLaw_formula (pure : Omega → Law) (hm : PureMeasurable pure)
    (ν : ProbabilityMeasure Omega) : MixtureFormula pure ν (mixtureLaw pure hm ν) := by
  intro E hE
  exact Measure.bind_apply hE (Kernel.aemeasurable _)

lemma tailSigma_le (n : ℕ) : tailSigma n ≤ (inferInstance : MeasurableSpace Array) := by
  apply iSup_le
  intro k
  exact (measurable_pi_apply k.val).comap_le

lemma measurableSet_isInterlacing : MeasurableSet {a : Array | IsInterlacing a} := by
  simp only [IsInterlacing, Interlaces, Set.ofPred_forall, Set.ofPred_and]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun i => ?_
  exact (measurableSet_le (measurable_arrayEntry (n+1) i.succ)
    (measurable_arrayEntry n i)).inter
    (measurableSet_le (measurable_arrayEntry n i) (measurable_arrayEntry (n+1) i.castSucc))

lemma mixtureLaw_coherent (pure : Omega → Law) (hm : PureMeasurable pure)
    (K : Links) (hp : ∀ ω, Coherent K (pure ω)) (ν : ProbabilityMeasure Omega) :
    Coherent K (mixtureLaw pure hm ν) := by
  constructor
  · exact Measure.ae_comp_of_ae_ae measurableSet_isInterlacing
      (ae_of_all _ fun ω => (hp ω).1)
  · intro n E hE B hB
    have hEa : MeasurableSet E := tailSigma_le (n+1) E hE
    have hEB : MeasurableSet (E ∩ {a : Array | a n ∈ B}) :=
      hEa.inter ((measurable_pi_apply n) hB)
    have hf : Measurable (fun a : Array => K n (a (n+1)) B) :=
      ((K n).measurable_coe hB).comp (measurable_pi_apply (n+1))
    rw [mixtureLaw_formula pure hm ν _ hEB]
    calc
      (∫⁻ ω, (pure ω : Measure Array) (E ∩ {a | a n ∈ B}) ∂(ν : Measure Omega)) =
          ∫⁻ ω, ∫⁻ a in E, K n (a (n+1)) B ∂(pure ω : Measure Array) ∂(ν : Measure Omega) := by
        apply lintegral_congr
        intro ω
        exact (hp ω).2 n E hE B hB
      _ = ∫⁻ a in E, K n (a (n+1)) B ∂(mixtureLaw pure hm ν : Measure Array) := by
        rw [← lintegral_indicator hEa]
        change _ = ∫⁻ a, E.indicator (fun a => K n (a (n+1)) B) a
          ∂(Measure.bind (ν : Measure Omega) (pureKernel pure hm))
        rw [Measure.lintegral_bind (Kernel.aemeasurable _) (hf.indicator hEa).aemeasurable]
        apply lintegral_congr
        intro ω
        exact (lintegral_indicator hEa _).symm

/-- Eventwise probability mixtures are unique even before boundary recovery. -/
lemma mixtureLaw_unique (pure : Omega → Law) (hm : PureMeasurable pure)
    (ν : ProbabilityMeasure Omega) (M : Law) (hM : MixtureFormula pure ν M) :
    M = mixtureLaw pure hm ν := by
  apply Subtype.ext
  change (M : Measure Array) = (mixtureLaw pure hm ν : Measure Array)
  exact Measure.ext fun E hE => (hM E hE).trans (mixtureLaw_formula pure hm ν E hE).symm

/-- All mixture-existence and recovery clauses except decomposition
surjectivity, retaining the exact outstanding pure-law obligations. -/
theorem mixtureLaw_recovery (pure : Omega → Law) (hm : PureMeasurable pure)
    (hp : ∀ ω, ∀ᵐ a ∂(pure ω : Measure Array), OVLimit a ω) :
    BoundaryRecovery pure (mixtureLaw pure hm) ∧ Function.Injective (mixtureLaw pure hm) :=
  ⟨boundaryRecovery_of_pure pure _ hp (mixtureLaw_formula pure hm),
    mixture_injective_of_pure pure _ hp (mixtureLaw_formula pure hm)⟩

end OrbitalBeta
