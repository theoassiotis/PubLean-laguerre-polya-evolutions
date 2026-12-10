module

public import OrbitalBeta.Foundations.NaturalSeries
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! The actual finite-theta single-diagonal law is a measurable Markov kernel.
The input infinite product is handled directly through countable measurable boxes.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Set
open scoped Topology BigOperators ENNReal NNReal ProbabilityTheory

namespace OrbitalBeta.Foundations
open Draft

theorem measurable_infinitePi_of_measurable {A I : Type*} [MeasurableSpace A] [Countable I]
    {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
    (μ : A → (i : I) → Measure (Y i)) [∀ a i, IsProbabilityMeasure (μ a i)]
    (hμ : ∀ i, Measurable (fun a => μ a i)) :
    Measurable (fun a => Measure.infinitePi (μ a)) := by
  classical
  let S : Set (Set ((i : I) → Y i)) :=
    Set.pi Set.univ '' Set.pi Set.univ (fun i => {s : Set (Y i) | MeasurableSet s})
  have hgen : (inferInstance : MeasurableSpace ((i : I) → Y i)) =
      MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      apply MeasurableSpace.generateFrom_le
      rintro B ⟨i, s, hs, rfl⟩
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨Function.update (fun j => (Set.univ : Set (Y j))) i s, ?_,
        Set.univ_pi_update_univ i s⟩
      intro j _
      by_cases hji : j = i
      · subst j
        simpa only [Function.update_self, Set.mem_ofPred_eq] using hs
      · simpa only [Function.update_of_ne hji, Set.mem_ofPred_eq] using (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Y j)))
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨s, hs, rfl⟩
      exact MeasurableSet.univ_pi fun i => hs i (Set.mem_univ i)
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  have hsm : ∀ i, MeasurableSet (s i) := fun i => hs i (Set.mem_univ i)
  simp only [Measure.infinitePi_pi_univ _ hsm]
  exact Measurable.tprod fun i => (Measure.measurable_coe (hsm i)).comp (hμ i)

theorem measurable_coordinateLaw (t : PositiveTheta) (i : Option (Bool × ℕ)) :
    Measurable (fun ω : Omega => coordinateLaw t ω i) := by
  cases i with
  | some i => exact measurable_const
  | none =>
    have hv : Measurable (fun ω : Omega =>
        (⟨ω.gamma2 / t.val, div_nonneg ω.gamma2_nonneg t.property.le⟩ : ℝ≥0)) :=
      (measurable_gamma2.div_const t.val).subtype_mk
    exact measurable_gaussianReal.comp (measurable_gamma1.prodMk hv)

theorem measurable_seriesInputLaw (t : PositiveTheta) :
    Measurable (seriesInputLaw t) :=
  measurable_infinitePi_of_measurable (coordinateLaw t) (measurable_coordinateLaw t)

def seriesInputKernel (t : PositiveTheta) : Kernel Omega (Option (Bool × ℕ) → ℝ) where
  toFun := seriesInputLaw t
  measurable' := measurable_seriesInputLaw t

@[simp] theorem seriesInputKernel_apply (t : PositiveTheta) (ω : Omega) :
    seriesInputKernel t ω = seriesInputLaw t ω := rfl

instance seriesInputKernel_isMarkovKernel (t : PositiveTheta) : IsMarkovKernel (seriesInputKernel t) where
  isProbabilityMeasure ω := seriesInputLaw_isProbabilityMeasure t ω

def finiteDiagonalKernel (t : PositiveTheta) : Kernel Omega ℝ :=
  ((Kernel.id ×ₖ seriesInputKernel t).map (fun p => seriesValue p.1 p.2))

instance finiteDiagonalKernel_isMarkovKernel (t : PositiveTheta) :
    IsMarkovKernel (finiteDiagonalKernel t) :=
  Kernel.IsMarkovKernel.map _ measurable_seriesValue_joint

@[simp] theorem finiteDiagonalKernel_apply (t : PositiveTheta) (ω : Omega) :
    finiteDiagonalKernel t ω = finiteDiagonalLaw t ω := by
  ext B hB
  rw [finiteDiagonalKernel, Kernel.map_apply' _ measurable_seriesValue_joint _ hB,
    Kernel.id_prod_apply' _ _ (measurable_seriesValue_joint hB), finiteDiagonalLaw,
    Measure.map_apply (measurable_seriesValue ω) hB]
  rfl

theorem measurable_finiteDiagonalLaw (t : PositiveTheta) :
    Measurable (finiteDiagonalLaw t) := by
  rw [← show (fun ω => finiteDiagonalKernel t ω) = finiteDiagonalLaw t from
    funext (finiteDiagonalKernel_apply t)]
  exact (finiteDiagonalKernel t).measurable

theorem measurable_finiteDiagonalLaw_eval (t : PositiveTheta) (B : Set ℝ) (hB : MeasurableSet B) :
    Measurable (fun ω => finiteDiagonalLaw t ω B) :=
  (Measure.measurable_coe hB).comp (measurable_finiteDiagonalLaw t)

end OrbitalBeta.Foundations
