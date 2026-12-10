module

public import GLNSpde.Stochastic.PathMartingaleTest
import GLNSpde.Entire.GLResidual
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Continuous compact-open prefix tests identify the full Markov law. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BoundedContinuousFunction

namespace GLNSpde
open Draft

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S] [PseudoMetrizableSpace S]

/-- Bounded continuous tests of the full compact prefix and the next
observation determine the bounded Borel Markov identity. -/
theorem isMarkovLaw_of_pathPrefixTests (K : Time → Kernel S S)
    (hK : ∀ u, IsMarkovKernel (K u)) (μ : PathLaw S)
    (hTests : ∀ (s u : Time) (f : S →ᵇ ℝ) (g : C(Iic s, S) →ᵇ ℝ),
      (∫ p, g (pathPrefix s p) * f (p (s + u)) ∂(μ : Measure (Path S))) =
        ∫ p, g (pathPrefix s p) * (∫ y, f y ∂K u (p s)) ∂(μ : Measure (Path S))) :
    isMarkovLaw K μ := by
  intro s u f hf hfb
  letI : IsMarkovKernel (K u) := hK u
  letI : CompactSpace (Iic s) := by
    apply isCompact_iff_compactSpace.mp
    rw [← Icc_bot]
    exact isCompact_Icc
  obtain ⟨C, hC⟩ := hfb
  let P := (μ : Measure (Path S))
  let J := (K u).comap (fun p : Path S => p s) (ContinuousMap.measurable_eval s)
  let U (p : Path S) := ∫ y, f y ∂K u (p s)
  have hU : StronglyMeasurable[pathFiltration s] U :=
    (hf.stronglyMeasurable.integral_kernel (κ := K u)).comp_measurable
      (pathFiltration_measurable_eval s s le_rfl)
  have hu (p : Path S) : ‖U p‖ ≤ C :=
    (norm_integral_le_of_norm_le_const (ae_of_all _ hC)).trans_eq (by simp)
  have hUi : Integrable U P := (integrable_const C).mono'
    (hU.mono (pathFiltration.le s)).aestronglyMeasurable (ae_of_all _ hu)
  have hfi : Integrable (fun p : Path S => f (p (s + u))) P := (integrable_const C).mono'
    (hf.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable (ae_of_all _ fun p => hC _)
  apply (ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le s) hfi
    (fun _ _ _ => hUi.integrableOn) _ hU.aestronglyMeasurable).symm
  intro A hA _
  have hAm := pathFiltration.le s A hA
  have hmass : (P.restrict A).map (fun p => p (s + u)) = J ∘ₘ P.restrict A := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    have hφ : Integrable φ (J ∘ₘ P.restrict A) := (integrable_const ‖φ‖).mono'
      φ.continuous.measurable.aestronglyMeasurable (ae_of_all _ fun x => φ.norm_coe_le_norm x)
    rw [integral_map (ContinuousMap.measurable_eval _).aemeasurable φ.continuous.measurable.aestronglyMeasurable,
      Measure.comp_eq_comp_const_apply]
    rw [Measure.comp_eq_comp_const_apply] at hφ
    rw [Kernel.integral_comp hφ]
    change (∫ p in A, φ (p (s + u)) ∂P) = ∫ p in A, (∫ y, φ y ∂K u (p s)) ∂P
    rw [pathFiltration_eq_comap_pathPrefix] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    have hL : Measurable (fun p : Path S => φ (p (s + u))) :=
      φ.continuous.measurable.comp (ContinuousMap.measurable_eval _)
    have hR : Measurable (fun p : Path S => ∫ y, φ y ∂K u (p s)) :=
      (φ.continuous.measurable.stronglyMeasurable.integral_kernel (κ := K u)).measurable.comp
        (ContinuousMap.measurable_eval _)
    exact setIntegral_eq_of_continuous_tests (continuous_pathPrefix s).measurable hL hR ‖φ‖
      (fun p => ⟨φ.norm_coe_le_norm _, (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun x => φ.norm_coe_le_norm x)).trans_eq (by simp)⟩)
      (hTests s u φ) B hB
  have hi : Integrable f (J ∘ₘ P.restrict A) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  calc
    _ = ∫ y, f y ∂(J ∘ₘ P.restrict A) := by
      rw [Measure.comp_eq_comp_const_apply] at hi ⊢
      exact (Kernel.integral_comp hi).symm
    _ = ∫ y, f y ∂(P.restrict A).map (fun p => p (s + u)) := by rw [hmass]
    _ = _ := integral_map (ContinuousMap.measurable_eval (s + u)).aemeasurable hf.aestronglyMeasurable

end GLNSpde
