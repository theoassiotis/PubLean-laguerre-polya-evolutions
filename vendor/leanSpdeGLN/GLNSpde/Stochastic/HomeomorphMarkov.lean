module

public import GLNSpde.Entire.GLResidual
public import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Transport of actual Markov path laws through a state homeomorphism. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GLNSpde

open Draft

variable {S T : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]

/-- Translate a transition kernel to the homeomorphic state space. -/
noncomputable def transportKernel (e : S ≃ₜ T) (K : Kernel S S) : Kernel T T :=
  (K.comap e.symm e.symm.continuous.measurable).map e

theorem isMarkovKernel_transportKernel (e : S ≃ₜ T) (K : Kernel S S) [IsMarkovKernel K] :
    IsMarkovKernel (transportKernel e K) :=
  Kernel.IsMarkovKernel.map _ e.continuous.measurable

theorem isMarkovLaw_of_isStrongMarkovLaw {K : Time → Kernel S S} {μ : PathLaw S}
    (h : isStrongMarkovLaw K μ) : isMarkovLaw K μ := by
  intro t u f hf hB
  have ht := h (fun _ => (t : WithTop Time)) (isStoppingTime_const pathFiltration t)
    (ae_of_all _ fun _ => WithTop.coe_ne_top) u f hf hB
  rw [IsStoppingTime.measurableSpace_const] at ht
  simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using ht

/-- The pushforward on continuous paths has the Markov law for the
transported kernels. The equality uses the genuine canonical past. -/
theorem isMarkovLaw_map_homeomorph (e : S ≃ₜ T) {K : Time → Kernel S S} {μ : PathLaw S}
    (h : isMarkovLaw K μ) :
    isMarkovLaw (fun u => transportKernel e (K u))
      (μ.map (fun p => (⟨e, e.continuous⟩ : C(S, T)).comp p)) := by
  intro t u f hf hB
  obtain ⟨C, hC⟩ := hB
  let Q (p : Path S) := (⟨e, e.continuous⟩ : C(S, T)).comp p
  let P : Measure (Path S) := μ
  let P' : Measure (Path T) := μ.map Q
  have hQ : Measurable Q := (ContinuousMap.continuous_postcomp _).measurable
  let f' (x : S) := f (e x)
  have hf' : Measurable f' := hf.comp e.continuous.measurable
  let F (p : Path T) := f (p (t + u))
  let G (p : Path T) := ∫ y, f y ∂transportKernel e (K u) (p t)
  have hF : Measurable F := hf.comp (ContinuousMap.measurable_eval _)
  have hGa : StronglyMeasurable[pathFiltration t] G :=
    (hf.stronglyMeasurable.integral_kernel (κ := transportKernel e (K u))).comp_measurable
      (pathFiltration_measurable_eval t t le_rfl)
  have hGi : AEStronglyMeasurable G P' := (hGa.mono (pathFiltration.le t)).aestronglyMeasurable
  have hI : Integrable F P' := (integrable_const C).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun p => hC (p (t + u)))
  have hI' : Integrable (fun p : Path S => f' (p (t + u))) P :=
    (integrable_const C).mono' (hf'.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
      (ae_of_all _ fun p => hC (e (p (t + u))))
  have he (p : Path S) : G (Q p) = ∫ y, f' y ∂K u (p t) := by
    change (∫ y, f y ∂transportKernel e (K u) (e (p t))) = _
    rw [transportKernel, Kernel.map_apply _ e.continuous.measurable, Kernel.comap_apply,
      Homeomorph.symm_apply_apply, integral_map e.continuous.measurable.aemeasurable
        hf.aestronglyMeasurable]
  have hK := h t u f' hf' ⟨C, fun x => hC (e x)⟩
  have hEq : (fun p : Path S => G (Q p)) =ᵐ[P]
      condExp (pathFiltration t) P (fun p : Path S => f' (p (t + u))) := by
    filter_upwards [hK] with p hp using (he p).trans hp.symm
  have hGint : Integrable G P' := (integrable_map_measure hGi hQ.aemeasurable).mpr
    (integrable_condExp.congr hEq.symm)
  change condExp (pathFiltration t) P' F =ᵐ[P'] G
  apply (ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le t) hI
    (fun _ _ _ => hGint.integrableOn) _ hGa.aestronglyMeasurable).symm
  intro A hA _
  have hAm := pathFiltration.le t A hA
  change (∫ p in A, G p ∂P.map Q) = ∫ p in A, F p ∂P.map Q
  rw [setIntegral_map hAm hGi hQ.aemeasurable,
    setIntegral_map hAm hF.aestronglyMeasurable hQ.aemeasurable]
  have hFil : (pathFiltration (S := T) t).comap Q ≤ pathFiltration (S := S) t :=
    pathFiltration_comap_le pathFiltration Q
      (fun r => e.continuous.measurable.comp (pathFiltration_measurable_eval r r le_rfl)) t
  have hpre : MeasurableSet[pathFiltration t] (Q ⁻¹' A) := hFil _ ⟨A, hA, rfl⟩
  rw [setIntegral_congr_ae (hQ hAm) (hEq.mono fun _ h _ => h),
    setIntegral_condExp (pathFiltration.le t) hI' hpre]
  rfl

end GLNSpde
