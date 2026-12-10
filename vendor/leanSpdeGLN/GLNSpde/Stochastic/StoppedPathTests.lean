import GLNSpde.Draft.Processes
import Mathlib.MeasureTheory.Integral.Prod

/-! Transfer stopped real martingale tests from a realizing filtered
space to an induced path law. -/

open MeasureTheory ProbabilityTheory Set

namespace GLNSpde
open Draft

/-- A Borel integrand indexed by path gives a Borel time primitive with
jointly varying upper endpoint. -/
theorem measurable_uncurry_timePrimitive {S : Type*} [MeasurableSpace S]
    (g : S → ℝ → ℝ) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : Time × S => ∫ r in (0 : ℝ)..(z.1 : ℝ), g z.2 r) := by
  let A : Set ((Time × S) × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ (z.1.1 : ℝ)}
  have ht : Measurable (fun z : (Time × S) × ℝ => (z.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_fst)
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd ht)
  let H := A.indicator (fun z : (Time × S) × ℝ => g z.1.2 z.2)
  have hm : Measurable H :=
    (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).indicator hA
  have hI : Measurable (fun z => ∫ r, H (z,r)) := hm.stronglyMeasurable.integral_prod_right'.measurable
  have he (z : Time × S) : (∫ r in (0 : ℝ)..(z.1 : ℝ), g z.2 r) = ∫ r, H (z,r) := by
    rw [intervalIntegral.integral_of_le z.1.coe_nonneg, ← integral_indicator measurableSet_Ioc]
    rfl
  simpa only [← he] using hI

/-- An almost-sure representation of every deterministic-time evaluation
transports integrability and all canonical past-event identities. -/
theorem stoppedPathTests_map {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (F : Filtration Time (inferInstance : MeasurableSpace Ω))
    (G : Filtration Time (inferInstance : MeasurableSpace S))
    (Y : Ω → S) (hY : Measurable Y)
    (hYa : ∀ s, @Measurable Ω S (F s) (G s) Y)
    (R : Time → S → ℝ) (hR : ∀ t, AEMeasurable (R t) (P.map Y))
    (M : Time → Ω → ℝ) (hRep : ∀ t, R t ∘ Y =ᵐ[P] M t)
    (hInt : ∀ t, Integrable (M t) P)
    (hEq : ∀ s t, s ≤ t → ∀ A : Set Ω, MeasurableSet[F s] A →
      (∫ w in A, M t w ∂P) = ∫ w in A, M s w ∂P) :
    (∀ t, Integrable (R t) (P.map Y)) ∧
      ∀ s t, s ≤ t → ∀ A : Set S, MeasurableSet[G s] A →
        (∫ p in A, R t p ∂P.map Y) = ∫ p in A, R s p ∂P.map Y := by
  refine ⟨fun t => (integrable_map_measure (hR t).aestronglyMeasurable hY.aemeasurable).mpr
    ((hInt t).congr (hRep t).symm), ?_⟩
  intro s t hst A hA
  have hAm := G.le s A hA
  rw [setIntegral_map hAm (hR t).aestronglyMeasurable hY.aemeasurable,
    setIntegral_map hAm (hR s).aestronglyMeasurable hY.aemeasurable]
  exact (integral_congr_ae (ae_restrict_of_ae (hRep t))).trans
    ((hEq s t hst _ (hYa s hA)).trans (integral_congr_ae (ae_restrict_of_ae (hRep s))).symm)

end GLNSpde
