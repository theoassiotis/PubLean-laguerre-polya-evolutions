import ISDE.Intertwiners.ContinuousPathMarkov
import ISDE.Intertwiners.FiniteObservationSeparation
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! From the finite observation identities in §2.5 to the deterministic-time
Markov identity on the full natural past of a continuous path law. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [LocallyCompactSpace E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integral_map_withDensity_nonneg {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {u : Ω → ℝ} (hu : AEMeasurable u μ) (hu₀ : ∀ x, 0 ≤ u x)
    {φ : Ω → X} (hφ : Measurable φ) (g : X → ℝ) (hg : Measurable g) :
    (∫ x, g x ∂(μ.withDensity fun p => ENNReal.ofReal (u p)).map φ) =
      ∫ p, g (φ p) * u p ∂μ := by
  rw [integral_map hφ.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hu.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    simp only [ENNReal.toReal_ofReal (hu₀ p), smul_eq_mul, mul_comm]

private theorem setIntegral_eq_on_comap_of_product_tests {Ω J : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {φ : Ω → J → E} (hφ : Measurable φ)
    {u v : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (hu₀ : ∀ p, 0 ≤ u p) (hv₀ : ∀ p, 0 ≤ v p)
    (h : ∀ (I : Finset J) (g : I → C₀(E, ℝ)),
      (∫ p, (∏ i : I, g i (φ p i.val)) * u p ∂μ) = ∫ p, (∏ i : I, g i (φ p i.val)) * v p ∂μ)
    (A : Set Ω) (hA : MeasurableSet[MeasurableSpace.comap φ inferInstance] A) :
    (∫ p in A, u p ∂μ) = ∫ p in A, v p ∂μ := by
  let U := μ.withDensity fun p => ENNReal.ofReal (u p)
  let V := μ.withDensity fun p => ENNReal.ofReal (v p)
  letI : IsFiniteMeasure U := isFiniteMeasure_withDensity_ofReal hu.2
  letI : IsFiniteMeasure V := isFiniteMeasure_withDensity_ofReal hv.2
  have hMarg (I : Finset J) : (U.map φ).map I.restrict = (V.map φ).map I.restrict := by
    have hr : Measurable (I.restrict : (J → E) → (I → E)) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply j.val
    rw [Measure.map_map hr hφ, Measure.map_map hr hφ]
    apply measure_ext_of_integral_prod_c0
    intro g
    have hg : Measurable (fun x : I → E => ∏ i : I, g i (x i)) :=
      (continuous_finsetProd Finset.univ fun i _ => (g i).continuous.comp (continuous_apply i)).measurable
    rw [integral_map_withDensity_nonneg hu.aemeasurable hu₀ (hr.comp hφ) _ hg,
      integral_map_withDensity_nonneg hv.aemeasurable hv₀ (hr.comp hφ) _ hg]
    exact h I g
  have hU : IsProjectiveLimit (U.map φ) (fun I : Finset J => (U.map φ).map I.restrict) := fun _ => rfl
  have hV : IsProjectiveLimit (V.map φ) (fun I : Finset J => (U.map φ).map I.restrict) :=
    fun I => (hMarg I).symm
  have hMap : U.map φ = V.map φ := hU.unique hV
  obtain ⟨B, hB, rfl⟩ := hA
  have hMass := congrArg (fun ρ : Measure (J → E) => ρ B) hMap
  rw [Measure.map_apply hφ hB, Measure.map_apply hφ hB,
    withDensity_apply _ (hφ hB), withDensity_apply _ (hφ hB)] at hMass
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu₀) hu.1.restrict,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hv₀) hv.1.restrict, hMass]

omit [PolishSpace E] [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E] in
private def c0PositivePart (f : C₀(E, ℝ)) : C₀(E, ℝ) where
  toFun x := max (f x) 0
  continuous_toFun := f.continuous.max continuous_const
  zero_at_infty' := by
    simpa only [max_self] using (zero_at_infty f).max (tendsto_const_nhds (x := (0 : ℝ)))

omit [PolishSpace E] [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem c0_eq_sub_positiveParts (f : C₀(E, ℝ)) :
    f = c0PositivePart f - c0PositivePart (-f) := by
  ext x
  change f x = max (f x) 0 - max (-f x) 0
  by_cases hx : 0 ≤ f x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right (le_of_not_ge hx), max_eq_left (neg_nonneg.mpr (le_of_not_ge hx)), zero_sub, neg_neg]

private theorem integrable_pathEval_c0 (μ : Measure (Path E)) [IsFiniteMeasure μ]
    (f : C₀(E, ℝ)) (r : Time) : Integrable (fun p : Path E => f (p r)) μ :=
  (f.toBCF.compContinuous ⟨fun p : Path E => p r, continuous_id.eval continuous_const⟩).integrable μ

/-- Finite products of past observation tests suffice for the deterministic-time
Markov identity on all events of the canonical path filtration. -/
theorem markovOnPathPast_of_finiteObservations
    {P : MarkovSemigroup E} (F : IsFeller P) {μ : Measure (Path E)} [IsFiniteMeasure μ]
    (h : ∀ (s t : Time) (I : Finset (Iic s)) (g : I → C₀(E, ℝ)) (f : C₀(E, ℝ)),
      (∫ p, (∏ i : I, g i (p i.val.val)) * f (p (s+t)) ∂μ) =
        ∫ p, (∏ i : I, g i (p i.val.val)) * F.operator t f (p s) ∂μ) :
    MarkovOnPathPast P μ := by
  intro s t A hA
  let φ (p : Path E) (i : Iic s) := p i.val
  have hφ : Measurable φ := measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval i.val
  have hFil : pathFiltration (E := E) s = MeasurableSpace.comap φ inferInstance := by
    unfold pathFiltration
    exact Filtration.natural_eq_comap _ _ s
  have hAc : MeasurableSet[MeasurableSpace.comap φ inferInstance] A := by
    rw [← hFil]
    exact hA
  have hNonneg (f : C₀(E, ℝ)) (hf : ∀ x, 0 ≤ f x) :
      (∫ p in A, f (p (s+t)) ∂μ) = ∫ p in A, F.operator t f (p s) ∂μ := by
    have hF : ∀ p : Path E, 0 ≤ F.operator t f (p s) := fun p => by
      rw [F.operator_apply]
      exact integral_nonneg hf
    exact setIntegral_eq_on_comap_of_product_tests hφ (integrable_pathEval_c0 μ f (s+t))
      (integrable_pathEval_c0 μ (F.operator t f) s) (fun p => hf (p (s+t))) hF
      (fun I g => h s t I g f) A hAc
  have hIntegral (f : C₀(E, ℝ)) :
      (∫ p in A, f (p (s+t)) ∂μ) = ∫ p in A, F.operator t f (p s) ∂μ := by
    let fPos := c0PositivePart f
    let fNeg := c0PositivePart (-f)
    have hDecomp : f = fPos - fNeg := c0_eq_sub_positiveParts f
    rw [hDecomp, map_sub]
    change (∫ p in A, fPos (p (s+t)) - fNeg (p (s+t)) ∂μ) =
      ∫ p in A, F.operator t fPos (p s) - F.operator t fNeg (p s) ∂μ
    rw [integral_sub (integrable_pathEval_c0 μ fPos (s+t)).integrableOn
      (integrable_pathEval_c0 μ fNeg (s+t)).integrableOn,
      integral_sub (integrable_pathEval_c0 μ (F.operator t fPos) s).integrableOn
        (integrable_pathEval_c0 μ (F.operator t fNeg) s).integrableOn,
      hNonneg fPos (fun x => le_max_right (f x) 0),
      hNonneg fNeg (fun x => le_max_right (-f x) 0)]
  letI := P.markov t
  apply measure_ext_of_integral_c0
  intro f
  calc
    _ = ∫ p in A, f (p (s+t)) ∂μ :=
      integral_map (ContinuousMap.measurable_eval (s+t)).aemeasurable f.continuous.measurable.aestronglyMeasurable
    _ = ∫ p in A, F.operator t f (p s) ∂μ := hIntegral f
    _ = ∫ x, F.operator t f x ∂(μ.restrict A).map (fun p => p s) :=
      (integral_map (ContinuousMap.measurable_eval s).aemeasurable
        (F.operator t f).continuous.measurable.aestronglyMeasurable).symm
    _ = _ := integral_c0Kernel_measure_comp (P.kernel t) (F.1 t) _ f

end ISDE
