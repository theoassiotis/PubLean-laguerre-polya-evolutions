module

public import InterlacingDiffusions.Kernel.StrictInitialTrace
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! The diagonal term in the initial trace is the actual product of scalar
marginal laws, with interior density restrictions. Continuity at the strict
start suffices for an arbitrary bounded measurable test away from that start. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace InterlacingDiffusions

/-- The identity permutation product is an approximate identity at strict
starts when its scalar marginals come from continuous paths. Endpoint mass
outside the scalar interiors is retained in the full marginal laws. -/
theorem tendsto_strict_diagonal_density_action
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (Z : ℝ → Ω → Fin n → ℝ) (p : ℝ → Fin n → ℝ → ℝ)
    (z : Fin n → ℝ) (W : Set (Fin n → ℝ)) (hW : MeasurableSet W) (hzW : W ∈ 𝓝 z)
    (I : Set ℝ) (hI : MeasurableSet I) (hWI : W ⊆ scalarInteriorProduct I n)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hfz : ContinuousAt f z)
    {C : ℝ} (hC : 0 ≤ C) (hfB : ∀ v, ‖f v‖ ≤ C)
    (hZm : ∀ t i, AEMeasurable (fun ω => Z t ω i) P)
    (hZ0 : ∀ᵐ ω ∂P, Z 0 ω = z)
    (hZc : ∀ᵐ ω ∂P, ContinuousAt (fun t => Z t ω) 0)
    (hIndep : ∀ t > 0, ProbabilityTheory.iIndepFun (fun i ω => Z t ω i) P)
    (hp : ∀ t > 0, ∀ i, Measurable (p t i))
    (hp0 : ∀ t > 0, ∀ i a, a ∈ I → 0 ≤ p t i a)
    (hDensity : ∀ t > 0, ∀ i,
      (P.map (fun ω => Z t ω i)).restrict I =
        (volume.restrict I).withDensity (fun a => ENNReal.ofReal (p t i a))) :
    Tendsto (fun t => ∫ v in W, f v * (∏ i, p t i (v i)) ∂
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) (𝓝[>] 0) (𝓝 (f z)) := by
  let g : (Fin n → ℝ) → ℝ := W.indicator f
  have hgm : Measurable g := hf.indicator hW
  have hvg : g z = f z := indicator_of_mem (mem_of_mem_nhds hzW) f
  have hgc : ContinuousAt g z := by
    have heq : f =ᶠ[𝓝 z] g := by
      filter_upwards [hzW] with a ha using (indicator_of_mem ha f).symm
    exact hfz.congr heq
  have hb (v : Fin n → ℝ) : ‖g v‖ ≤ C := by
    by_cases hv : v ∈ W
    · simpa only [g, indicator_of_mem hv] using hfB v
    · simp [g,hv,hC]
  have hInt : Tendsto (fun t => ∫ ω, g (Z t ω) ∂P) (𝓝[>] 0) (𝓝 (f z)) := by
    rw [show f z = ∫ _ω : Ω, g z ∂P from by simp [hvg]]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact Eventually.of_forall fun t =>
        (hgm.comp_aemeasurable (AEMeasurable.of_eval (hZm t))).aestronglyMeasurable
    · exact Eventually.of_forall fun t => Eventually.of_forall (fun ω => hb (Z t ω))
    · exact integrable_const _
    · filter_upwards [hZ0,hZc] with ω h0 hc
      have hg0 : ContinuousAt g (Z 0 ω) := by rwa [h0]
      have hcomp : ContinuousAt (fun s : ℝ => g (Z s ω)) 0 :=
        ContinuousAt.comp (f := fun s : ℝ => Z s ω) hg0 hc
      simpa only [h0] using hcomp.tendsto.mono_left nhdsWithin_le_nhds
  apply hInt.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have hpos : 0 < t := ht
  let q : Fin n → Measure ℝ := fun i => P.map (fun ω => Z t ω i)
  let : ∀ i, SigmaFinite (q i) := fun i => inferInstanceAs (SigmaFinite (P.map (fun ω => Z t ω i)))
  have hgs : Function.support g ⊆ scalarInteriorProduct I n := by
    intro v hv
    apply hWI
    by_contra h
    exact hv (indicator_of_notMem h f)
  rw [independent_terminal_integral_interiorProductDensity P (Z t) q volume I hI (p t)
    (hp t hpos) (hp0 t hpos) (hZm t) (hIndep t hpos) (fun _ => rfl)
    (hDensity t hpos) g hgm hgs]
  have hmul (v : Fin n → ℝ) :
      (∏ i, p t i (v i)) * g v =
        W.indicator (fun v => f v * (∏ i, p t i (v i))) v := by
    by_cases hv : v ∈ W <;> simp [g, hv, mul_comm]
  simp_rw [hmul, integral_indicator hW]
  rw [← Measure.restrict_pi_pi, ← scalarInteriorProduct_eq_pi,
    Measure.restrict_restrict hW, inter_eq_left.mpr hWI]

end InterlacingDiffusions
