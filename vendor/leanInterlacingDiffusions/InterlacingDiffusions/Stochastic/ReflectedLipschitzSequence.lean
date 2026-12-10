module

public import InterlacingDiffusions.Stochastic.ReflectedLipschitzPicard
import Mathlib.Tactic

/-! A genuinely constructed reflected stochastic Picard family for bounded
continuous coefficients. No convergence or SDER fixed point is asserted.
Every successor is the actual two-wall map of produced ordinary and stochastic
integrals of the preceding iterate. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Construct every reflected stochastic Picard iterate and its actual
same-driver integral. The explicit completeness premise is inherited from the
all-path repair, and is not silently treated as a paper hypothesis. -/
theorem exists_bounded_reflected_picard_sequence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (hbc : Continuous b) (hσc : Continuous σ) (Cb Cσ : ℝ≥0)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hsep : ∀ ω t, l ω t < u ω t)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0) :
    ∃ X : ℕ → ℝ≥0 → Ω → ℝ,
      ∃ D : ℕ → Ω → Reflection.GlobalData, ∃ I : ℕ → ℝ≥0 → Ω → ℝ,
      X 0 = (fun _ => ξ) ∧
      (∀ n, X (n + 1) = additiveReflectedPath (D n)) ∧
      (∀ n, StronglyAdapted ℱ (X n)) ∧
      (∀ n ω, Continuous (fun t => X n t ω)) ∧
      (∀ n ω, X n 0 ω = ξ ω) ∧
      (∀ n ω, (D n ω).lower = l ω ∧ (D n ω).upper = u ω) ∧
      (∀ n, StronglyAdapted ℱ (fun t ω =>
        additiveReflectedLower (D n) ω t - additiveReflectedUpper (D n) ω t)) ∧
      (∀ n, StronglyAdapted ℱ (I n) ∧ Martingale (I n) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I n t ω)) ∧ (∀ t, MemLp (I n t) 2 P)) ∧
      (∀ᵐ ω ∂P, ∀ n T, X (n + 1) T ω = ξ ω +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X n r.toNNReal ω)) + I n T ω +
        additiveReflectedLower (D n) ω T - additiveReflectedUpper (D n) ω T) ∧
      ∀ n T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => σ (X n t ω)) T ∧
          (fun ω => X (n + 1) T ω - X (n + 1) 0 ω -
            (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X n r.toNNReal ω)) -
            (additiveReflectedLower (D n) ω T - additiveReflectedUpper (D n) ω T)) =ᵐ[P]
              itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H
 := by
  let S := {Y : ℝ≥0 → Ω → ℝ // StronglyAdapted ℱ Y ∧
    (∀ ω, Continuous (fun t => Y t ω)) ∧ ∀ ω, Y 0 ω = ξ ω}
  let y0 : S := ⟨fun _ => ξ,
    (fun t => hξa.mono (ℱ.mono (show (0 : ℝ≥0) ≤ t from zero_le))),
    (fun _ => continuous_const), (fun _ => rfl)⟩
  have hex (Y : S) := exists_bounded_reflected_picard_step hB ℱ hBa hind hnull
    b σ hbc hσc Cb Cσ hb hσ ξ hξa hξ2 l u hl hu hsep hinitL hinitU
    Y.val Y.property.1 (Eventually.of_forall Y.property.2.1)
  choose D J hwall hXa hnet hinit hJa hJm hJc hJ2 hEq hH using hex
  let f : S → S := fun Y => ⟨additiveReflectedPath (D Y), hXa Y,
    (fun ω => (Reflection.globalMap (D Y ω)).continuous), hinit Y⟩
  let seq : ℕ → S := fun n => f^[n] y0
  let X := fun n => (seq n).val
  let DD := fun n => D (seq n)
  let II := fun n => J (seq n)
  have hnext (n : ℕ) : X (n + 1) = additiveReflectedPath (DD n) := by
    simp only [X, seq, DD, Function.iterate_succ_apply']
    rfl
  have heq (n : ℕ) : ∀ᵐ ω ∂P, ∀ T, X (n + 1) T ω = ξ ω +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X n r.toNNReal ω)) + II n T ω +
      additiveReflectedLower (DD n) ω T - additiveReflectedUpper (DD n) ω T := by
    rw [hnext]
    exact hEq (seq n)
  refine ⟨X, DD, II, rfl, hnext, (fun n => (seq n).property.1),
    (fun n => (seq n).property.2.1), (fun n => (seq n).property.2.2),
    (fun n => hwall (seq n)), (fun n => hnet (seq n)),
    (fun n => ⟨hJa (seq n), hJm (seq n), hJc (seq n), hJ2 (seq n)⟩),
    ae_all_iff.mpr heq, ?_⟩
  intro n T
  rw [hnext]
  exact hH (seq n) T

end InterlacingDiffusions.Stochastic
