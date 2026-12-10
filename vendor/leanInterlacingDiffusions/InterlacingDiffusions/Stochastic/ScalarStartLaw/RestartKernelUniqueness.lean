module

public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.GlobalScalarProducer
public import MatrixBougerol.GeneralLocalSDEUniqueness

/-! One-coordinate form of canonical pathwise uniqueness. The source equation
allows a random initial scalar without a moment hypothesis. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Zero-drift scalar SDEs on the same Brownian basis, with the same possibly
random start and actual canonical equations, agree at every time almost surely. -/
theorem canonical_scalar_pathwise_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {σ : ℝ → ℝ} {L : ℝ≥0} (hσ : LipschitzWith L σ)
    (ξ : Ω → ℝ) (X Y : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hXeq : ∀ t, X t =ᵐ[P] fun ω => ξ ω +
      continuousLocalIto hB ℱ hBa hind (fun s ω => σ (X s ω))
        (fun s => hσ.continuous.comp_stronglyMeasurable (hXa s))
        (hXc.mono fun _ hc => hσ.continuous.comp hc) t ω)
    (hYeq : ∀ t, Y t =ᵐ[P] fun ω => ξ ω +
      continuousLocalIto hB ℱ hBa hind (fun s ω => σ (Y s ω))
        (fun s => hσ.continuous.comp_stronglyMeasurable (hYa s))
        (hYc.mono fun _ hc => hσ.continuous.comp hc) t ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  let σV := fun z : Fin 1 → ℝ => fun _ _ : Fin 1 => σ (z 0)
  have heval : LipschitzWith 1 (fun z : Fin 1 → ℝ => z 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [dist_eq_norm, Pi.sub_apply, NNReal.coe_one, one_mul] using norm_le_pi_norm (z - w) 0
  have hσV : ∀ i j, LipschitzWith L (fun z => σV z i j) := fun _ _ => by
    simpa only [σV, Function.comp_def, mul_one] using hσ.comp heval
  let V := fun (Z : ℝ≥0 → Ω → ℝ) t ω (_ : Fin 1) => Z t ω
  have hVa (Z : ℝ≥0 → Ω → ℝ) (hZa : StronglyAdapted ℱ Z) :
      StronglyAdapted ℱ (V Z) := fun s =>
    (continuous_pi fun _ : Fin 1 => (continuous_id : Continuous (fun z : ℝ => z))).comp_stronglyMeasurable
      (hZa s)
  have hVc (Z : ℝ≥0 → Ω → ℝ) (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) :
      ∀ᵐ ω ∂P, Continuous (fun t => V Z t ω) :=
    hZc.mono fun _ hc => continuous_pi fun _ => hc
  have hEq (Z : ℝ≥0 → Ω → ℝ) (hZa : StronglyAdapted ℱ Z)
      (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
      (hZeq : ∀ t, Z t =ᵐ[P] fun ω => ξ ω +
        continuousLocalIto hB ℱ hBa hind (fun s ω => σ (Z s ω))
          (fun s => hσ.continuous.comp_stronglyMeasurable (hZa s))
          (hZc.mono fun _ hc => hσ.continuous.comp hc) t ω)
      (i : Fin 1) (t : ℝ≥0) :
      (fun ω => V Z t ω i) =ᵐ[P] fun ω => ξ ω +
        (∫ _ in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ)) +
        ∑ j : Fin 1, continuousLocalIto hB ℱ hBa hind
          (fun s ω => σV (V Z s ω) i j)
          (fun s => (hσV i j).continuous.comp_stronglyMeasurable (hVa Z hZa s))
          ((hVc Z hZc).mono fun _ hc => (hσV i j).continuous.comp hc) t ω := by
    simpa only [V, σV, integral_zero, add_zero, Fin.sum_univ_one] using hZeq t
  have hbV : ∀ i : Fin 1, LipschitzWith 0 (fun _ : Fin 1 → ℝ => (0 : ℝ)) := fun _ => by simp
  have h := MatrixBougerol.GeneralLocalSDEUniqueness.globally_lipschitz_pathwise_unique
    1 1 (fun _ => B) (fun _ => hB) ℱ (fun _ => hBa) (fun _ => hind)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ _ => 0) σV 0 L hbV hσV (fun ω _ => ξ ω) (V X) (V Y)
    (hVa X hXa) (hVa Y hYa) (hVc X hXc) (hVc Y hYc)
    (hEq X hXa hXc hXeq) (hEq Y hYa hYc hYeq)
  exact h.mono fun ω hω t => congrFun (hω t) 0

end InterlacingDiffusions.Stochastic.ScalarStartLaw
