module

public import InterlacingDiffusions.Stochastic.ReflectedApproximationDrivers
import Mathlib.Tactic

/-! The actual reflected approximation sequence is Cauchy in uniform path
square mean, expressed using produced measurable L2 dominators. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Upgrade bounded-state L1 Cauchy and actual mixed-noise energy Cauchy
to actual L2 uniform prefix dominators for every sufficiently late pair. -/
theorem reflected_approximation_uniform_l2_cauchy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b : ℝ → ℝ) (Lb Cb K : ℝ≥0) (hbL : LipschitzWith Lb b)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ))
    (D : ℕ → Ω → Reflection.GlobalData)
    (hDa : ∀ i, StronglyAdapted ℱ (additiveReflectedPath (D i)))
    (hD2 : ∀ i t, MemLp (additiveReflectedPath (D i) t) 2 P)
    (T : ℝ≥0)
    (hcap : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, ‖additiveReflectedPath (D i) t ω‖ ≤ (K : ℝ))
    (hR : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ t ≤ T,
      (∫ ω, |additiveReflectedPath (D i) t ω - additiveReflectedPath (D j) t ω| ∂P) < δ)
    (ξ : Ω → ℝ) (I N : ℕ → ℝ≥0 → Ω → ℝ)
    (hwall : ∀ i j ω, (D i ω).lower = (D j ω).lower ∧ (D i ω).upper = (D j ω).upper)
    (hD : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, (D i ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath (D i) r.toNNReal ω)) + I i t ω)
    (hI : ∀ i, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (N i) T ∧
      I i T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hIm : ∀ i, Martingale (I i) ℱ P)
    (hIc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => I i t ω))
    (hI2 : ∀ i t, MemLp (I i t) 2 P)
    (hQ : ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ i ≥ N₀, ∀ j ≥ N₀,
      (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (N i r.toNNReal ω - N j r.toNNReal ω)^2 ∂P) < δ) :
    ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ i ≥ N₀, ∀ j ≥ N₀,
      ∃ U : Ω → ℝ, MemLp U 2 P ∧
        (∀ᵐ ω ∂P, 0 ≤ U ω ∧ ∀ t ≤ T,
          ‖additiveReflectedPath (D i) t ω - additiveReflectedPath (D j) t ω‖ ≤ U ω) ∧
        (∫ ω, U ω^2 ∂P) < δ := by
  intro δ hδ
  let C : ℝ := 16 * (Lb : ℝ)^2 * (K : ℝ) * (T : ℝ)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let ε : ℝ := δ / (C + 33)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨n, hn⟩ := hR ε hε
  obtain ⟨m, hm⟩ := hQ ε hε
  refine ⟨max n m, fun i hi j hj => ?_⟩
  have hin : n ≤ i := (le_max_left n m).trans hi
  have hjn : n ≤ j := (le_max_left n m).trans hj
  have him : m ≤ i := (le_max_right n m).trans hi
  have hjm : m ≤ j := (le_max_right n m).trans hj
  obtain ⟨U, hU2, hUp, hUe⟩ := reflected_approximation_uniform_l2_bound hB ℱ hBa hind
    b Lb Cb K hbL hb (D i) (D j) (hDa i) (hDa j) (hD2 i) (hD2 j) T ε
    ((hcap i).and (hcap j) |>.mono fun ω h t ht => ⟨h.1 t ht, h.2 t ht⟩)
    (fun t ht => (hn i hin j hjn t ht).le)
    ξ (I i) (I j) (N i) (N j) (hwall i j) (hD i) (hD j) (hI i) (hI j)
    (hIm i) (hIm j) (hIc i) (hIc j) (hI2 i) (hI2 j)
  refine ⟨U, hU2, hUp, hUe.trans_lt ?_⟩
  have hqe := hm i him j hjm
  change C * ε + 32 * _ < δ
  have heq : δ = (C + 33) * ε := by dsimp only [ε]; field_simp
  rw [heq]
  nlinarith only [hqe, hε]

end InterlacingDiffusions.Stochastic
