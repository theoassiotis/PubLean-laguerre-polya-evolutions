module

public import InterlacingDiffusions.Stochastic.OneWallGrowthTail
import Mathlib.Tactic

/-! Direct adapters for the actual GlobalData/martingale prefix interface
returned by reflected constructors. Coefficient equations are only required on
the selected horizon; boundedness outside it serves only integrability. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Reflection

/-- Changing only the displayed upper-wall index preserves the actual path. -/
def TwoWallSolution.reindexUpper {z l u v : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l u) (h : u = v) : TwoWallSolution z l v := h ▸ S

@[simp] theorem TwoWallSolution.reindexUpper_path {z l u v : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l u) (h : u = v) : (S.reindexUpper h).path = S.path := by
  cases h
  rfl

end InterlacingDiffusions.Reflection
namespace InterlacingDiffusions.Stochastic

/-- The canonical reflected GlobalData path has a uniform L² prefix envelope
under the constructor's actual prefix-only drift/Itô characterizations. -/
theorem one_wall_globalData_prefix_uniform_L2_envelope {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Cb Cσ K A : ℝ≥0) (hb : Continuous b) (hσ : Continuous σ)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (ξ : Ω → ℝ) (D : Ω → Reflection.GlobalData) (R : ℝ)
    (hupper : ∀ ω, (D ω).upper = ContinuousMap.const ℝ≥0 R)
    (hXa : StronglyAdapted ℱ (additiveReflectedPath D))
    (hXb : ∀ᵐ ω ∂P, ∀ t, ‖additiveReflectedPath D t ω‖ ≤ (K : ℝ))
    (I : ℝ≥0 → Ω → ℝ) (hIm : Martingale I ℱ P) (hI2 : ∀ t, MemLp (I t) 2 P)
    (hIc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω)) (T : ℝ≥0)
    (hH : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (additiveReflectedPath D s ω)) t ∧
      I t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hZ : ∀ᵐ ω ∂P, ∀ t, t ≤ T → (D ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath D r.toNNReal ω)) + I t ω)
    (hAR : (A : ℝ) ≤ R)
    (hcap : ∀ᵐ ω ∂P, (D ω).lower 0 ≤ ξ ω ∧ |ξ ω| ≤ (A : ℝ) ∧
      ∀ t ≤ T, |(D ω).lower t| ≤ (A : ℝ)) :
    let k := 32 * (Cb : ℝ)^2 * T + 128 * (Cσ : ℝ)^2
    ∃ U : Ω → ℝ, MemLp U 2 P ∧
      (∀ᵐ ω ∂P, 0 ≤ U ω ∧ ∀ t ≤ T, ‖additiveReflectedPath D t ω‖ ≤ U ω) ∧
      (∫ ω, (U ω)^2 ∂P) ≤ 2 * (A : ℝ)^2 + k *
        ((T : ℝ) + T * ((2 * (A : ℝ)^2 + k * T) * Real.exp (k * T))) := by
  let S := fun ω => (Reflection.globalSolution (D ω)).reindexUpper (hupper ω)
  have hX : ∀ t ω, additiveReflectedPath D t ω = (S ω).path t := by
    intro t ω
    simp only [S, Reflection.TwoWallSolution.reindexUpper_path]
    rfl
  exact one_wall_bounded_prefix_uniform_L2_envelope hB ℱ hBa hind b σ Cb Cσ K A
    hb hσ hbg hσg ξ (fun ω => (D ω).input) (fun ω => (D ω).lower) R S
    (additiveReflectedPath D) I hX hXa
    (Eventually.of_forall (additiveReflectedPath_geometry D).1) hXb hIm hI2 hIc T
    hH hZ hAR hcap

/-- The probability of reaching an artificial outer boundary is bounded by an
explicit inverse-square tail independent of its position R. -/
theorem one_wall_globalData_prefix_exit_probability {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Cb Cσ K A : ℝ≥0) (hb : Continuous b) (hσ : Continuous σ)
    (hbg : ∀ x, ‖b x‖ ≤ (Cb : ℝ) * (1 + |x|))
    (hσg : ∀ x, ‖σ x‖ ≤ (Cσ : ℝ) * (1 + |x|))
    (ξ : Ω → ℝ) (D : Ω → Reflection.GlobalData) (R : ℝ)
    (hupper : ∀ ω, (D ω).upper = ContinuousMap.const ℝ≥0 R)
    (hXa : StronglyAdapted ℱ (additiveReflectedPath D))
    (hXb : ∀ᵐ ω ∂P, ∀ t, ‖additiveReflectedPath D t ω‖ ≤ (K : ℝ))
    (I : ℝ≥0 → Ω → ℝ) (hIm : Martingale I ℱ P) (hI2 : ∀ t, MemLp (I t) 2 P)
    (hIc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω)) (T : ℝ≥0)
    (hH : ∀ t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (additiveReflectedPath D s ω)) t ∧
      I t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hZ : ∀ᵐ ω ∂P, ∀ t, t ≤ T → (D ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath D r.toNNReal ω)) + I t ω)
    (hAR : (A : ℝ) ≤ R)
    (hcap : ∀ᵐ ω ∂P, (D ω).lower 0 ≤ ξ ω ∧ |ξ ω| ≤ (A : ℝ) ∧
      ∀ t ≤ T, |(D ω).lower t| ≤ (A : ℝ))
    (r : ℝ) (hr : 0 < r) :
    let k := 32 * (Cb : ℝ)^2 * T + 128 * (Cσ : ℝ)^2
    P {ω | ∃ t ≤ T, r ≤ ‖additiveReflectedPath D t ω‖} ≤
      ENNReal.ofReal ((2 * (A : ℝ)^2 + k *
        ((T : ℝ) + T * ((2 * (A : ℝ)^2 + k * T) * Real.exp (k * T)))) / r^2) := by
  obtain ⟨U, hU2, hUp, hUe⟩ := one_wall_globalData_prefix_uniform_L2_envelope
    hB ℱ hBa hind b σ Cb Cσ K A hb hσ hbg hσg ξ D R hupper hXa hXb I
    hIm hI2 hIc T hH hZ hAR hcap
  exact prefix_exit_probability_le_of_uniform_L2_envelope (additiveReflectedPath D) T U
    hU2 (hUp.mono fun _ h => h.2) _ hUe r hr

end InterlacingDiffusions.Stochastic
