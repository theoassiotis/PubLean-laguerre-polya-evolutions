module

public import LaguerreEvolution.Internal.CoupledProfileEnergy
import Mathlib.Tactic

/-! A coupled actual same-driver successor comparison retaining a continuous
error profile under its genuine time integral. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma coupled_picard_successor_profile_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (n : ℕ) (b σ : (Fin n → ℝ) → ℝ) (Lb Lσ Cb Cσ : ℝ≥0) (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (hbb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσb : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (Y Z : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y) (hZa : StronglyAdapted ℱ Z)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hY2 : ∀ i t, MemLp (fun ω => Y t ω i) 2 P) (hZ2 : ∀ i t, MemLp (fun ω => Z t ω i) 2 P)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (T : ℝ≥0)
    (hR : ∀ i s, s ≤ T → (∫ ω, (Y s ω i - Z s ω i) ^ 2 ∂P) ≤ w s)
    (ξ U V M N : Ω → ℝ) (hU2 : MemLp U 2 P) (hV2 : MemLp V 2 P)
    (H G : predictableL2Closure ℱ P)
    (hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω)) T)
    (hG : (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Z t ω)) T)
    (hM : M =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hN : N =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind G)
    (hU : U =ᵐ[P] (fun ω => ξ ω + (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω)) + M ω))
    (hV : V =ᵐ[P] (fun ω => ξ ω + (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Z r.toNNReal ω)) + N ω)) :
    (∫ ω, (U ω - V ω) ^ 2 ∂P) ≤
      2 * ((T : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * (n : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal) := by
  let A := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω) - b (Z r.toNNReal ω)
  obtain ⟨hA2, hAe⟩ := bounded_lipschitz_coupled_profile_drift_energy ℱ n b Lb Cb hb hbb Y Z hYa hZa hYc hZc hY2 hZ2 w hw T hR
  change MemLp A 2 P at hA2
  have hM2 : MemLp M 2 P := (memLp_congr_ae hM).mpr (Lp.memLp _)
  have hN2 : MemLp N 2 P := (memLp_congr_ae hN).mpr (Lp.memLp _)
  have heN : (∫ ω, (M ω - N ω) ^ 2 ∂P) ≤ (Lσ : ℝ) ^ 2 * (n : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal) := by
    rw [ito_terminal_difference_energy_time hB ℱ hBa hind _ _ T H G hH hG M N hM hN]
    exact (bounded_lipschitz_coupled_profile_energy ℱ n σ Lσ Cσ hσ hσb Y Z hYa hZa hYc hZc hY2 hZ2 w hw T hR).2.2
  have heq : ∀ᵐ ω ∂P, U ω - V ω = A ω + (M ω - N ω) := by
    filter_upwards [hU, hV, hYc, hZc] with ω hu hv hy hz
    have hiY : IntegrableOn (fun r : ℝ => b (Y r.toNNReal ω)) (Ioc (0 : ℝ) (T : ℝ)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((hb.continuous.comp hy).comp continuous_real_toNNReal).intervalIntegrable 0 T)
    have hiZ : IntegrableOn (fun r : ℝ => b (Z r.toNNReal ω)) (Ioc (0 : ℝ) (T : ℝ)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((hb.continuous.comp hz).comp continuous_real_toNNReal).intervalIntegrable 0 T)
    dsimp only [A]
    rw [integral_sub hiY hiZ]
    linarith only [hu, hv]
  have hi : Integrable (fun ω => 2 * A ω ^ 2 + 2 * (M ω - N ω) ^ 2) P :=
    (hA2.integrable_sq.const_mul 2).add ((hM2.sub hN2).integrable_sq.const_mul 2)
  calc
    _ ≤ ∫ ω, 2 * A ω ^ 2 + 2 * (M ω - N ω) ^ 2 ∂P := by
      apply integral_mono_ae (hU2.sub hV2).integrable_sq hi
      filter_upwards [heq] with ω hω
      change (U ω - V ω) ^ 2 ≤ _
      rw [hω]
      nlinarith only [sq_nonneg (A ω - (M ω - N ω))]
    _ = 2 * (∫ ω, A ω ^ 2 ∂P) + 2 * (∫ ω, (M ω - N ω) ^ 2 ∂P) := by
      change (∫ ω, 2 * A ω ^ 2 + 2 * (M - N) ω ^ 2 ∂P) = _
      rw [integral_add (hA2.integrable_sq.const_mul 2) ((hM2.sub hN2).integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul]
      rfl
    _ ≤ 2 * ((Lb : ℝ) ^ 2 * (n : ℝ) * T * (∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal)) + 2 * ((Lσ : ℝ) ^ 2 * (n : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal)) := by linarith only [hAe, heN]
    _ = _ := by ring

end LaguerreGeneral.Internal
