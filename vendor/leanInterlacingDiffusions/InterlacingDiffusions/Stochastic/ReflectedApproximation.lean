module

public import InterlacingDiffusions.Stochastic.ReflectedLipschitzContraction
import Mathlib.Tactic

/-! Actual uniform path-square-mean approximation bounds from state L1 and
mixed noise energies. Input equations are imposed only through the horizon;
there is no autonomous continuation or uniform convergence assumption. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- A common deterministic state cap converts the actual L1 gap into L2. -/
theorem bounded_gap_sq_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (Y Z : Ω → ℝ) (K : ℝ≥0)
    (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P)
    (hcap : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ (K : ℝ) ∧ ‖Z ω‖ ≤ (K : ℝ))
    (hgap : Integrable (fun ω => |Y ω - Z ω|) P) :
    (∫ ω, (Y ω - Z ω)^2 ∂P) ≤ 2 * (K : ℝ) * (∫ ω, |Y ω - Z ω| ∂P) := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hY.sub hZ).integrable_sq (hgap.const_mul _)
  filter_upwards [hcap] with ω hc
  have hb : |Y ω - Z ω| ≤ 2 * (K : ℝ) := by
    simpa only [Real.norm_eq_abs] using (norm_sub_le (Y ω) (Z ω)).trans (by linarith [hc.1, hc.2])
  simp only [Pi.sub_apply]
  nlinarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg (Y ω - Z ω)), sq_abs (Y ω - Z ω)]

/-- Actual same-wall reflected paths admit a single L2 prefix dominator.
The mixed-noise term is its actual canonical Ito horizon energy. -/
theorem reflected_approximation_uniform_l2_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b : ℝ → ℝ) (Lb Cb K : ℝ≥0) (hbL : LipschitzWith Lb b)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ))
    (D E : Ω → Reflection.GlobalData)
    (hDa : StronglyAdapted ℱ (additiveReflectedPath D))
    (hEa : StronglyAdapted ℱ (additiveReflectedPath E))
    (hD2 : ∀ t, MemLp (additiveReflectedPath D t) 2 P)
    (hE2 : ∀ t, MemLp (additiveReflectedPath E t) 2 P)
    (T : ℝ≥0) (R : ℝ)
    (hcap : ∀ᵐ ω ∂P, ∀ t ≤ T,
      ‖additiveReflectedPath D t ω‖ ≤ (K : ℝ) ∧ ‖additiveReflectedPath E t ω‖ ≤ (K : ℝ))
    (hR : ∀ t ≤ T,
      (∫ ω, |additiveReflectedPath D t ω - additiveReflectedPath E t ω| ∂P) ≤ R)
    (ξ : Ω → ℝ) (I J N M : ℝ≥0 → Ω → ℝ)
    (hwall : ∀ ω, (D ω).lower = (E ω).lower ∧ (D ω).upper = (E ω).upper)
    (hD : ∀ᵐ ω ∂P, ∀ t ≤ T, (D ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath D r.toNNReal ω)) + I t ω)
    (hE : ∀ᵐ ω ∂P, ∀ t ≤ T, (E ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath E r.toNNReal ω)) + J t ω)
    (hI : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand N T ∧
      I T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hJ : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand M T ∧
      J T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hIm : Martingale I ℱ P) (hJm : Martingale J ℱ P)
    (hIc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω))
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hI2 : ∀ t, MemLp (I t) 2 P) (hJ2 : ∀ t, MemLp (J t) 2 P) :
    ∃ U : Ω → ℝ, MemLp U 2 P ∧
      (∀ᵐ ω ∂P, 0 ≤ U ω ∧ ∀ t ≤ T,
        ‖additiveReflectedPath D t ω - additiveReflectedPath E t ω‖ ≤ U ω) ∧
      (∫ ω, U ω^2 ∂P) ≤ 16 * (Lb : ℝ)^2 * (K : ℝ) * (T : ℝ)^2 * R +
        32 * (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (N r.toNNReal ω - M r.toNNReal ω)^2 ∂P) := by
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => additiveReflectedPath D t ω) :=
    Eventually.of_forall fun ω => (Reflection.globalSolution (D ω)).path.continuous
  have hEc : ∀ᵐ ω ∂P, Continuous (fun t => additiveReflectedPath E t ω) :=
    Eventually.of_forall fun ω => (Reflection.globalSolution (E ω)).path.continuous
  have hsq (t : ℝ≥0) (ht : t ≤ T) :
      (∫ ω, (additiveReflectedPath D t ω - additiveReflectedPath E t ω)^2 ∂P) ≤ 2 * K * R := by
    exact (bounded_gap_sq_integral_le _ _ K (hD2 t) (hE2 t)
      (hcap.mono fun ω h => h t ht) (((hD2 t).sub (hE2 t)).integrable (by norm_num)).norm).trans
        (mul_le_mul_of_nonneg_left (hR t ht) (by positivity))
  let V := adaptedTimePrimitive (fun t ω =>
    ‖b (additiveReflectedPath D t ω) - b (additiveReflectedPath E t ω)‖) T
  obtain ⟨hV2, hVe, hVp⟩ := bounded_lipschitz_drift_variation ℱ b Lb Cb hbL hb
    _ _ hDa hEa hDc hEc hD2 hE2 (2 * K * R) T hsq
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω - J t ω) :=
    hIc.and hJc |>.mono fun _ h => h.1.sub h.2
  obtain ⟨W, _, hW2, hWpos, hWbound, hWe⟩ :=
    InterlacingDiffusions.exists_L2_maximal_dominator ℱ (fun t ω => I t ω - J t ω)
      (hIm.sub hJm) (fun t => (hI2 t).sub (hJ2 t)) hMc T
  obtain ⟨H, hH, hHI⟩ := hI
  obtain ⟨G, hG, hGJ⟩ := hJ
  have henergy := ito_terminal_difference_energy_time hB ℱ hBa hind N M T H G hH hG
    (I T) (J T) hHI hGJ
  let U := fun ω => 2 * (V ω + W ω)
  have hU2 : MemLp U 2 P := (hV2.add hW2).const_mul 2
  refine ⟨U, hU2, ?_, ?_⟩
  · filter_upwards [hVp, hD, hE, hDc, hEc, hWbound] with ω hv hd he hy hz hw
    have hVpos : 0 ≤ V ω := by
      have h := hv 0 (show (0 : ℝ≥0) ≤ T from zero_le)
      simpa [V] using h
    refine ⟨mul_nonneg (by norm_num) (add_nonneg hVpos (hWpos ω)), ?_⟩
    intro t ht
    have hin (s : ℝ≥0) (hs : s ≤ t) :
        |(D ω).input s - (E ω).input s| ≤ V ω + W ω := by
      have hiY : IntegrableOn (fun r : ℝ => b (additiveReflectedPath D r.toNNReal ω))
          (Ioc (0 : ℝ) (s : ℝ)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mp
          (((hbL.continuous.comp hy).comp continuous_real_toNNReal).intervalIntegrable 0 s)
      have hiZ : IntegrableOn (fun r : ℝ => b (additiveReflectedPath E r.toNNReal ω))
          (Ioc (0 : ℝ) (s : ℝ)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mp
          (((hbL.continuous.comp hz).comp continuous_real_toNNReal).intervalIntegrable 0 s)
      have hid : (D ω).input s - (E ω).input s =
          (∫ r in Ioc (0 : ℝ) (s : ℝ), b (additiveReflectedPath D r.toNNReal ω) -
            b (additiveReflectedPath E r.toNNReal ω)) + (I s ω - J s ω) := by
        rw [hd s (hs.trans ht), he s (hs.trans ht), integral_sub hiY hiZ]
        ring
      rw [hid]
      exact (abs_add_le _ _).trans (add_le_add (by
        simpa [V, Real.norm_eq_abs] using hv s (hs.trans ht)) (by
        simpa only [Real.norm_eq_abs] using hw s (hs.trans ht)))
    have hp := (Reflection.globalSolution (D ω)).path_data_stability
      (Reflection.globalSolution (E ω)) (add_nonneg hVpos (hWpos ω)) (le_refl (0 : ℝ))
      (le_refl (0 : ℝ)) t hin (fun s _ => by rw [(hwall ω).1]; simp)
      (fun s _ => by rw [(hwall ω).2]; simp)
    simpa [U, Real.norm_eq_abs, additiveReflectedPath, Reflection.globalMap] using hp
  · have hi : Integrable (fun ω => 8 * V ω^2 + 8 * W ω^2) P :=
      (hV2.integrable_sq.const_mul 8).add (hW2.integrable_sq.const_mul 8)
    calc
      _ ≤ ∫ ω, 8 * V ω^2 + 8 * W ω^2 ∂P := by
        apply integral_mono hU2.integrable_sq hi
        intro ω
        dsimp only [U]
        nlinarith only [sq_nonneg (V ω - W ω)]
      _ = 8 * (∫ ω, V ω^2 ∂P) + 8 * (∫ ω, W ω^2 ∂P) := by
        rw [integral_add (hV2.integrable_sq.const_mul 8) (hW2.integrable_sq.const_mul 8),
          integral_const_mul, integral_const_mul]
      _ ≤ 8 * ((Lb : ℝ)^2 * (2 * K * R) * (T : ℝ)^2) +
          8 * (4 * (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, (N r.toNNReal ω - M r.toNNReal ω)^2 ∂P)) := by
        rw [henergy] at hWe
        linarith only [hVe, hWe]
      _ = _ := by ring

end InterlacingDiffusions.Stochastic
