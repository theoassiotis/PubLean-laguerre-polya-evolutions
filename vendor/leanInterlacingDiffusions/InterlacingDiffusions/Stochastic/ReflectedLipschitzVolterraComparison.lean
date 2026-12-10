module

public import InterlacingDiffusions.Stochastic.ReflectedLipschitzVolterraEnergy
import Mathlib.Tactic

/-! Volterra comparison of actual reflected Picard successors. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

theorem reflected_picard_coefficient_comparison_profile {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (Y Z : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y) (hZa : StronglyAdapted ℱ Z)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hY2 : ∀ t, MemLp (Y t) 2 P) (hZ2 : ∀ t, MemLp (Z t) 2 P)
    (T : ℝ≥0) (g : ℝ → ℝ) (hg : Continuous g)
    (hR : ∀ s ≤ T, (∫ ω, (Y s ω - Z s ω) ^ 2 ∂P) ≤ g s)
    (ξ : Ω → ℝ) (D E : Ω → Reflection.GlobalData) (I J : ℝ≥0 → Ω → ℝ)
    (hwall : ∀ ω, (D ω).lower = (E ω).lower ∧ (D ω).upper = (E ω).upper)
    (hD : ∀ᵐ ω ∂P, ∀ t, (D ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) + I t ω)
    (hE : ∀ᵐ ω ∂P, ∀ t, (E ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Z r.toNNReal ω)) + J t ω)
    (hI : ∀ t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (Y s ω)) t ∧
        I t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hJ : ∀ t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (Z s ω)) t ∧
        J t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H) :
    ∃ V : Ω → ℝ, MemLp V 2 P ∧
      (∫ ω, V ω ^ 2 ∂P) ≤ (Lb : ℝ) ^ 2 * T * (∫ r in Ioc (0 : ℝ) (T : ℝ), g r) ∧
      (∀ t, t ≤ T → (∫ ω, (I t ω - J t ω) ^ 2 ∂P) ≤
        (Lσ : ℝ) ^ 2 * (∫ r in Ioc (0 : ℝ) (t : ℝ), g r)) ∧
      ∀ᵐ ω ∂P, 0 ≤ V ω ∧ ∀ ε : ℝ, 0 ≤ ε →
        (∀ s, s ≤ T → |I s ω - J s ω| ≤ ε) →
        ∀ t, t ≤ T →
          |additiveReflectedPath D t ω - additiveReflectedPath E t ω| ≤ 2 * (V ω + ε)
 := by
  let V := adaptedTimePrimitive (fun t ω => ‖b (Y t ω) - b (Z t ω)‖) T
  obtain ⟨hV2, hVe, hVp⟩ := bounded_lipschitz_drift_variation_profile ℱ b Lb Cb hbL hb
    Y Z hYa hZa hYc hZc hY2 hZ2 g hg T hR
  refine ⟨V, hV2, hVe, ?_, ?_⟩
  · intro t ht
    obtain ⟨H, hH, hHI⟩ := hI t
    obtain ⟨G, hG, hGJ⟩ := hJ t
    rw [ito_terminal_difference_energy_time hB ℱ hBa hind _ _ t H G hH hG
      (I t) (J t) hHI hGJ]
    exact (bounded_lipschitz_coefficient_time_energy_profile ℱ σ Lσ Cσ hσL hσ Y Z
      hYa hZa hYc hZc hY2 hZ2 g hg t (fun s hs => hR s (hs.trans ht))).2.2
  · filter_upwards [hVp, hD, hE, hYc, hZc] with ω hv hd he hy hz
    have hVnonneg : 0 ≤ V ω := by
      have h := hv 0 (show (0 : ℝ≥0) ≤ T from zero_le)
      simpa [V] using h
    refine ⟨hVnonneg, ?_⟩
    intro ε hε hnoise t ht
    have hin (s : ℝ≥0) (hs : s ≤ T) :
        |(D ω).input s - (E ω).input s| ≤ V ω + ε := by
      have hiY : IntegrableOn (fun r : ℝ => b (Y r.toNNReal ω))
          (Ioc (0 : ℝ) (s : ℝ)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mp
          (((hbL.continuous.comp hy).comp continuous_real_toNNReal).intervalIntegrable 0 s)
      have hiZ : IntegrableOn (fun r : ℝ => b (Z r.toNNReal ω))
          (Ioc (0 : ℝ) (s : ℝ)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le s.coe_nonneg).mp
          (((hbL.continuous.comp hz).comp continuous_real_toNNReal).intervalIntegrable 0 s)
      have hid : (D ω).input s - (E ω).input s =
          (∫ r in Ioc (0 : ℝ) (s : ℝ), b (Y r.toNNReal ω) - b (Z r.toNNReal ω)) +
            (I s ω - J s ω) := by
        rw [hd s, he s, integral_sub hiY hiZ]
        ring
      rw [hid]
      exact (abs_add_le _ _).trans (add_le_add (by
        simpa [V, Real.norm_eq_abs] using hv s hs) (hnoise s hs))
    have hp := (Reflection.globalSolution (D ω)).path_data_stability
      (Reflection.globalSolution (E ω)) (add_nonneg hVnonneg hε) (le_refl (0 : ℝ))
      (le_refl (0 : ℝ)) t (fun s hs => hin s (hs.trans ht))
      (fun s _ => by rw [(hwall ω).1]; simp)
      (fun s _ => by rw [(hwall ω).2]; simp)
    simpa [additiveReflectedPath, Reflection.globalMap] using hp

theorem reflected_picard_successor_uniform_profile_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (Y Z : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y) (hZa : StronglyAdapted ℱ Z)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hY2 : ∀ t, MemLp (Y t) 2 P) (hZ2 : ∀ t, MemLp (Z t) 2 P)
    (T : ℝ≥0) (g : ℝ → ℝ) (hg : Continuous g)
    (hR : ∀ s ≤ T, (∫ ω, (Y s ω - Z s ω) ^ 2 ∂P) ≤ g s)
    (ξ : Ω → ℝ) (D E : Ω → Reflection.GlobalData) (I J : ℝ≥0 → Ω → ℝ)
    (hwall : ∀ ω, (D ω).lower = (E ω).lower ∧ (D ω).upper = (E ω).upper)
    (hD : ∀ᵐ ω ∂P, ∀ t, (D ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) + I t ω)
    (hE : ∀ᵐ ω ∂P, ∀ t, (E ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Z r.toNNReal ω)) + J t ω)
    (hI : ∀ t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (Y s ω)) t ∧
        I t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hJ : ∀ t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (Z s ω)) t ∧
        J t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hDa : StronglyAdapted ℱ (additiveReflectedPath D))
    (hEa : StronglyAdapted ℱ (additiveReflectedPath E))
    (hIm : Martingale I ℱ P) (hJm : Martingale J ℱ P)
    (hIc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω))
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hI2 : ∀ t, MemLp (I t) 2 P) (hJ2 : ∀ t, MemLp (J t) 2 P) :
    ∃ U : Ω → ℝ, MemLp U 2 P ∧
      (∀ᵐ ω ∂P, 0 ≤ U ω ∧ ∀ t, t ≤ T →
        ‖additiveReflectedPath D t ω - additiveReflectedPath E t ω‖ ≤ U ω) ∧
      (∫ ω, U ω ^ 2 ∂P) ≤
        (8 * (Lb : ℝ) ^ 2 * T + 32 * (Lσ : ℝ) ^ 2) *
          (∫ r in Ioc (0 : ℝ) (T : ℝ), g r)
 := by
  obtain ⟨V, hV2, hVe, hMe, hpath⟩ := reflected_picard_coefficient_comparison_profile
    hB ℱ hBa hind b σ Lb Lσ Cb Cσ hbL hσL hb hσ Y Z hYa hZa hYc hZc hY2 hZ2
    T g hg hR ξ D E I J hwall hD hE hI hJ
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω - J t ω) :=
    hIc.and hJc |>.mono fun _ h => h.1.sub h.2
  obtain ⟨W, _, hW2, hWpos, hWbound, hWe⟩ :=
    InterlacingDiffusions.exists_L2_maximal_dominator ℱ
      (fun t ω => I t ω - J t ω) (hIm.sub hJm)
      (fun t => (hI2 t).sub (hJ2 t)) hMc T
  let U := fun ω => 2 * (V ω + W ω)
  have hU2 : MemLp U 2 P := (hV2.add hW2).const_mul 2
  refine ⟨U, hU2, ?_, ?_⟩
  · filter_upwards [hpath, hWbound] with ω hp hw
    refine ⟨mul_nonneg (by norm_num) (add_nonneg hp.1 (hWpos ω)), ?_⟩
    intro t ht
    exact hp.2 (W ω) (hWpos ω) (fun s hs => by
      simpa only [Real.norm_eq_abs] using hw s hs) t ht
  · have hWcap : (∫ ω, W ω ^ 2 ∂P) ≤ 4 * ((Lσ : ℝ) ^ 2 * (∫ r in Ioc (0 : ℝ) (T : ℝ), g r)) := by
      linarith only [hWe, hMe T le_rfl]
    have hi : Integrable (fun ω => 8 * V ω ^ 2 + 8 * W ω ^ 2) P :=
      (hV2.integrable_sq.const_mul 8).add (hW2.integrable_sq.const_mul 8)
    calc
      _ ≤ ∫ ω, 8 * V ω ^ 2 + 8 * W ω ^ 2 ∂P := by
        apply integral_mono hU2.integrable_sq hi
        intro ω
        dsimp only [U]
        nlinarith only [sq_nonneg (V ω - W ω)]
      _ = 8 * (∫ ω, V ω ^ 2 ∂P) + 8 * (∫ ω, W ω ^ 2 ∂P) := by
        rw [integral_add (hV2.integrable_sq.const_mul 8) (hW2.integrable_sq.const_mul 8),
          integral_const_mul, integral_const_mul]
      _ ≤ 8 * ((Lb : ℝ) ^ 2 * T * (∫ r in Ioc (0 : ℝ) (T : ℝ), g r)) +
          8 * (4 * ((Lσ : ℝ) ^ 2 * (∫ r in Ioc (0 : ℝ) (T : ℝ), g r))) := by linarith only [hVe, hWcap]
      _ = _ := by ring

end InterlacingDiffusions.Stochastic
