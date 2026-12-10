module

public import InterlacingDiffusions.Stochastic.ReflectedLipschitzPicard
public import LaguerreEvolution.Internal.PicardDriftVariation
import Mathlib.Tactic

/-! Actual coefficient and path comparison obligations for reflected Picard
successors. Conditional comparison data are the independently constructed
successor contracts, not a fixed point hypothesis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Cancel the actual signed regulator from a successor equation, identifying
its unreflected input. -/
theorem reflected_picard_input_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (b : ℝ → ℝ) (ξ : Ω → ℝ)
    (Y I : ℝ≥0 → Ω → ℝ) (D : Ω → Reflection.GlobalData)
    (hEq : ∀ᵐ ω ∂P, ∀ t, additiveReflectedPath D t ω = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) + I t ω +
      additiveReflectedLower D ω t - additiveReflectedUpper D ω t) :
    ∀ᵐ ω ∂P, ∀ t, (D ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) + I t ω := by
  filter_upwards [hEq] with ω he t
  have hd := (Reflection.globalSolution (D ω)).decomposition t
  have h := he t
  change (Reflection.globalSolution (D ω)).path t = _ at h
  change (Reflection.globalSolution (D ω)).path t =
    (D ω).input t + additiveReflectedLower D ω t - additiveReflectedUpper D ω t at hd
  linarith only [hd, h]

/-- The successor residual terminal characterization is exactly the actual
Itô characterization of its produced martingale, after cancelling the drift
and regulators. -/
theorem reflected_picard_noise_characterization {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (ξ : Ω → ℝ) (Y I : ℝ≥0 → Ω → ℝ)
    (D : Ω → Reflection.GlobalData)
    (hzero : ∀ ω, additiveReflectedPath D 0 ω = ξ ω)
    (hEq : ∀ᵐ ω ∂P, ∀ t, additiveReflectedPath D t ω = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) + I t ω +
      additiveReflectedLower D ω t - additiveReflectedUpper D ω t)
    (hH : ∀ t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (Y s ω)) t ∧
      (fun ω => additiveReflectedPath D t ω - additiveReflectedPath D 0 ω -
        (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) -
        (additiveReflectedLower D ω t - additiveReflectedUpper D ω t)) =ᵐ[P]
          itoTerminalIsometry hB ℱ hBa hind H) :
    ∀ t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (Y s ω)) t ∧
        I t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H := by
  intro t
  obtain ⟨H, hH, hterm⟩ := hH t
  refine ⟨H, hH, ?_⟩
  filter_upwards [hEq, hterm] with ω he ht
  rw [he t, hzero ω] at ht
  linarith only [ht]

/-- Actual reflected paths inherit fixed-time L² integrability from their
walls. No absolute state moment is assumed when constructing the successors. -/
theorem reflectedPath_memLp_of_walls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ) (D : Ω → Reflection.GlobalData)
    (hXa : StronglyAdapted ℱ (additiveReflectedPath D)) (t : ℝ≥0)
    (hl : MemLp (fun ω => (D ω).lower t) 2 P)
    (hu : MemLp (fun ω => (D ω).upper t) 2 P) :
    MemLp (additiveReflectedPath D t) 2 P := by
  apply (hl.norm.add hu.norm).of_le
    (((hXa t).mono (ℱ.le t)).aestronglyMeasurable)
  exact Eventually.of_forall fun ω => by
    have hL := (Reflection.globalSolution (D ω)).lower_bound t
    have hU := (Reflection.globalSolution (D ω)).upper_bound t
    have hUa := le_abs_self ((D ω).upper t)
    have hnLa := neg_abs_le ((D ω).lower t)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (add_nonneg (abs_nonneg ((D ω).lower t))
      (abs_nonneg ((D ω).upper t)))]
    change |additiveReflectedPath D t ω| ≤ |(D ω).lower t| + |(D ω).upper t|
    apply abs_le.mpr
    constructor
    · have hnon := abs_nonneg ((D ω).upper t)
      change (D ω).lower t ≤ additiveReflectedPath D t ω at hL
      linarith
    · have hnon := abs_nonneg ((D ω).lower t)
      change additiveReflectedPath D t ω ≤ (D ω).upper t at hU
      linarith

theorem reflected_picard_coefficient_comparison {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    (T : ℝ≥0) (R : ℝ)
    (hR : ∀ s ≤ T, (∫ ω, (Y s ω - Z s ω) ^ 2 ∂P) ≤ R)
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
      (∫ ω, V ω ^ 2 ∂P) ≤ (Lb : ℝ) ^ 2 * R * (T : ℝ) ^ 2 ∧
      (∀ t, t ≤ T → (∫ ω, (I t ω - J t ω) ^ 2 ∂P) ≤
        (Lσ : ℝ) ^ 2 * R * t) ∧
      ∀ᵐ ω ∂P, 0 ≤ V ω ∧ ∀ ε : ℝ, 0 ≤ ε →
        (∀ s, s ≤ T → |I s ω - J s ω| ≤ ε) →
        ∀ t, t ≤ T →
          |additiveReflectedPath D t ω - additiveReflectedPath E t ω| ≤ 2 * (V ω + ε)
 := by
  let V := adaptedTimePrimitive (fun t ω => ‖b (Y t ω) - b (Z t ω)‖) T
  obtain ⟨hV2, hVe, hVp⟩ := bounded_lipschitz_drift_variation ℱ b Lb Cb hbL hb
    Y Z hYa hZa hYc hZc hY2 hZ2 R T hR
  refine ⟨V, hV2, hVe, ?_, ?_⟩
  · intro t ht
    obtain ⟨H, hH, hHI⟩ := hI t
    obtain ⟨G, hG, hGJ⟩ := hJ t
    rw [ito_terminal_difference_energy_time hB ℱ hBa hind _ _ t H G hH hG
      (I t) (J t) hHI hGJ]
    exact (bounded_lipschitz_coefficient_time_energy ℱ σ Lσ Cσ hσL hσ Y Z
      hYa hZa hYc hZc hY2 hZ2 R t (fun s hs => hR s (hs.trans ht))).2.2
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


/-- Integrate a genuine reflected prefix envelope. This elementary estimate
will combine the produced drift envelope with the martingale maximal envelope. -/
theorem reflected_picard_l2_bound_of_envelopes {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℝ≥0 mΩ) (D E : Ω → Reflection.GlobalData)
    (hDa : StronglyAdapted ℱ (additiveReflectedPath D))
    (hEa : StronglyAdapted ℱ (additiveReflectedPath E))
    (V W : Ω → ℝ) (hV : MemLp V 2 P) (hW : MemLp W 2 P) (t : ℝ≥0)
    (hbound : ∀ᵐ ω ∂P,
      |additiveReflectedPath D t ω - additiveReflectedPath E t ω| ≤ 2 * (V ω + W ω)) :
    MemLp (fun ω => additiveReflectedPath D t ω - additiveReflectedPath E t ω) 2 P ∧
      (∫ ω, (additiveReflectedPath D t ω - additiveReflectedPath E t ω) ^ 2 ∂P) ≤
        8 * (∫ ω, V ω ^ 2 ∂P) + 8 * (∫ ω, W ω ^ 2 ∂P) := by
  have hdiff : AEStronglyMeasurable
      (fun ω => additiveReflectedPath D t ω - additiveReflectedPath E t ω) P :=
    (((hDa t).mono (ℱ.le t)).aestronglyMeasurable).sub
      (((hEa t).mono (ℱ.le t)).aestronglyMeasurable)
  have hdiff2 : MemLp
      (fun ω => additiveReflectedPath D t ω - additiveReflectedPath E t ω) 2 P := by
    apply ((hV.add hW).const_mul 2).of_le hdiff
    filter_upwards [hbound] with ω hω
    exact hω.trans (le_abs_self _)
  refine ⟨hdiff2, ?_⟩
  have hi : Integrable (fun ω => 8 * V ω ^ 2 + 8 * W ω ^ 2) P :=
    (hV.integrable_sq.const_mul 8).add (hW.integrable_sq.const_mul 8)
  calc
    _ ≤ ∫ ω, 8 * V ω ^ 2 + 8 * W ω ^ 2 ∂P := by
      apply integral_mono_ae hdiff2.integrable_sq hi
      filter_upwards [hbound] with ω hω
      have hs := pow_le_pow_left₀ (abs_nonneg _) hω 2
      rw [sq_abs] at hs
      nlinarith only [hs, sq_nonneg (V ω - W ω)]
    _ = _ := by
      rw [integral_add (hV.integrable_sq.const_mul 8) (hW.integrable_sq.const_mul 8),
        integral_const_mul, integral_const_mul]

end InterlacingDiffusions.Stochastic
