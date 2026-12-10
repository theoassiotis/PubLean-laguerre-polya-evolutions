module

public import InterlacingDiffusions.Stochastic.ReflectedLipschitzComparison
public import InterlacingDiffusions.Analysis.DoobL2Continuous
import Mathlib.Tactic

/-! Actual short-horizon mean-square contraction of two reflected Picard
successors, with coefficient-dependent stochastic integrals and the proved
continuous-time Doob L² estimate. This is not yet a fixed point theorem. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

theorem reflected_picard_successor_difference_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
        J t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hDa : StronglyAdapted ℱ (additiveReflectedPath D))
    (hEa : StronglyAdapted ℱ (additiveReflectedPath E))
    (hIm : Martingale I ℱ P) (hJm : Martingale J ℱ P)
    (hIc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω))
    (hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω))
    (hI2 : ∀ t, MemLp (I t) 2 P) (hJ2 : ∀ t, MemLp (J t) 2 P) :
    ∀ t, t ≤ T →
      MemLp (fun ω => additiveReflectedPath D t ω - additiveReflectedPath E t ω) 2 P ∧
      (∫ ω, (additiveReflectedPath D t ω - additiveReflectedPath E t ω) ^ 2 ∂P) ≤
        (8 * (Lb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 32 * (Lσ : ℝ) ^ 2 * T) * R
 := by
  obtain ⟨V, hV2, hVe, hMe, hpath⟩ := reflected_picard_coefficient_comparison
    hB ℱ hBa hind b σ Lb Lσ Cb Cσ hbL hσL hb hσ Y Z hYa hZa hYc hZc hY2 hZ2
    T R hR ξ D E I J hwall hD hE hI hJ
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => I t ω - J t ω) :=
    hIc.and hJc |>.mono fun _ h => h.1.sub h.2
  obtain ⟨W, _, hW2, hWpos, hWbound, hWe⟩ :=
    InterlacingDiffusions.exists_L2_maximal_dominator ℱ
      (fun t ω => I t ω - J t ω) (hIm.sub hJm)
      (fun t => (hI2 t).sub (hJ2 t)) hMc T
  have hWcap : (∫ ω, W ω ^ 2 ∂P) ≤ 4 * ((Lσ : ℝ) ^ 2 * R * T) := by
    linarith only [hWe, hMe T le_rfl]
  intro t ht
  have hbound : ∀ᵐ ω ∂P,
      |additiveReflectedPath D t ω - additiveReflectedPath E t ω| ≤ 2 * (V ω + W ω) := by
    filter_upwards [hpath, hWbound] with ω hp hw
    exact hp.2 (W ω) (hWpos ω) (fun s hs => by
      simpa only [Real.norm_eq_abs] using hw s hs) t ht
  obtain ⟨hdiff, he⟩ := reflected_picard_l2_bound_of_envelopes ℱ D E hDa hEa
    V W hV2 hW2 t hbound
  refine ⟨hdiff, ?_⟩
  calc
    _ ≤ 8 * (∫ ω, V ω ^ 2 ∂P) + 8 * (∫ ω, W ω ^ 2 ∂P) := he
    _ ≤ 8 * ((Lb : ℝ) ^ 2 * R * (T : ℝ) ^ 2) +
        8 * (4 * ((Lσ : ℝ) ^ 2 * R * T)) := by linarith only [hVe, hWcap]
    _ = _ := by ring

theorem reflected_picard_successor_uniform_l2_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
        (8 * (Lb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 32 * (Lσ : ℝ) ^ 2 * T) * R
 := by
  obtain ⟨V, hV2, hVe, hMe, hpath⟩ := reflected_picard_coefficient_comparison
    hB ℱ hBa hind b σ Lb Lσ Cb Cσ hbL hσL hb hσ Y Z hYa hZa hYc hZc hY2 hZ2
    T R hR ξ D E I J hwall hD hE hI hJ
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
  · have hWcap : (∫ ω, W ω ^ 2 ∂P) ≤ 4 * ((Lσ : ℝ) ^ 2 * R * T) := by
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
      _ ≤ 8 * ((Lb : ℝ) ^ 2 * R * (T : ℝ) ^ 2) +
          8 * (4 * ((Lσ : ℝ) ^ 2 * R * T)) := by linarith only [hVe, hWcap]
      _ = _ := by ring

end InterlacingDiffusions.Stochastic
