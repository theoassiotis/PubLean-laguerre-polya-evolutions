module

public import LaguerreEvolution.Internal.LocalSDEMomentBound
import Mathlib.Tactic

/-! Same-driver local pathwise uniqueness. Actual solution moments and repeated
mean-square contraction are produced, then continuous paths give a common event. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma bounded_lipschitz_local_pathwise_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0) (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (hbb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσb : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (X Y : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P) (hY2 : ∀ t, MemLp (Y t) 2 P)
    (T : ℝ≥0) (hT : T ≤ picardContractionHorizon Lb Lσ)
    (hXI : ∀ S ≤ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X t ω)) S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (X r.toNNReal ω)) =ᵐ[P]
          itoTerminalIsometry hB ℱ hBa hind H)
    (hYI : ∀ S ≤ T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω)) S ∧
        (fun ω => Y S ω - Y 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω)) =ᵐ[P]
          itoTerminalIsometry hB ℱ hBa hind H)
    (h0 : X 0 =ᵐ[P] Y 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = Y t ω := by
  let A := 4 * (2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hcapX (s) (hs : s ≤ T) : (∫ ω, (X s ω - X 0 ω) ^ 2 ∂P) ≤
      2 * (Cb : ℝ) ^ 2 * (s : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * s := by
    obtain ⟨H, hH, hI⟩ := hXI s hs
    exact bounded_local_sde_centered_cap hB ℱ hBa hind b σ hb.continuous Cb Cσ hbb hσb X hXa hXc hX2 s H hH hI
  have hcapY (s) (hs : s ≤ T) : (∫ ω, (Y s ω - Y 0 ω) ^ 2 ∂P) ≤
      2 * (Cb : ℝ) ^ 2 * (s : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * s := by
    obtain ⟨H, hH, hI⟩ := hYI s hs
    exact bounded_local_sde_centered_cap hB ℱ hBa hind b σ hb.continuous Cb Cσ hbb hσb Y hYa hYc hY2 s H hH hI
  have hbase (s) (hs : s ≤ T) : (∫ ω, (X s ω - Y s ω) ^ 2 ∂P) ≤ A := by
    have hiX := ((hX2 s).sub (hX2 0)).integrable_sq
    have hiY := ((hY2 s).sub (hY2 0)).integrable_sq
    have hp : ∀ᵐ ω ∂P, (X s ω - Y s ω) ^ 2 ≤
        2 * (X s ω - X 0 ω) ^ 2 + 2 * (Y s ω - Y 0 ω) ^ 2 := by
      filter_upwards [h0] with ω hω
      rw [hω]
      nlinarith only [sq_nonneg ((X s ω - Y 0 ω) + (Y s ω - Y 0 ω))]
    calc
      _ ≤ ∫ ω, 2 * (X s ω - X 0 ω) ^ 2 + 2 * (Y s ω - Y 0 ω) ^ 2 ∂P :=
        integral_mono_ae ((hX2 s).sub (hY2 s)).integrable_sq
          ((hiX.const_mul 2).add (hiY.const_mul 2)) hp
      _ = 2 * (∫ ω, (X s ω - X 0 ω) ^ 2 ∂P) + 2 * (∫ ω, (Y s ω - Y 0 ω) ^ 2 ∂P) := by
        change (∫ ω, 2 * (X s - X 0) ω ^ 2 + 2 * (Y s - Y 0) ω ^ 2 ∂P) = _
        rw [integral_add (hiX.const_mul 2) (hiY.const_mul 2), integral_const_mul, integral_const_mul]
        rfl
      _ ≤ 4 * (2 * (Cb : ℝ) ^ 2 * (s : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * s) := by
        linarith only [hcapX s hs, hcapY s hs]
      _ ≤ A := by dsimp only [A]; gcongr
  have hgeo : ∀ n t, t ≤ T → (∫ ω, (X t ω - Y t ω) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simpa only [pow_zero, mul_one] using hbase
    | succ n ih =>
      intro t ht
      obtain ⟨H, hH, hIH⟩ := hXI t ht
      obtain ⟨G, hG, hIG⟩ := hYI t ht
      let M := fun ω => X t ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)
      let N := fun ω => Y t ω - Y 0 ω - ∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)
      have hU : X t =ᵐ[P] (fun ω => X 0 ω + (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)) + M ω) :=
        Eventually.of_forall fun _ => by dsimp only [M]; ring
      have hV : Y t =ᵐ[P] (fun ω => X 0 ω + (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) + N ω) := by
        filter_upwards [h0] with ω hω
        dsimp only [N]
        rw [hω]
        ring
      have hc := picard_successor_difference_bound hB ℱ hBa hind b σ Lb Lσ Cb Cσ hb hσ hbb hσb
        X Y hXa hYa hXc hYc hX2 hY2 (A * (1 / 4 : ℝ) ^ n) t
        (fun s hs => ih s (hs.trans ht)) (X 0) (X t) (Y t) M N (hX2 t) (hY2 t) H G hH hG hIH hIG hU hV
      have hqt : 2 * (t : ℝ) * ((t : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) ≤ 1 / 4 := by
        calc
          _ ≤ 2 * (picardContractionHorizon Lb Lσ : ℝ) *
              ((picardContractionHorizon Lb Lσ : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) := by
                gcongr <;> exact ht.trans hT
          _ ≤ _ := (picardContractionHorizon_small Lb Lσ).2
      calc
        _ ≤ 2 * (t : ℝ) * ((t : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * (A * (1 / 4 : ℝ) ^ n) := hc
        _ ≤ (1 / 4 : ℝ) * (A * (1 / 4 : ℝ) ^ n) := mul_le_mul_of_nonneg_right hqt (by positivity)
        _ = A * (1 / 4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hfixed (t) (ht : t ≤ T) : X t =ᵐ[P] Y t := by
    have hz : (∫ ω, (X t ω - Y t ω) ^ 2 ∂P) = 0 := by
      apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
      have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul A
      rw [mul_zero] at hl
      exact ge_of_tendsto' hl (fun n => hgeo n t ht)
    have he := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X t ω - Y t ω))
      ((hX2 t).sub (hY2 t)).integrable_sq).mp hz
    filter_upwards [he] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hc := continuous_process_indistinguishable (fun t ω => X (min t T) ω)
    (fun t ω => Y (min t T) ω)
    (hXc.mono fun _ h => h.comp (continuous_id.min continuous_const))
    (hYc.mono fun _ h => h.comp (continuous_id.min continuous_const))
    (fun t => hfixed (min t T) (min_le_right _ _))
  filter_upwards [hc] with ω hω t ht
  simpa only [min_eq_left ht] using hω t

end LaguerreGeneral.Internal
