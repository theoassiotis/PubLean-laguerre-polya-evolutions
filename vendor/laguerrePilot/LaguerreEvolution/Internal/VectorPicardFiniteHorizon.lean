module

public import LaguerreEvolution.Internal.PicardExponentialProfile
public import LaguerreEvolution.Internal.BoundedVectorPicardSequence
import Mathlib.Tactic

/-! Actual coupled Picard geometric errors on every finite horizon, using a
produced exponential weight rather than a small-time premise. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma vector_picard_exponential_difference_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsPreBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (b σ : (Fin n → ℝ) → Fin n → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : ∀ i, LipschitzWith Lb (fun z => b z i)) (hσL : ∀ i, LipschitzWith Lσ (fun z => σ z i))
    (hb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ)) (hσ : ∀ z i, ‖σ z i‖ ≤ (Cσ : ℝ))
    (ξ : Ω → Fin n → ℝ) (X I : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (hX0 : X 0 = fun _ => ξ) (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX2 : ∀ k i t, MemLp (fun ω => X k t ω i) 2 P)
    (hI : ∀ k i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X k t ω) i) T ∧
        (fun ω => I k T ω i) =ᵐ[P] itoTerminalIsometry (hB i) ℱ (hBa i) (hind i) H)
    (hrec : ∀ᵐ ω ∂P, ∀ k T i, X (k + 1) T ω i = ξ ω i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) + I k T ω i)
    (hcap : ∀ k i T, (∫ ω, (X (k + 1) T ω i - ξ ω i) ^ 2 ∂P) ≤
      2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T)
    (T : ℝ≥0) :
    let ρ := picardExponentialRate n Lb Lσ T
    let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
    ∀ k i t, t ≤ T → (∫ ω, (X (k + 1) t ω i - X k t ω i) ^ 2 ∂P) ≤
      A * Real.exp (ρ * t) * (1 / 4 : ℝ) ^ k := by
  dsimp only
  let ρ := picardExponentialRate n Lb Lσ T
  let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hρ : 0 < ρ := picardExponentialRate_pos n Lb Lσ T
  intro k
  induction k with
  | zero =>
    intro i t ht
    simp only [Nat.zero_add, pow_zero, mul_one, hX0]
    calc
      _ ≤ A := (hcap 0 i t).trans (by dsimp only [A]; gcongr)
      _ ≤ A * Real.exp (ρ * t) := by
        have he : 1 ≤ Real.exp (ρ * t) := Real.one_le_exp_iff.mpr (mul_nonneg hρ.le t.coe_nonneg)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he hA
  | succ k ih =>
    intro i t ht
    obtain ⟨H, hH, hIH⟩ := hI (k + 1) i t
    obtain ⟨G, hG, hIG⟩ := hI k i t
    let w : ℝ≥0 → ℝ := fun s => A * Real.exp (ρ * s) * (1 / 4 : ℝ) ^ k
    have hw : Continuous w := by dsimp only [w]; fun_prop
    have hr : ∀ j s, s ≤ t → (∫ ω, (X (k + 1) s ω j - X k s ω j) ^ 2 ∂P) ≤ w s :=
      fun j s hs => ih j s (hs.trans ht)
    have hbnd := coupled_picard_successor_profile_bound (hB i) ℱ (hBa i) (hind i) n
      (fun z => b z i) (fun z => σ z i) Lb Lσ Cb Cσ (hbL i) (hσL i) (fun z => hb z i) (fun z => hσ z i)
      (X (k + 1)) (X k) (hXa _) (hXa _) (hXc _) (hXc _) (hX2 _) (hX2 _) w hw t hr
      (fun ω => ξ ω i) (fun ω => X ((k + 1) + 1) t ω i) (fun ω => X (k + 1) t ω i)
      (fun ω => I (k + 1) t ω i) (fun ω => I k t ω i) (hX2 _ i _) (hX2 _ i _) H G hH hG hIH hIG
      (hrec.mono fun _ h => h (k + 1) t i) (hrec.mono fun _ h => h k t i)
    exact hbnd.trans (picard_exponential_profile_step n Lb Lσ T A hA k t ht)

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_lipschitz_vector_picard_all_finite_horizons {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (b σ : (Fin n → ℝ) → Fin n → ℝ) (Lb Lσ : ℝ≥0)
    (hbL : ∀ i, LipschitzWith Lb (fun z => b z i)) (hσL : ∀ i, LipschitzWith Lσ (fun z => σ z i))
    (Cb Cσ : ℝ≥0) (hb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ)) (hσ : ∀ z i, ‖σ z i‖ ≤ (Cσ : ℝ))
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ2 : ∀ i, MemLp (fun ω => ξ ω i) 2 P) :
    ∃ X I : ℕ → ℝ≥0 → Ω → Fin n → ℝ,
      (X 0 = (fun _ => ξ) ∧
      (∀ k, StronglyAdapted ℱ (X k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => X k t ω)) ∧
        (∀ i t, MemLp (fun ω => X k t ω i) 2 P) ∧ (X k 0 =ᵐ[P] ξ)) ∧
      (∀ k, StronglyAdapted ℱ (I k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => I k t ω)) ∧
        ∀ i, Martingale (fun t ω => I k t ω i) ℱ P ∧
          (∀ t, MemLp (fun ω => I k t ω i) 2 P) ∧
          (∀ T, ∃ H : predictableL2Closure ℱ P,
            (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X k t ω) i) T ∧
              (fun ω => I k T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
          (∀ T, (∫ ω, I k T ω i ∂P) = 0) ∧
          ∀ T, (∫ ω, I k T ω i ^ 2 ∂P) ≤ (Cσ : ℝ) ^ 2 * T) ∧
      (∀ᵐ ω ∂P, ∀ k T i, X (k + 1) T ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) + I k T ω i) ∧
      (∀ k i T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X k t ω) i) T ∧
          (fun ω => X (k + 1) T ω i - X (k + 1) 0 ω i -
            ∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) =ᵐ[P]
              itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      ∀ k i T, (∫ ω, (X (k + 1) T ω i - ξ ω i) ^ 2 ∂P) ≤
        2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T ) ∧
      ∀ T : ℝ≥0,
        let ρ := picardExponentialRate n Lb Lσ T
        let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
        (∀ k i t, t ≤ T → (∫ ω, (X (k + 1) t ω i - X k t ω i) ^ 2 ∂P) ≤
          A * Real.exp (ρ * t) * (1 / 4 : ℝ) ^ k) ∧
        ∀ k i t, t ≤ T → (∫ ω, (X (k + 1) t ω i - X k t ω i) ^ 2 ∂P) ≤
          (A * Real.exp (ρ * T)) * (1 / 4 : ℝ) ^ k := by
  obtain ⟨X, I, hX0, hstate, hnoise, hrec, hraw, hcap⟩ := exists_bounded_vector_picard_sequence
    n B hB ℱ hBa hind b σ (continuous_pi fun i => (hbL i).continuous)
      (continuous_pi fun i => (hσL i).continuous) Cb Cσ hb hσ ξ hξa hξ2
  have hweighted (T : ℝ≥0) := vector_picard_exponential_difference_bound n B
    (fun i => (hB i).toIsPreBrownianReal) ℱ hBa hind b σ Lb Lσ Cb Cσ hbL hσL hb hσ ξ X I hX0
    (fun k => (hstate k).1) (fun k => (hstate k).2.1) (fun k => (hstate k).2.2.1)
    (fun k i => ((hnoise k).2.2 i).2.2.1) hrec hcap T
  refine ⟨X, I, ⟨hX0, hstate, hnoise, hrec, hraw, hcap⟩, ?_⟩
  intro T
  dsimp only
  let ρ := picardExponentialRate n Lb Lσ T
  let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
  have hρ : 0 < ρ := picardExponentialRate_pos n Lb Lσ T
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨hweighted T, ?_⟩
  intro k i t ht
  apply (hweighted T k i t ht).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hρ.le)) hA) (by positivity)


end LaguerreGeneral.Internal
