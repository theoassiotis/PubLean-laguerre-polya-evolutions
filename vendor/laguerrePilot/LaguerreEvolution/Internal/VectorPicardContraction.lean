module

public import LaguerreEvolution.Internal.CoupledPicardDifferenceBound
public import LaguerreEvolution.Internal.BoundedVectorPicardSequence
public import LaguerreEvolution.Internal.PicardContractionHorizon
import Mathlib.Tactic

/-! A literal positive dimension-dependent contraction horizon and actual
coupled Picard geometric coordinate errors. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

noncomputable def vectorPicardContractionHorizon (n : ℕ) (Lb Lσ : ℝ≥0) : ℝ≥0 :=
  picardContractionHorizon (((n + 1 : ℕ) : ℝ≥0) * Lb) (((n + 1 : ℕ) : ℝ≥0) * Lσ)

lemma vectorPicardContractionHorizon_pos (n : ℕ) (Lb Lσ : ℝ≥0) :
    0 < vectorPicardContractionHorizon n Lb Lσ :=
  picardContractionHorizon_pos _ _

lemma vectorPicardContractionHorizon_small (n : ℕ) (Lb Lσ : ℝ≥0) :
    vectorPicardContractionHorizon n Lb Lσ ≤ 1 ∧
      2 * (vectorPicardContractionHorizon n Lb Lσ : ℝ) *
        ((vectorPicardContractionHorizon n Lb Lσ : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * n ≤ 1 / 4 := by
  obtain ⟨h₁, h₂⟩ := picardContractionHorizon_small (((n + 1 : ℕ) : ℝ≥0) * Lb) (((n + 1 : ℕ) : ℝ≥0) * Lσ)
  refine ⟨h₁, ?_⟩
  change 2 * (vectorPicardContractionHorizon n Lb Lσ : ℝ) *
    ((vectorPicardContractionHorizon n Lb Lσ : ℝ) * (↑(((n + 1 : ℕ) : ℝ≥0) * Lb)) ^ 2 +
      (↑(((n + 1 : ℕ) : ℝ≥0) * Lσ)) ^ 2) ≤ 1 / 4 at h₂
  simp only [NNReal.coe_mul, NNReal.coe_natCast] at h₂
  have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ 2 * (vectorPicardContractionHorizon n Lb Lσ : ℝ) *
        ((vectorPicardContractionHorizon n Lb Lσ : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = 2 * (vectorPicardContractionHorizon n Lb Lσ : ℝ) *
        ((vectorPicardContractionHorizon n Lb Lσ : ℝ) * (((n + 1 : ℕ) : ℝ) * Lb) ^ 2 +
          (((n + 1 : ℕ) : ℝ) * Lσ) ^ 2) := by ring
    _ ≤ _ := h₂

set_option backward.isDefEq.respectTransparency false in
lemma vector_picard_geometric_difference_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    (T : ℝ≥0) (hsmall : 2 * T * ((T : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * n ≤ 1 / 4) :
    ∀ k i t, t ≤ T → (∫ ω, (X (k + 1) t ω i - X k t ω i) ^ 2 ∂P) ≤
      (2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T) * (1 / 4 : ℝ) ^ k := by
  let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  intro k
  induction k with
  | zero =>
    intro i t ht
    simp only [Nat.zero_add, pow_zero, mul_one, hX0]
    exact (hcap 0 i t).trans (by gcongr)
  | succ k ih =>
    intro i t ht
    obtain ⟨H, hH, hIH⟩ := hI (k + 1) i t
    obtain ⟨G, hG, hIG⟩ := hI k i t
    have hr : ∀ j s, s ≤ t → (∫ ω, (X (k + 1) s ω j - X k s ω j) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k :=
      fun j s hs => ih j s (hs.trans ht)
    have hbound := coupled_picard_successor_difference_bound (hB i) ℱ (hBa i) (hind i) n
      (fun z => b z i) (fun z => σ z i) Lb Lσ Cb Cσ (hbL i) (hσL i) (fun z => hb z i) (fun z => hσ z i)
      (X (k + 1)) (X k) (hXa _) (hXa _) (hXc _) (hXc _) (hX2 _) (hX2 _) (A * (1 / 4 : ℝ) ^ k) t hr
      (fun ω => ξ ω i) (fun ω => X ((k + 1) + 1) t ω i) (fun ω => X (k + 1) t ω i)
      (fun ω => I (k + 1) t ω i) (fun ω => I k t ω i) (hX2 _ i _) (hX2 _ i _) H G hH hG hIH hIG
      (hrec.mono fun _ h => h (k + 1) t i) (hrec.mono fun _ h => h k t i)
    have hqt : 2 * (t : ℝ) * ((t : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * n ≤ 1 / 4 := by
      calc
        _ ≤ 2 * (T : ℝ) * ((T : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * n := by gcongr
        _ ≤ _ := hsmall
    calc
      _ ≤ 2 * (t : ℝ) * ((t : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * n * (A * (1 / 4 : ℝ) ^ k) := hbound
      _ ≤ (1 / 4 : ℝ) * (A * (1 / 4 : ℝ) ^ k) := mul_le_mul_of_nonneg_right hqt (by positivity)
      _ = _ := by dsimp only [A]; rw [pow_succ]; ring

end LaguerreGeneral.Internal
