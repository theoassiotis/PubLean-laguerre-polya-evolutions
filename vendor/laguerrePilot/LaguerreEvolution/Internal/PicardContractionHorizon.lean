module

public import LaguerreEvolution.Internal.PicardDifferenceBound
import Mathlib.Tactic

/-! An explicit strictly positive interval and actual geometric Picard errors. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

noncomputable def picardContractionHorizon (Lb Lσ : ℝ≥0) : ℝ≥0 :=
  1 / (8 * (1 + Lb ^ 2 + Lσ ^ 2))

lemma picardContractionHorizon_pos (Lb Lσ : ℝ≥0) : 0 < picardContractionHorizon Lb Lσ := by
  unfold picardContractionHorizon
  positivity

lemma picardContractionHorizon_small (Lb Lσ : ℝ≥0) :
    picardContractionHorizon Lb Lσ ≤ 1 ∧
      2 * (picardContractionHorizon Lb Lσ : ℝ) *
        ((picardContractionHorizon Lb Lσ : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) ≤ 1 / 4 := by
  let t := (picardContractionHorizon Lb Lσ : ℝ)
  have ht : 0 ≤ t := NNReal.coe_nonneg _
  have heq : t = 1 / (8 * (1 + (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2)) := by
    simp only [t, picardContractionHorizon, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add,
      NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_pow]
  have hd : 0 < 8 * (1 + (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) := by positivity
  have ht1 : t ≤ 1 := by rw [heq]; apply (div_le_iff₀ hd).mpr; nlinarith [sq_nonneg (Lb : ℝ), sq_nonneg (Lσ : ℝ)]
  have hid : 8 * (1 + (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * t = 1 := by rw [heq]; field_simp
  refine ⟨ht1, ?_⟩
  change 2 * t * (t * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) ≤ 1 / 4
  calc
    _ ≤ 2 * t * ((Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) := by
      gcongr
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 (sq_nonneg (Lb : ℝ))
    _ ≤ _ := by nlinarith only [hid, ht]

set_option backward.isDefEq.respectTransparency false in
lemma picard_geometric_difference_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0) (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (hbb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσb : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (X I : ℕ → ℝ≥0 → Ω → ℝ)
    (hX0 : X 0 = fun _ => ξ) (hXa : ∀ n, StronglyAdapted ℱ (X n))
    (hXc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => X n t ω)) (hX2 : ∀ n t, MemLp (X n t) 2 P)
    (hI : ∀ n T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X n t ω)) T ∧
        I n T =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hrec : ∀ᵐ ω ∂P, ∀ n T, X (n + 1) T ω = ξ ω +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X n r.toNNReal ω)) + I n T ω)
    (hcap : ∀ n T, (∫ ω, (X (n + 1) T ω - ξ ω) ^ 2 ∂P) ≤
      2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T)
    (T : ℝ≥0) (hsmall : 2 * T * ((T : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) ≤ 1 / 4) :
    ∀ n t, t ≤ T → (∫ ω, (X (n + 1) t ω - X n t ω) ^ 2 ∂P) ≤
      (2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T) * (1 / 4 : ℝ) ^ n := by
  let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  intro n
  induction n with
  | zero =>
    intro t ht
    simp only [Nat.zero_add, pow_zero, mul_one, hX0]
    exact (hcap 0 t).trans (by gcongr)
  | succ n ih =>
    intro t ht
    obtain ⟨H, hH, hIH⟩ := hI (n + 1) t
    obtain ⟨G, hG, hIG⟩ := hI n t
    have hr : ∀ s ≤ t, (∫ ω, (X (n + 1) s ω - X n s ω) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ n :=
      fun s hs => ih s (hs.trans ht)
    have hbound := picard_successor_difference_bound hB ℱ hBa hind b σ Lb Lσ Cb Cσ hb hσ hbb hσb
      (X (n + 1)) (X n) (hXa _) (hXa _) (hXc _) (hXc _) (hX2 _) (hX2 _) (A * (1 / 4 : ℝ) ^ n) t hr
      ξ (X ((n + 1) + 1) t) (X (n + 1) t) (I (n + 1) t) (I n t) (hX2 _ _) (hX2 _ _) H G hH hG hIH hIG
      (hrec.mono fun _ h => h (n + 1) t) (hrec.mono fun _ h => h n t)
    have hqt : 2 * (t : ℝ) * ((t : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) ≤ 1 / 4 := by
      calc
        _ ≤ 2 * (T : ℝ) * ((T : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) := by gcongr
        _ ≤ _ := hsmall
    calc
      _ ≤ 2 * (t : ℝ) * ((t : ℝ) * (Lb : ℝ) ^ 2 + (Lσ : ℝ) ^ 2) * (A * (1 / 4 : ℝ) ^ n) := hbound
      _ ≤ (1 / 4 : ℝ) * (A * (1 / 4 : ℝ) ^ n) := mul_le_mul_of_nonneg_right hqt (mul_nonneg hA (by positivity))
      _ = _ := by dsimp only [A]; rw [pow_succ]; ring

end LaguerreGeneral.Internal
