module

public import InterlacingDiffusions.Stochastic.ReflectedLipschitzContraction
import Mathlib.Tactic

/-! Genuine geometric contraction of an actual reflected Picard family.
The initial difference moment is an explicit intermediate obligation, later
discharged by a wall envelope in the construction theorem. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

theorem reflected_picard_geometric_difference_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (X : ℕ → ℝ≥0 → Ω → ℝ)
    (D : ℕ → Ω → Reflection.GlobalData) (I : ℕ → ℝ≥0 → Ω → ℝ)
    (hnext : ∀ n, X (n + 1) = additiveReflectedPath (D n))
    (hXa : ∀ n, StronglyAdapted ℱ (X n))
    (hXc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => X n t ω))
    (hX2 : ∀ n t, MemLp (X n t) 2 P)
    (hwall : ∀ n ω, (D (n + 1) ω).lower = (D n ω).lower ∧
      (D (n + 1) ω).upper = (D n ω).upper)
    (hD : ∀ᵐ ω ∂P, ∀ n t, (D n ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X n r.toNNReal ω)) + I n t ω)
    (hI : ∀ n t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (X n s ω)) t ∧
        I n t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hIm : ∀ n, Martingale (I n) ℱ P)
    (hIc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => I n t ω))
    (hI2 : ∀ n t, MemLp (I n t) 2 P)
    (T : ℝ≥0) (A : ℝ) (hA : 0 ≤ A)
    (hbase : ∀ t, t ≤ T → (∫ ω, (X 1 t ω - X 0 t ω) ^ 2 ∂P) ≤ A)
    (hsmall : 8 * (Lb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 32 * (Lσ : ℝ) ^ 2 * T ≤ 1 / 4) :
    ∀ n t, t ≤ T → (∫ ω, (X (n + 1) t ω - X n t ω) ^ 2 ∂P) ≤
      A * (1 / 4 : ℝ) ^ n
 := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa only [Nat.zero_add, pow_zero, mul_one] using hbase t ht
  | succ n ih =>
    intro t ht
    have hDa : StronglyAdapted ℱ (additiveReflectedPath (D (n + 1))) := by
      rw [← hnext]
      exact hXa _
    have hEa : StronglyAdapted ℱ (additiveReflectedPath (D n)) := by
      rw [← hnext]
      exact hXa _
    have he := reflected_picard_successor_difference_bound hB ℱ hBa hind
      b σ Lb Lσ Cb Cσ hbL hσL hb hσ (X (n + 1)) (X n)
      (hXa _) (hXa _) (hXc _) (hXc _) (hX2 _) (hX2 _)
      T (A * (1 / 4 : ℝ) ^ n) ih ξ (D (n + 1)) (D n) (I (n + 1)) (I n)
      (hwall n) (hD.mono fun _ h => h (n + 1)) (hD.mono fun _ h => h n)
      (hI (n + 1)) (hI n) hDa hEa (hIm _) (hIm _) (hIc _) (hIc _) (hI2 _) (hI2 _) t ht
    rw [← hnext (n + 1), ← hnext n] at he
    calc
      _ ≤ (8 * (Lb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 32 * (Lσ : ℝ) ^ 2 * T) *
          (A * (1 / 4 : ℝ) ^ n) := he.2
      _ ≤ (1 / 4 : ℝ) * (A * (1 / 4 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right hsmall (mul_nonneg hA (by positivity))
      _ = _ := by rw [pow_succ]; ring

theorem exists_reflected_picard_geometric_envelopes {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (X : ℕ → ℝ≥0 → Ω → ℝ)
    (D : ℕ → Ω → Reflection.GlobalData) (I : ℕ → ℝ≥0 → Ω → ℝ)
    (hnext : ∀ n, X (n + 1) = additiveReflectedPath (D n))
    (hXa : ∀ n, StronglyAdapted ℱ (X n))
    (hXc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => X n t ω))
    (hX2 : ∀ n t, MemLp (X n t) 2 P)
    (hwall : ∀ n ω, (D (n + 1) ω).lower = (D n ω).lower ∧
      (D (n + 1) ω).upper = (D n ω).upper)
    (hD : ∀ᵐ ω ∂P, ∀ n t, (D n ω).input t = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X n r.toNNReal ω)) + I n t ω)
    (hI : ∀ n t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun s ω => σ (X n s ω)) t ∧
        I n t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hIm : ∀ n, Martingale (I n) ℱ P)
    (hIc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => I n t ω))
    (hI2 : ∀ n t, MemLp (I n t) 2 P)
    (T : ℝ≥0) (A : ℝ) (hA : 0 ≤ A)
    (U0 : Ω → ℝ) (hU02 : MemLp U0 2 P)
    (hU0 : ∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖X 1 t ω - X 0 t ω‖ ≤ U0 ω)
    (hU0e : (∫ ω, U0 ω ^ 2 ∂P) ≤ A)
    (hsmall : 8 * (Lb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 32 * (Lσ : ℝ) ^ 2 * T ≤ 1 / 4) :
    ∃ U : ℕ → Ω → ℝ, (∀ n, MemLp (U n) 2 P) ∧
      (∀ᵐ ω ∂P, ∀ n t, t ≤ T → ‖X (n + 1) t ω - X n t ω‖ ≤ U n ω) ∧
      ∀ n, (∫ ω, U n ω ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ n
 := by
  have hbase : ∀ t, t ≤ T → (∫ ω, (X 1 t ω - X 0 t ω) ^ 2 ∂P) ≤ A := by
    intro t ht
    apply le_trans (b := ∫ ω, U0 ω ^ 2 ∂P) ?_ hU0e
    apply integral_mono_ae ((hX2 1 t).sub (hX2 0 t)).integrable_sq hU02.integrable_sq
    filter_upwards [hU0] with ω hω
    have h := pow_le_pow_left₀ (norm_nonneg _) (hω t ht) 2
    simpa [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using h
  have hgeo := reflected_picard_geometric_difference_bound hB ℱ hBa hind
    b σ Lb Lσ Cb Cσ hbL hσL hb hσ ξ X D I hnext hXa hXc hX2 hwall hD hI hIm hIc hI2
    T A hA hbase hsmall
  have hstep (n : ℕ) : ∃ V : Ω → ℝ, MemLp V 2 P ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖X (n + 2) t ω - X (n + 1) t ω‖ ≤ V ω) ∧
      (∫ ω, V ω ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ (n + 1) := by
    have hDa : StronglyAdapted ℱ (additiveReflectedPath (D (n + 1))) := by
      rw [← hnext]
      exact hXa _
    have hEa : StronglyAdapted ℱ (additiveReflectedPath (D n)) := by
      rw [← hnext]
      exact hXa _
    obtain ⟨V, hV2, hVbound, hVe⟩ := reflected_picard_successor_uniform_l2_bound
      hB ℱ hBa hind b σ Lb Lσ Cb Cσ hbL hσL hb hσ (X (n + 1)) (X n)
      (hXa _) (hXa _) (hXc _) (hXc _) (hX2 _) (hX2 _)
      T (A * (1 / 4 : ℝ) ^ n) (hgeo n) ξ (D (n + 1)) (D n) (I (n + 1)) (I n)
      (hwall n) (hD.mono fun _ h => h (n + 1)) (hD.mono fun _ h => h n)
      (hI (n + 1)) (hI n) hDa hEa (hIm _) (hIm _) (hIc _) (hIc _) (hI2 _) (hI2 _)
    refine ⟨V, hV2, ?_, ?_⟩
    · filter_upwards [hVbound] with ω hω t ht
      have h := hω.2 t ht
      rw [← hnext (n + 1), ← hnext n] at h
      exact h
    · calc
        _ ≤ (8 * (Lb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 32 * (Lσ : ℝ) ^ 2 * T) *
            (A * (1 / 4 : ℝ) ^ n) := hVe
        _ ≤ (1 / 4 : ℝ) * (A * (1 / 4 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right hsmall (mul_nonneg hA (by positivity))
        _ = _ := by rw [pow_succ]; ring
  choose V hV2 hVbound hVe using hstep
  let U : ℕ → Ω → ℝ := fun n => Nat.casesOn n U0 V
  refine ⟨U, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact hU02
    | succ n => exact hV2 n
  · apply ae_all_iff.mpr
    intro n
    cases n with
    | zero => exact hU0
    | succ n => exact hVbound n
  · intro n
    cases n with
    | zero => simpa [U] using hU0e
    | succ n => exact hVe n

end InterlacingDiffusions.Stochastic
