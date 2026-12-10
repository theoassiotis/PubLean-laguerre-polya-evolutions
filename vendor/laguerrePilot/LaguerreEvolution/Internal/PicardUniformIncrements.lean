module

public import LaguerreEvolution.Internal.PicardDriftVariation
public import LaguerreEvolution.Internal.GeometricMartingaleControl
import Mathlib.Tactic

/-! Actual same-driver Picard recursion produces common-event time-uniform
summable increment bounds, from the previously proved geometric energies. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma picard_ae_eventually_uniform_increments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0) (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (X I : ℕ → ℝ≥0 → Ω → ℝ)
    (hXa : ∀ n, StronglyAdapted ℱ (X n))
    (hXc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => X n t ω))
    (hX2 : ∀ n t, MemLp (X n t) 2 P)
    (hIm : ∀ n, Martingale (I n) ℱ P)
    (hIc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => I n t ω))
    (hI2 : ∀ n t, MemLp (I n t) 2 P)
    (hIt : ∀ n t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun s ω => σ (X n s ω)) t ∧
        I n t =ᵐ[P] itoTerminalIsometry hB ℱ hBa hind H)
    (hrec : ∀ᵐ ω ∂P, ∀ n t, X (n + 1) t ω = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X n r.toNNReal ω)) + I n t ω)
    (T : ℝ≥0) (A : ℝ) (hA : 0 ≤ A)
    (hgeo : ∀ n t, t ≤ T → (∫ ω, (X (n + 1) t ω - X n t ω) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t ≤ T,
      ‖X (n + 2) t ω - X (n + 1) t ω‖ ≤ 2 * (3 / 4 : ℝ) ^ n := by
  let M := fun n t ω => I (n + 1) t ω - I n t ω
  have hMm (n) : Martingale (M n) ℱ P := (hIm (n + 1)).sub (hIm n)
  have hMc (n) : ∀ᵐ ω ∂P, Continuous (fun t => M n t ω) := by
    filter_upwards [hIc (n + 1), hIc n] with ω h₁ h₀
    exact h₁.sub h₀
  have hM2 (n t) : MemLp (M n t) 2 P := (hI2 (n + 1) t).sub (hI2 n t)
  have hMe (n t) (ht : t ≤ T) : (∫ ω, M n t ω ^ 2 ∂P) ≤
      ((Lσ : ℝ) ^ 2 * A * T) * (1 / 4 : ℝ) ^ n := by
    obtain ⟨H, hH, hHI⟩ := hIt (n + 1) t
    obtain ⟨G, hG, hGI⟩ := hIt n t
    rw [ito_terminal_difference_energy_time hB ℱ hBa hind _ _ t H G hH hG _ _ hHI hGI]
    have he := (bounded_lipschitz_coefficient_time_energy ℱ σ Lσ Cσ hσL hσ (X (n + 1)) (X n)
      (hXa _) (hXa _) (hXc _) (hXc _) (hX2 _) (hX2 _) (A * (1 / 4 : ℝ) ^ n) t
      (fun s hs => hgeo n s (hs.trans ht))).2.2
    calc
      _ ≤ (Lσ : ℝ) ^ 2 * (A * (1 / 4 : ℝ) ^ n) * t := he
      _ ≤ (Lσ : ℝ) ^ 2 * (A * (1 / 4 : ℝ) ^ n) * T :=
        mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (by positivity)
      _ = _ := by ring
  have hMsmall := ae_eventually_martingale_small_on_horizon ℱ M hMm hMc hM2 T
    ((Lσ : ℝ) ^ 2 * A * T) (by positivity) hMe
  let V := fun n => adaptedTimePrimitive
    (fun t ω => ‖b (X (n + 1) t ω) - b (X n t ω)‖) T
  have hV (n) := bounded_lipschitz_drift_variation ℱ b Lb Cb hbL hb (X (n + 1)) (X n)
    (hXa _) (hXa _) (hXc _) (hXc _) (hX2 _) (hX2 _) (A * (1 / 4 : ℝ) ^ n) T (hgeo n)
  have hVsmall := ae_eventually_norm_small_of_geometric_energy V (fun n => (hV n).1)
    ((Lb : ℝ) ^ 2 * A * (T : ℝ) ^ 2) (by positivity) (fun n => by
      calc
        _ ≤ (Lb : ℝ) ^ 2 * (A * (1 / 4 : ℝ) ^ n) * (T : ℝ) ^ 2 := (hV n).2.1
        _ = _ := by ring)
  filter_upwards [hMsmall, hVsmall, hrec, ae_all_iff.mpr hXc,
    ae_all_iff.mpr (fun n => (hV n).2.2)] with ω hm hv hr hc hprefix
  filter_upwards [hm, hv] with n hmn hvn t ht
  have hi (k) : IntegrableOn (fun r : ℝ => b (X k r.toNNReal ω)) (Ioc (0 : ℝ) (t : ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
      (((hbL.continuous.comp (hc k)).comp continuous_real_toNNReal).intervalIntegrable 0 t)
  have heq : X (n + 2) t ω - X (n + 1) t ω =
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X (n + 1) r.toNNReal ω) - b (X n r.toNNReal ω)) + M n t ω := by
    rw [integral_sub (hi (n + 1)) (hi n)]
    dsimp only [M]
    linarith only [hr (n + 1) t, hr n t]
  rw [heq]
  apply (norm_add_le _ _).trans
  have hp := hprefix n t ht
  have hvle : V n ω ≤ ‖V n ω‖ := le_abs_self _
  calc
    _ ≤ ‖V n ω‖ + (3 / 4 : ℝ) ^ n := add_le_add (hp.trans hvle) (hmn t ht)
    _ ≤ 2 * (3 / 4 : ℝ) ^ n := by linarith only [hvn.le]

end LaguerreGeneral.Internal
