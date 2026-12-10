module

public import LaguerreEvolution.Internal.CoupledLocalSDEMomentBound
public import LaguerreEvolution.Internal.BoundedLipschitzVectorGlobalSDE
import Mathlib.Tactic

/-! Actual same-driver coupled vector arbitrary-horizon pathwise uniqueness, with moment
caps and all-coordinate contraction produced from the actual solution classes. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma bounded_lipschitz_vector_finite_horizon_pathwise_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (d : ℕ) (B : Fin d → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsPreBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (b σ : (Fin d → ℝ) → Fin d → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hb : ∀ i, LipschitzWith Lb (fun z => b z i)) (hσ : ∀ i, LipschitzWith Lσ (fun z => σ z i))
    (hbb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ)) (hσb : ∀ z i, ‖σ z i‖ ≤ (Cσ : ℝ))
    (X Y : ℝ≥0 → Ω → Fin d → ℝ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX2 : ∀ i t, MemLp (fun ω => X t ω i) 2 P) (hY2 : ∀ i t, MemLp (fun ω => Y t ω i) 2 P)
    (T : ℝ≥0)
    (hXI : ∀ i S, S ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X t ω) i) S ∧
        (fun ω => X S ω i - X 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (X r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i) ℱ (hBa i) (hind i) H)
    (hYI : ∀ i S, S ≤ T → ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) i) S ∧
        (fun ω => Y S ω i - Y 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i) ℱ (hBa i) (hind i) H)
    (h0 : X 0 =ᵐ[P] Y 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = Y t ω := by
  let A := 4 * (2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hcapX (i s) (hs : s ≤ T) : (∫ ω, (X s ω i - X 0 ω i) ^ 2 ∂P) ≤
      2 * (Cb : ℝ) ^ 2 * (s : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * s := by
    obtain ⟨H, hH, hI⟩ := hXI i s hs
    exact bounded_coupled_local_sde_centered_cap (hB i) ℱ (hBa i) (hind i) d
      (fun z => b z i) (fun z => σ z i) (hb i).continuous Cb Cσ (fun z => hbb z i) (fun z => hσb z i)
      i X hXa hXc hX2 s H hH hI
  have hcapY (i s) (hs : s ≤ T) : (∫ ω, (Y s ω i - Y 0 ω i) ^ 2 ∂P) ≤
      2 * (Cb : ℝ) ^ 2 * (s : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * s := by
    obtain ⟨H, hH, hI⟩ := hYI i s hs
    exact bounded_coupled_local_sde_centered_cap (hB i) ℱ (hBa i) (hind i) d
      (fun z => b z i) (fun z => σ z i) (hb i).continuous Cb Cσ (fun z => hbb z i) (fun z => hσb z i)
      i Y hYa hYc hY2 s H hH hI
  have hbase (i s) (hs : s ≤ T) : (∫ ω, (X s ω i - Y s ω i) ^ 2 ∂P) ≤ A := by
    have hiX : Integrable (fun ω => (X s ω i - X 0 ω i) ^ 2) P := ((hX2 i s).sub (hX2 i 0)).integrable_sq
    have hiY : Integrable (fun ω => (Y s ω i - Y 0 ω i) ^ 2) P := ((hY2 i s).sub (hY2 i 0)).integrable_sq
    have hp : ∀ᵐ ω ∂P, (X s ω i - Y s ω i) ^ 2 ≤
        2 * (X s ω i - X 0 ω i) ^ 2 + 2 * (Y s ω i - Y 0 ω i) ^ 2 := by
      filter_upwards [h0] with ω hω
      rw [congrFun hω i]
      nlinarith only [sq_nonneg ((X s ω i - Y 0 ω i) + (Y s ω i - Y 0 ω i))]
    calc
      _ ≤ ∫ ω, 2 * (X s ω i - X 0 ω i) ^ 2 + 2 * (Y s ω i - Y 0 ω i) ^ 2 ∂P :=
        integral_mono_ae ((hX2 i s).sub (hY2 i s)).integrable_sq
          ((hiX.const_mul 2).add (hiY.const_mul 2)) hp
      _ = 2 * (∫ ω, (X s ω i - X 0 ω i) ^ 2 ∂P) + 2 * (∫ ω, (Y s ω i - Y 0 ω i) ^ 2 ∂P) := by
        rw [integral_add (hiX.const_mul 2) (hiY.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ 4 * (2 * (Cb : ℝ) ^ 2 * (s : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * s) := by
        linarith only [hcapX i s hs, hcapY i s hs]
      _ ≤ A := by dsimp only [A]; gcongr
  let ρ := picardExponentialRate d Lb Lσ T
  have hρ : 0 < ρ := picardExponentialRate_pos d Lb Lσ T
  have hgeo : ∀ k i t, t ≤ T → (∫ ω, (X t ω i - Y t ω i) ^ 2 ∂P) ≤ A * Real.exp (ρ * t) * (1 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro i t ht
      simp only [pow_zero, mul_one]
      calc
        _ ≤ A := hbase i t ht
        _ ≤ A * Real.exp (ρ * t) := by
          have he : 1 ≤ Real.exp (ρ * t) := Real.one_le_exp_iff.mpr (by positivity)
          nlinarith only [hA, he]
    | succ k ih =>
      intro i t ht
      obtain ⟨H, hH, hIH⟩ := hXI i t ht
      obtain ⟨G, hG, hIG⟩ := hYI i t ht
      let M := fun ω => X t ω i - X 0 ω i - ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω) i
      let N := fun ω => Y t ω i - Y 0 ω i - ∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω) i
      have hU : (fun ω => X t ω i) =ᵐ[P] (fun ω => X 0 ω i +
          (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω) i) + M ω) :=
        Eventually.of_forall fun _ => by dsimp only [M]; ring
      have hV : (fun ω => Y t ω i) =ᵐ[P] (fun ω => X 0 ω i +
          (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω) i) + N ω) := by
        filter_upwards [h0] with ω hω
        dsimp only [N]
        rw [congrFun hω i]
        ring
      have hc := coupled_picard_successor_profile_bound (hB i) ℱ (hBa i) (hind i) d
        (fun z => b z i) (fun z => σ z i) Lb Lσ Cb Cσ (hb i) (hσ i) (fun z => hbb z i) (fun z => hσb z i)
        X Y hXa hYa hXc hYc hX2 hY2 (fun s => A * Real.exp (ρ * s) * (1 / 4 : ℝ) ^ k)
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul NNReal.continuous_coe))).mul continuous_const) t
        (fun j s hs => ih j s (hs.trans ht)) (fun ω => X 0 ω i) (fun ω => X t ω i) (fun ω => Y t ω i)
        M N (hX2 i t) (hY2 i t) H G hH hG hIH hIG hU hV
      exact hc.trans (picard_exponential_profile_step d Lb Lσ T A hA k t ht)
  have hfixed (i t) (ht : t ≤ T) : (fun ω => X t ω i) =ᵐ[P] (fun ω => Y t ω i) := by
    have hz : (∫ ω, (X t ω i - Y t ω i) ^ 2 ∂P) = 0 := by
      apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
      have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (A * Real.exp (ρ * t))
      rw [mul_zero] at hl
      exact ge_of_tendsto' hl (fun k => hgeo k i t ht)
    have he := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X t ω i - Y t ω i))
      ((hX2 i t).sub (hY2 i t)).integrable_sq).mp hz
    filter_upwards [he] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hci (i) := continuous_process_indistinguishable (fun t ω => X (min t T) ω i)
    (fun t ω => Y (min t T) ω i)
    (hXc.mono fun _ h => ((continuous_apply i).comp h).comp (continuous_id.min continuous_const))
    (hYc.mono fun _ h => ((continuous_apply i).comp h).comp (continuous_id.min continuous_const))
    (fun t => hfixed i (min t T) (min_le_right _ _))
  filter_upwards [ae_all_iff.mpr hci] with ω hω t ht
  funext i
  simpa only [min_eq_left ht] using hω i t

set_option backward.isDefEq.respectTransparency false in
lemma bounded_lipschitz_vector_global_pathwise_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (d : ℕ) (B : Fin d → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsPreBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (b σ : (Fin d → ℝ) → Fin d → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hb : ∀ i, LipschitzWith Lb (fun z => b z i)) (hσ : ∀ i, LipschitzWith Lσ (fun z => σ z i))
    (hbb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ)) (hσb : ∀ z i, ‖σ z i‖ ≤ (Cσ : ℝ))
    (X Y : ℝ≥0 → Ω → Fin d → ℝ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX2 : ∀ i t, MemLp (fun ω => X t ω i) 2 P) (hY2 : ∀ i t, MemLp (fun ω => Y t ω i) 2 P)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X t ω) i) S ∧
        (fun ω => X S ω i - X 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (X r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i) ℱ (hBa i) (hind i) H)
    (hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) i) S ∧
        (fun ω => Y S ω i - Y 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i) ℱ (hBa i) (hind i) H)
    (h0 : X 0 =ᵐ[P] Y 0) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  have hloc (m : ℕ) := bounded_lipschitz_vector_finite_horizon_pathwise_unique
    d B hB ℱ hBa hind b σ Lb Lσ Cb Cσ hb hσ hbb hσb X Y hXa hYa hXc hYc hX2 hY2
    (m : ℝ≥0) (fun i S _ => hXI i S) (fun i S _ => hYI i S) h0
  filter_upwards [ae_all_iff.mpr hloc] with ω hω t
  obtain ⟨m, hm⟩ := exists_nat_gt t
  exact hω m t (le_of_lt hm)

end LaguerreGeneral.Internal
