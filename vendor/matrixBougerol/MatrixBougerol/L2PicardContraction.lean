module

public import MatrixBougerol.L2PicardMomentProfile
public import LaguerreEvolution.Internal.ItoCutoffEnergy
import Mathlib.Tactic

/-! # Actual finite-driver Picard difference energies without amplitude bounds -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal MatrixBougerol.L2FiniteDriverPicardStep
open MatrixBougerol.L2PicardMomentProfile

namespace MatrixBougerol.L2PicardContraction

theorem unbounded_lipschitz_profile_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L : ℝ≥0)
    (hf : LipschitzWith L f) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX2 : ∀ i t, MemLp (fun ω => X t ω i) 2 P)
    (hY2 : ∀ i t, MemLp (fun ω => Y t ω i) 2 P)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (T : ℝ≥0)
    (hR : ∀ i s, s ≤ T → (∫ ω, (X s ω i - Y s ω i) ^ 2 ∂P) ≤ w s) :
    MemLp (horizonIntegrand (fun t ω => f (X t ω) - f (Y t ω)) T) 2 (volume.prod P) ∧
      (∫ z, horizonIntegrand (fun t ω => f (X t ω) - f (Y t ω)) T z ^ 2 ∂volume.prod P) ≤
        (L : ℝ) ^ 2 * (n : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal := by
  let D := fun t ω => f (X t ω) - f (Y t ω)
  have hDa : StronglyAdapted ℱ D := fun t =>
    (hf.continuous.comp_stronglyMeasurable (hXa t)).sub
      (hf.continuous.comp_stronglyMeasurable (hYa t))
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
    filter_upwards [hXc, hYc] with ω hx hy
    exact (hf.continuous.comp hx).sub (hf.continuous.comp hy)
  have hD2 (t) : MemLp (D t) 2 P :=
    (lipschitz_vector_input_mean_square_le n f L hf (X t) (Y t)
      (fun i => hX2 i t) (fun i => hY2 i t)).1
  have hcap (s) (hs : s ≤ T) : (∫ ω, D s ω ^ 2 ∂P) ≤ (L : ℝ) ^ 2 * n * w s := by
    have hh := (lipschitz_vector_input_mean_square_le n f L hf (X s) (Y s)
      (fun i => hX2 i s) (fun i => hY2 i s)).2
    have hsum : (∑ i : Fin n, ∫ ω, (X s ω i - Y s ω i) ^ 2 ∂P) ≤ (n : ℝ) * w s := by
      simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hR i s hs)
    exact hh.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum (sq_nonneg (L : ℝ)))
  obtain ⟨hprod, he⟩ := horizon_memLp_and_profile_energy ℱ D hDa hDc hD2
    (fun s => (L : ℝ) ^ 2 * n * w s) (continuous_const.mul hw) T hcap
  exact ⟨hprod, by simpa only [integral_const_mul] using he⟩

theorem unbounded_lipschitz_profile_drift_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L : ℝ≥0)
    (hf : LipschitzWith L f) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX2 : ∀ i t, MemLp (fun ω => X t ω i) 2 P)
    (hY2 : ∀ i t, MemLp (fun ω => Y t ω i) 2 P)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (T : ℝ≥0)
    (hR : ∀ i s, s ≤ T → (∫ ω, (X s ω i - Y s ω i) ^ 2 ∂P) ≤ w s) :
    MemLp (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), f (X r.toNNReal ω) - f (Y r.toNNReal ω)) 2 P ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), f (X r.toNNReal ω) - f (Y r.toNNReal ω)) ^ 2 ∂P) ≤
        (L : ℝ) ^ 2 * n * T * ∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal := by
  let D := fun t ω => f (X t ω) - f (Y t ω)
  have hDa : StronglyAdapted ℱ D := fun t =>
    (hf.continuous.comp_stronglyMeasurable (hXa t)).sub (hf.continuous.comp_stronglyMeasurable (hYa t))
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
    filter_upwards [hXc, hYc] with ω hx hy
    exact (hf.continuous.comp hx).sub (hf.continuous.comp hy)
  obtain ⟨hprod, he⟩ := unbounded_lipschitz_profile_energy ℱ n f L hf X Y
    hXa hYa hXc hYc hX2 hY2 w hw T hR
  obtain ⟨hA2, hAe⟩ := adaptedTimePrimitive_memLp_of_horizon_memLp ℱ D hDa hDc T hprod
  have hAI : adaptedTimePrimitive D T =ᵐ[P]
      (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), D r.toNNReal ω) :=
    (adaptedTimePrimitive_spec P D hDc).1.mono fun _ h => h T
  refine ⟨hA2.ae_eq hAI, ?_⟩
  calc
    _ = ∫ ω, adaptedTimePrimitive D T ω ^ 2 ∂P :=
      integral_congr_ae (hAI.symm.mono fun _ h => congrArg (fun x : ℝ => x ^ 2) h)
    _ ≤ (T : ℝ) * ∫ z, horizonIntegrand D T z ^ 2 ∂volume.prod P := hAe
    _ ≤ (T : ℝ) * ((L : ℝ) ^ 2 * n * ∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal) :=
      mul_le_mul_of_nonneg_left he T.coe_nonneg
    _ = _ := by ring

theorem finite_driver_successor_profile_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsPreBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → ℝ) (σ : (Fin n → ℝ) → Fin m → ℝ) (Lb Lσ : ℝ≥0)
    (hb : LipschitzWith Lb b) (hσ : ∀ a, LipschitzWith Lσ (fun z => σ z a))
    (X Y : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX2 : ∀ i t, MemLp (fun ω => X t ω i) 2 P) (hY2 : ∀ i t, MemLp (fun ω => Y t ω i) 2 P)
    (w : ℝ≥0 → ℝ) (hw : Continuous w) (T : ℝ≥0)
    (hR : ∀ i s, s ≤ T → (∫ ω, (X s ω i - Y s ω i) ^ 2 ∂P) ≤ w s)
    (ξ U V : Ω → ℝ) (hU2 : MemLp U 2 P) (hV2 : MemLp V 2 P)
    (I J : Fin m → Ω → ℝ) (H G : Fin m → predictableL2Closure ℱ P)
    (hH : ∀ a, ((H a).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X t ω) a) T)
    (hG : ∀ a, ((G a).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) a) T)
    (hI : ∀ a, I a =ᵐ[P] itoTerminalIsometry (hB a) ℱ (hBa a) (hind a) (H a))
    (hJ : ∀ a, J a =ᵐ[P] itoTerminalIsometry (hB a) ℱ (hBa a) (hind a) (G a))
    (hU : U =ᵐ[P] fun ω => ξ ω + (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω)) + ∑ a, I a ω)
    (hV : V =ᵐ[P] fun ω => ξ ω + (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω)) + ∑ a, J a ω) :
    (∫ ω, (U ω - V ω) ^ 2 ∂P) ≤
      2 * n * ((T : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) ^ 2 * (Lσ : ℝ) ^ 2) *
        ∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal := by
  let A := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) - b (Y r.toNNReal ω)
  obtain ⟨hA2, hAe⟩ := unbounded_lipschitz_profile_drift_energy ℱ n b Lb hb X Y hXa hYa hXc hYc hX2 hY2 w hw T hR
  change MemLp A 2 P at hA2
  have hD2 (a) : MemLp (fun ω => I a ω - J a ω) 2 P :=
    ((Lp.memLp _).ae_eq (hI a).symm).sub ((Lp.memLp _).ae_eq (hJ a).symm)
  have hDe (a) : (∫ ω, (I a ω - J a ω) ^ 2 ∂P) ≤
      (Lσ : ℝ) ^ 2 * n * ∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal := by
    rw [ito_terminal_difference_energy_time (hB a) ℱ (hBa a) (hind a) _ _ T (H a) (G a) (hH a) (hG a) (I a) (J a) (hI a) (hJ a)]
    obtain ⟨hprod, he⟩ := unbounded_lipschitz_profile_energy ℱ n (fun z => σ z a) Lσ (hσ a)
      X Y hXa hYa hXc hYc hX2 hY2 w hw T hR
    rw [← horizon_energy_eq_timeIntegral _ T hprod]
    exact he
  have hS2 : MemLp (fun ω => ∑ a, (I a ω - J a ω)) 2 P := memLp_finsetSum _ fun a _ => hD2 a
  have hSe : (∫ ω, (∑ a, (I a ω - J a ω)) ^ 2 ∂P) ≤
      (m : ℝ) ^ 2 * (Lσ : ℝ) ^ 2 * n * ∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal := by
    calc
      _ ≤ ∫ ω, (m : ℝ) * ∑ a, (I a ω - J a ω) ^ 2 ∂P := by
        apply integral_mono hS2.integrable_sq ((integrable_finsetSum _ fun a _ => (hD2 a).integrable_sq).const_mul _)
        intro ω
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun _ => (1 : ℝ)) (fun a => I a ω - J a ω)
      _ = (m : ℝ) * ∑ a, ∫ ω, (I a ω - J a ω) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum _ (fun a _ => (hD2 a).integrable_sq)]
      _ ≤ (m : ℝ) * ∑ _a : Fin m, (Lσ : ℝ) ^ 2 * n * ∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hDe a) (Nat.cast_nonneg _)
      _ = _ := by simp; ring
  have heq : ∀ᵐ ω ∂P, U ω - V ω = A ω + ∑ a, (I a ω - J a ω) := by
    filter_upwards [hU, hV, hXc, hYc] with ω hu hv hx hy
    have hiX : IntegrableOn (fun r : ℝ => b (X r.toNNReal ω)) (Ioc (0 : ℝ) (T : ℝ)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((hb.continuous.comp hx).comp continuous_real_toNNReal).intervalIntegrable 0 T)
    have hiY : IntegrableOn (fun r : ℝ => b (Y r.toNNReal ω)) (Ioc (0 : ℝ) (T : ℝ)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((hb.continuous.comp hy).comp continuous_real_toNNReal).intervalIntegrable 0 T)
    dsimp only [A]
    rw [integral_sub hiX hiY, Finset.sum_sub_distrib]
    linarith only [hu, hv]
  calc
    _ ≤ ∫ ω, 2 * A ω ^ 2 + 2 * (∑ a, (I a ω - J a ω)) ^ 2 ∂P := by
      apply integral_mono_ae (hU2.sub hV2).integrable_sq
        ((hA2.integrable_sq.const_mul 2).add (hS2.integrable_sq.const_mul 2))
      filter_upwards [heq] with ω hω
      change (U ω - V ω) ^ 2 ≤ 2 * A ω ^ 2 + 2 * (∑ a, (I a ω - J a ω)) ^ 2
      rw [hω]
      nlinarith only [sq_nonneg (A ω - ∑ a, (I a ω - J a ω))]
    _ = 2 * (∫ ω, A ω ^ 2 ∂P) + 2 * (∫ ω, (∑ a, (I a ω - J a ω)) ^ 2 ∂P) := by
      rw [integral_add (hA2.integrable_sq.const_mul 2) (hS2.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * ((Lb : ℝ) ^ 2 * n * T * ∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal) +
        2 * ((m : ℝ) ^ 2 * (Lσ : ℝ) ^ 2 * n * ∫ r in Ioc (0 : ℝ) (T : ℝ), w r.toNNReal) := by
      linarith only [hAe, hSe]
    _ = _ := by ring

end MatrixBougerol.L2PicardContraction
