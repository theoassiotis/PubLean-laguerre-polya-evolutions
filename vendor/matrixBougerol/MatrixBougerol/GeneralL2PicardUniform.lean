module

public import MatrixBougerol.GeneralL2PicardSequence
public import LaguerreEvolution.Internal.VectorPicardGlobalLimit
public import MatrixBougerol.L2MartingaleLimit

/-! Actual time-uniform Picard increment control with nonzero drift and
unbounded globally Lipschitz coefficients. The inputs are genuine integral
classes and produced state-energy bounds, not supplied path convergence. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal MatrixBougerol.L2PicardContraction
open MatrixBougerol.L2PicardMomentProfile MatrixBougerol.L2FiniteDriverPicardStep

namespace MatrixBougerol.GeneralL2PicardUniform

theorem unbounded_lipschitz_drift_variation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L : ℝ≥0)
    (hf : LipschitzWith L f) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX2 : ∀ i t, MemLp (fun ω => X t ω i) 2 P)
    (hY2 : ∀ i t, MemLp (fun ω => Y t ω i) 2 P)
    (R : ℝ) (T : ℝ≥0)
    (hR : ∀ i s, s ≤ T → (∫ ω, (X s ω i - Y s ω i) ^ 2 ∂P) ≤ R) :
    let V := adaptedTimePrimitive (fun t ω => ‖f (X t ω) - f (Y t ω)‖) T
    MemLp V 2 P ∧ (∫ ω, V ω ^ 2 ∂P) ≤ (L : ℝ) ^ 2 * n * R * (T : ℝ) ^ 2 ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T,
        ‖∫ r in Ioc (0 : ℝ) (t : ℝ), f (X r.toNNReal ω) - f (Y r.toNNReal ω)‖ ≤ V ω := by
  dsimp only
  let D := fun t ω => f (X t ω) - f (Y t ω)
  let N := fun t ω => ‖D t ω‖
  have hDa : StronglyAdapted ℱ D := fun t =>
    (hf.continuous.comp_stronglyMeasurable (hXa t)).sub
      (hf.continuous.comp_stronglyMeasurable (hYa t))
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
    filter_upwards [hXc, hYc] with ω hx hy
    exact (hf.continuous.comp hx).sub (hf.continuous.comp hy)
  have hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω) := hDc.mono fun _ h => h.norm
  obtain ⟨hDp, hDe⟩ := unbounded_lipschitz_profile_energy ℱ n f L hf X Y
    hXa hYa hXc hYc hX2 hY2 (fun _ => R) continuous_const T hR
  have hNval : horizonIntegrand N T = fun z => ‖horizonIntegrand D T z‖ := by
    funext z
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) (T : ℝ) <;>
      simp [horizonIntegrand, itoTimeWindow, hz, N]
  have hNp : MemLp (horizonIntegrand N T) 2 (volume.prod P) := by
    rw [hNval]
    exact hDp.norm
  obtain ⟨hV2, hVe⟩ := adaptedTimePrimitive_memLp_of_horizon_memLp ℱ N
    (fun t => (hDa t).norm) hNc T hNp
  have hNe : (∫ z, horizonIntegrand N T z ^ 2 ∂volume.prod P) =
      ∫ z, horizonIntegrand D T z ^ 2 ∂volume.prod P := by
    simp only [hNval, Real.norm_eq_abs, sq_abs]
  have hvol : (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).real univ = T := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal T.coe_nonneg]
  have hDe' : (∫ z, horizonIntegrand D T z ^ 2 ∂volume.prod P) ≤
      (L : ℝ) ^ 2 * n * R * T := by
    simpa only [integral_const, hvol, smul_eq_mul, mul_comm R (T : ℝ), mul_assoc] using hDe
  refine ⟨hV2, ?_, ?_⟩
  · rw [hNe] at hVe
    exact hVe.trans (by nlinarith only [mul_le_mul_of_nonneg_left hDe' T.coe_nonneg])
  · filter_upwards [hDc] with ω hc t ht
    rw [adaptedTimePrimitive_eq_integral N ω hc.norm T]
    apply (norm_integral_le_integral_norm _).trans
    apply setIntegral_mono_set
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((hc.norm.comp continuous_real_toNNReal).intervalIntegrable 0 T)
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · exact Eventually.of_forall fun r hr => ⟨hr.1, hr.2.trans (show (t : ℝ) ≤ T from ht)⟩

theorem general_picard_coordinate_uniform_increments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsPreBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → ℝ) (σ : (Fin n → ℝ) → Fin m → ℝ) (Lb Lσ : ℝ≥0)
    (hb : LipschitzWith Lb b) (hσ : ∀ u, LipschitzWith Lσ (fun z => σ z u))
    (i : Fin n) (ξ : Ω → ℝ) (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (I : ℕ → Fin m → ℝ≥0 → Ω → ℝ)
    (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX2 : ∀ k j t, MemLp (fun ω => X k t ω j) 2 P)
    (hIm : ∀ k u, Martingale (I k u) ℱ P)
    (hIc : ∀ k u, ∀ᵐ ω ∂P, Continuous (fun t => I k u t ω))
    (hI2 : ∀ k u t, MemLp (I k u t) 2 P)
    (hIt : ∀ k u t, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun s ω => σ (X k s ω) u) t ∧
        I k u t =ᵐ[P] itoTerminalIsometry (hB u) ℱ (hBa u) (hind u) H)
    (hrec : ∀ᵐ ω ∂P, ∀ k t, X (k + 1) t ω i = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X k r.toNNReal ω)) + ∑ u, I k u t ω)
    (T : ℝ≥0) (A : ℝ) (hA : 0 ≤ A)
    (hgeo : ∀ k j t, t ≤ T →
      (∫ ω, (X (k + 1) t ω j - X k t ω j) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ T,
      ‖X (k + 2) t ω i - X (k + 1) t ω i‖ ≤ 2 * (3 / 4 : ℝ) ^ k := by
  let N := fun k t ω => ∑ u, I k u t ω
  have hNm k : Martingale (N k) ℱ P := by
    have hs (S : Finset (Fin m)) : Martingale (fun t ω => ∑ u ∈ S, I k u t ω) ℱ P := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using martingale_const ℱ P (0 : ℝ)
      | @insert u S hu ih =>
          have h := (hIm k u).add ih
          change Martingale (fun t ω => I k u t ω + ∑ v ∈ S, I k v t ω) ℱ P at h
          simpa only [Finset.sum_insert hu] using h
    exact hs Finset.univ
  have hNc k : ∀ᵐ ω ∂P, Continuous (fun t => N k t ω) := by
    filter_upwards [ae_all_iff.mpr (hIc k)] with ω hω
    exact continuous_finsetSum _ fun u _ => hω u
  have hN2 k t : MemLp (N k t) 2 P := memLp_finsetSum _ fun u _ => hI2 k u t
  let M := fun k t ω => N (k + 1) t ω - N k t ω
  have hMm k : Martingale (M k) ℱ P := (hNm (k + 1)).sub (hNm k)
  have hMc k : ∀ᵐ ω ∂P, Continuous (fun t => M k t ω) := by
    filter_upwards [hNc (k + 1), hNc k] with ω h₁ h₀
    exact h₁.sub h₀
  have hM2 k t : MemLp (M k t) 2 P := (hN2 (k + 1) t).sub (hN2 k t)
  have hMe k t (ht : t ≤ T) : (∫ ω, M k t ω ^ 2 ∂P) ≤
      (2 * n * (m : ℝ) ^ 2 * (Lσ : ℝ) ^ 2 * A * T) * (1 / 4 : ℝ) ^ k := by
    choose H hH hIH using fun u => hIt (k + 1) u t
    choose G hG hIG using fun u => hIt k u t
    have he := finite_driver_successor_profile_bound n m B hB ℱ hBa hind
      (fun _ => 0) σ 0 Lσ (LipschitzWith.const 0) hσ
      (X (k + 1)) (X k) (hXa _) (hXa _) (hXc _) (hXc _) (hX2 _) (hX2 _)
      (fun _ => A * (1 / 4 : ℝ) ^ k) continuous_const t
      (fun j s hs => hgeo k j s (hs.trans ht))
      (fun _ => 0) (N (k + 1) t) (N k t) (hN2 _ t) (hN2 _ t)
      (fun u => I (k + 1) u t) (fun u => I k u t) H G hH hG hIH hIG
      (Eventually.of_forall fun _ => by simp only [integral_zero, zero_add, N])
      (Eventually.of_forall fun _ => by simp only [integral_zero, zero_add, N])
    have hvol : (volume.restrict (Ioc (0 : ℝ) (t : ℝ))).real univ = t := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal t.coe_nonneg]
    simp only [NNReal.coe_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
      zero_add, integral_const, hvol, smul_eq_mul] at he
    have hb' := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ T from ht)
      (by positivity : 0 ≤ 2 * n * (m : ℝ) ^ 2 * (Lσ : ℝ) ^ 2 * A * (1 / 4 : ℝ) ^ k)
    exact he.trans (by nlinarith only [hb'])
  have hMsmall := ae_eventually_martingale_small_on_horizon ℱ M hMm hMc hM2 T
    (2 * n * (m : ℝ) ^ 2 * (Lσ : ℝ) ^ 2 * A * T) (by positivity) hMe
  let V := fun k => adaptedTimePrimitive
    (fun t ω => ‖b (X (k + 1) t ω) - b (X k t ω)‖) T
  have hV k := unbounded_lipschitz_drift_variation ℱ n b Lb hb (X (k + 1)) (X k)
    (hXa _) (hXa _) (hXc _) (hXc _) (hX2 _) (hX2 _)
    (A * (1 / 4 : ℝ) ^ k) T (hgeo k)
  have hVsmall := ae_eventually_norm_small_of_geometric_energy V (fun k => (hV k).1)
    ((Lb : ℝ) ^ 2 * n * A * (T : ℝ) ^ 2) (by positivity) (fun k => by
      calc
        _ ≤ (Lb : ℝ) ^ 2 * n * (A * (1 / 4 : ℝ) ^ k) * (T : ℝ) ^ 2 := (hV k).2.1
        _ = _ := by ring)
  filter_upwards [hMsmall, hVsmall, hrec, ae_all_iff.mpr hXc,
    ae_all_iff.mpr (fun k => (hV k).2.2)] with ω hm hv hr hc hp
  filter_upwards [hm, hv] with k hmk hvk t ht
  have hi j : IntegrableOn (fun r : ℝ => b (X j r.toNNReal ω)) (Ioc (0 : ℝ) (t : ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
      (((hb.continuous.comp (hc j)).comp continuous_real_toNNReal).intervalIntegrable 0 t)
  have he : X (k + 2) t ω i - X (k + 1) t ω i =
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X (k + 1) r.toNNReal ω) - b (X k r.toNNReal ω)) + M k t ω := by
    rw [integral_sub (hi (k + 1)) (hi k)]
    dsimp only [M, N]
    linarith only [hr (k + 1) t, hr k t]
  rw [he]
  apply (norm_add_le _ _).trans
  have hp' := hp k t ht
  have hvl : V k ω ≤ ‖V k ω‖ := le_abs_self _
  exact (add_le_add (hp'.trans hvl) (hmk t ht)).trans (by linarith only [hvk.le])

end MatrixBougerol.GeneralL2PicardUniform
