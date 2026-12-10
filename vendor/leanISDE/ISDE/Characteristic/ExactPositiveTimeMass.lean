import ISDE.Characteristic.ContinuousMartingaleMaximal
import ISDE.Characteristic.PositiveTimeMass
import ISDE.Characteristic.TraceStoppedResidualSums

/-! Equations (131)–(133) of arXiv:2408.00717v2 for each strict enhanced
start. The summed residuals converge on a common subsequence by the
square-tail bound and Doob's inequality. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace ISDE

open LaguerreGeneral.Internal

private theorem traceStoppedPrefix_secondMoment_tail {η : ℝ}
    {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    (hLocal : ∀ K, HasLocalResidualMartingales η K μ)
    (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t)))
    (R : ℝ) (T : Time) (hR : ∀ᵐ p ∂μ, (gamma (p 0) : ℝ) ≤ R) {i j : ℕ}
    (hij : i ≤ j) :
    (∫ p, (traceStoppedResidualSum η R T (range j) T p -
      traceStoppedResidualSum η R T (range i) T p)^2 ∂μ) ≤
        (T:ℝ) * (R^2/((i:ℝ)+1)) := by
  let J := range j \ range i
  have hJ (k : ℕ) (hk : k ∈ J) : i ≤ k :=
    not_lt.mp (fun h => (mem_sdiff.mp hk).2 (mem_range.mpr h))
  have h := (traceStoppedResidualSum_martingale hLocal hStrict R T hR J i hJ).2 T
  refine (integral_congr_ae ?_).trans_le h.2
  filter_upwards [ae_traceStoppedResidualSum_eq (η := η) hStrict R T (range j),
    ae_traceStoppedResidualSum_eq (η := η) hStrict R T (range i),
    ae_traceStoppedResidualSum_eq (η := η) hStrict R T J] with p hj hi ht
  rw [hj T, hi T, ht T]
  congr 1
  change (∑ k ∈ range j, _) - (∑ k ∈ range i, _) = ∑ k ∈ J, _
  have hSub : range i ⊆ range j := range_subset_range.mpr hij
  exact sub_eq_of_eq_add (Finset.sum_sdiff hSub).symm

/-- A single subsequence of the sums in (132) converges almost surely,
uniformly on every compact time interval. -/
theorem exists_ae_compactUniform_residualSums_of_isScalingLimit {η : ℝ} (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (a : OmegaPlus) (ha : IsStrict (particles a)) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ ∃ U : Time → Path OmegaPlus → ℝ,
      ∀ᵐ p ∂(pointLaw Q a).toMeasure, Continuous (fun t => U t p) ∧
        ∀ T, TendstoUniformlyOn (fun n t => finiteResidualSum η (range (K n)) t p)
          (fun t => U t p) atTop (Icc 0 T) := by
  let μ := (pointLaw Q a).toMeasure
  let T (m : ℕ) : Time := m
  let R (m : ℕ) : ℝ := (gamma a : ℝ) + (m:ℝ) + 1
  let M (m n : ℕ) := traceStoppedResidualSum η (R m) (T m) (range n)
  let X (n : ℕ) := finiteResidualSum η (range n)
  have hLocal (K : ℕ) := hasLocalResidualMartingales_of_isScalingLimit F Q hScale a ha K
  have hStrict := ae_strict_pointLaw_of_isScalingLimit F Q hScale a ha
  have hInit (m : ℕ) : ∀ᵐ p ∂μ, (gamma (p 0) : ℝ) ≤ R m := by
    filter_upwards [ae_pointLaw_initial Q a] with p hp
    rw [hp]
    dsimp [R]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hE (m n : ℕ) := traceStoppedResidualSum_martingale hLocal hStrict (R m) (T m)
    (hInit m) (range n) 0 (fun _ _ => Nat.zero_le _)
  have hM (m n : ℕ) : Martingale (M m n) pathFiltration μ := (hE m n).1
  have hEq (m n : ℕ) : ∀ᵐ p ∂μ, ∀ t, M m n t p =
      X n (min t (boundedClosedExitTime (traceExitSensor (R m)) (T m) p)) p :=
    ae_traceStoppedResidualSum_eq hStrict (R m) (T m) (range n)
  have hMc (m n : ℕ) : ∀ᵐ p ∂μ, Continuous (fun t => M m n t p) := by
    filter_upwards [hStrict,hEq m n] with p hp he
    simp only [he]
    exact (continuous_finiteResidualSum η (range n) p hp).comp (continuous_id.min continuous_const)
  have hLp (m n : ℕ) : MemLp (M m n (T m)) 2 μ :=
    (memLp_two_iff_integrable_sq ((hM m n).integrable (T m)).aestronglyMeasurable).mpr
      ((hE m n).2 (T m)).1
  apply exists_subsequence_compactUniform_of_localized_terminal_l2_cauchy pathFiltration T M X
    hM hMc hLp
  · intro m ε hε
    have hsmall : Tendsto (fun i : ℕ => (T m:ℝ) * ((R m)^2/((i:ℝ)+1))) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h' := tendsto_const_nhds.mul h (a := (T m:ℝ) * (R m)^2)
      simpa only [mul_zero, div_eq_mul_inv, one_mul, mul_assoc] using h'
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hsmall.eventually (Iio_mem_nhds hε))
    refine ⟨N, fun i j hi hj => ?_⟩
    rcases le_total i j with hij | hji
    · exact (traceStoppedPrefix_secondMoment_tail hLocal hStrict (R m) (T m) (hInit m) hij).trans
        (hN i hi).le
    · have he (p : Path OmegaPlus) : (M m j (T m) p - M m i (T m) p)^2 =
          (M m i (T m) p - M m j (T m) p)^2 := by ring
      rw [integral_congr_ae (Eventually.of_forall he)]
      exact (traceStoppedPrefix_secondMoment_tail hLocal hStrict (R m) (T m) (hInit m) hji).trans
        (hN j hj).le
  · have hAll : ∀ᵐ p ∂μ, ∀ m n t, M m n t p =
        X n (min t (boundedClosedExitTime (traceExitSensor (R m)) (T m) p)) p :=
      ae_all_iff.mpr (fun m => ae_all_iff.mpr (hEq m))
    have hRinf : Tendsto R atTop atTop :=
      tendsto_atTop_mono (fun m => by
        dsimp [R]
        linarith [(gamma a).coe_nonneg]) tendsto_natCast_atTop_atTop
    filter_upwards [hAll] with p hp L
    have hinf := tendsto_atTop_cappedUpwardHitTime (enhancedTracePath p) hRinf
      (tendsto_natCast_atTop_atTop (R := Time))
    obtain ⟨m, hm⟩ := ((tendsto_atTop.mp hinf) L).exists
    have hσ : L ≤ boundedClosedExitTime (traceExitSensor (R m)) (T m) p :=
      (raw_traceExit_eq_cappedUpwardHitTime (R m) (T m) p).symm ▸ hm
    refine ⟨m,hσ.trans (boundedClosedExitTime_le _ _ _),fun n t ht => ?_⟩
    rw [hp m n t,min_eq_left (ht.trans hσ)]

/-- The added mass is fully carried by the particle sequence at every
positive time from a strict enhanced initial state. Its contribution to
each drift integral therefore vanishes. -/
theorem ae_exactMass_positive_of_isScalingLimit {η : ℝ} (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (a : OmegaPlus) (ha : IsStrict (particles a)) :
    ∀ᵐ p ∂(pointLaw Q a).toMeasure,
      (∀ t, massTimeIntegral (fun s => excessParticleMass (p s)) t = 0) ∧
      (∀ t > 0, MassIsExact (p t)) := by
  obtain ⟨K,hK,U,hU⟩ := exists_ae_compactUniform_residualSums_of_isScalingLimit F Q hScale a ha
  filter_upwards [hU,ae_strict_pointLaw_of_isScalingLimit F Q hScale a ha] with p hp hs
  let Up : Path ℝ := ⟨fun t => U t p,hp.1⟩
  have hConv (t : Time) : Tendsto
      (fun n => ∑ i ∈ range (K n), enhancedParticleResidual η i t p)
      atTop (𝓝 (Up t)) :=
    (hp.2 t).tendsto_at (show t ∈ Icc 0 t from ⟨bot_le,le_rfl⟩)
  apply massIsExact_positive_of_enhancedParticleEquations η p hs
    (fun i t => enhancedParticleResidual η i t p) _ K hK.tendsto_atTop Up hConv
  intro i t
  unfold enhancedParticleResidual massTimeIntegral
  ring

end ISDE
