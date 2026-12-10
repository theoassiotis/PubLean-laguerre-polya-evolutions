module

public import InterlacingDiffusions.Analysis.DoobL2
public import LaguerreEvolution.Internal.CountableMartingaleMaximal
import Mathlib.Tactic

/-! Finite sampling and continuous-time square-integrable maximal dominators. -/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The finite sample maximum is bounded in square mean by the actual terminal value. -/
lemma finite_martingale_doob_L2 (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M ℱ P) (h2 : ∀ t, MemLp (M t) 2 P)
    (T : ℝ≥0) (u : ℕ → ℝ≥0) (hu : ∀ n, u n ≤ T) (N : ℕ) :
    (∫ ω, ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun k => ‖M (u k) ω‖))^2 ∂P) ≤ 4 * ∫ ω, (M T ω)^2 ∂P := by
  classical
  let s := insert T ((Finset.range (N+1)).image u)
  let v := LaguerreGeneral.Internal.sortedItoTime s
  let 𝒢 := LaguerreGeneral.Internal.sampledItoFiltration ℱ v
    (LaguerreGeneral.Internal.sortedItoTime_mono s)
  have hnorm := LaguerreGeneral.Internal.realMartingale_norm_submartingale ℱ M hM
  have hsub : Submartingale (fun n ω => ‖M (v n) ω‖) 𝒢 P :=
    ⟨fun n => hnorm.stronglyMeasurable (v n),
      fun i j hij => hnorm.2.1 _ _ (LaguerreGeneral.Internal.sortedItoTime_mono s hij),
      fun n => hnorm.integrable (v n)⟩
  have hsup : s.sup id = T := by
    apply le_antisymm
    · apply Finset.sup_le
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · rfl
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
        exact hu n
    · exact Finset.le_sup (f := id) (Finset.mem_insert_self T _)
  have hv : v s.card = T := by
    simp only [v, LaguerreGeneral.Internal.sortedItoTime, lt_self_iff_false, dite_false, hsup]
  have hmax := finite_doob_L2 𝒢 (fun n ω => ‖M (v n) ω‖) hsub
    (fun _ _ => norm_nonneg _) (fun n => (h2 (v n)).norm) s.card
  rw [hv] at hmax
  have hXint : Integrable (fun ω => ((Finset.range (N+1)).sup'
      Finset.nonempty_range_add_one (fun k => ‖M (u k) ω‖))^2) P :=
    (finite_max_memLp_two (fun k ω => ‖M (u k) ω‖)
      (fun k => (hM.stronglyMeasurable (u k)).norm.measurable.le (ℱ.le (u k)))
      (fun _ _ => norm_nonneg _) (fun k => (h2 (u k)).norm) N).integrable_sq
  have hZint : Integrable (fun ω => ((Finset.range (s.card+1)).sup'
      Finset.nonempty_range_add_one (fun k => ‖M (v k) ω‖))^2) P :=
    (finite_max_memLp_two (fun k ω => ‖M (v k) ω‖)
      (fun k => (hM.stronglyMeasurable (v k)).norm.measurable.le (ℱ.le (v k)))
      (fun _ _ => norm_nonneg _) (fun k => (h2 (v k)).norm) s.card).integrable_sq
  have hpoint (ω : Ω) : (Finset.range (N+1)).sup' Finset.nonempty_range_add_one
      (fun k => ‖M (u k) ω‖) ≤ (Finset.range (s.card+1)).sup'
        Finset.nonempty_range_add_one (fun k => ‖M (v k) ω‖) := by
    apply Finset.sup'_le
    intro k hk
    have hmem : u k ∈ s := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    obtain ⟨j, hj, hjt⟩ := LaguerreGeneral.Internal.sortedItoTime_mem s hmem
    rw [← hjt]
    exact Finset.le_sup' (fun k => ‖M (v k) ω‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))
  calc
    _ ≤ ∫ ω, ((Finset.range (s.card+1)).sup'
        Finset.nonempty_range_add_one (fun k => ‖M (v k) ω‖))^2 ∂P := by
      apply integral_mono hXint hZint
      intro ω
      exact pow_le_pow_left₀ ((norm_nonneg _).trans
        (Finset.le_sup' (fun k => ‖M (u k) ω‖) (by simp : 0 ∈ Finset.range (N+1))))
          (hpoint ω) 2
    _ ≤ _ := by simpa only [Real.norm_eq_abs, sq_abs] using hmax

/-- An actual square-integrable dominator for an arbitrary countable family of
samples before a fixed horizon. -/
lemma exists_countable_L2_maximal_dominator (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (h2 : ∀ t, MemLp (M t) 2 P) (T : ℝ≥0)
    (u : ℕ → ℝ≥0) (hu : ∀ n, u n ≤ T) :
    ∃ V : Ω → ℝ, Measurable V ∧ MemLp V 2 P ∧
      (∀ ω, 0 ≤ V ω) ∧ (∀ᵐ ω ∂P, ∀ n, ‖M (u n) ω‖ ≤ V ω) ∧
      (∫ ω, (V ω)^2 ∂P) ≤ 4 * ∫ ω, (M T ω)^2 ∂P := by
  classical
  let X : ℕ → Ω → ℝ := fun N ω => (Finset.range (N+1)).sup'
    Finset.nonempty_range_add_one (fun k => ‖M (u k) ω‖)
  have hXm : ∀ N, Measurable (X N) := fun N =>
    Finset.measurable_range_sup'' (fun k hk =>
      ((hM.stronglyMeasurable (u k)).norm.measurable.le (ℱ.le (u k))))
  have hX0 : ∀ N ω, 0 ≤ X N ω := fun N ω => (norm_nonneg _).trans
    (Finset.le_sup' (fun k => ‖M (u k) ω‖) (by simp : 0 ∈ Finset.range (N+1)))
  have hXmono : Monotone X := by
    intro i j hij ω
    apply Finset.sup'_le
    intro k hk
    exact Finset.le_sup' (fun k => ‖M (u k) ω‖)
      (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.add_le_add_right hij 1)))
  have hX2 : ∀ N, MemLp (X N) 2 P := fun N => finite_max_memLp_two
    (fun k ω => ‖M (u k) ω‖)
    (fun k => (hM.stronglyMeasurable (u k)).norm.measurable.le (ℱ.le (u k)))
    (fun _ _ => norm_nonneg _) (fun k => (h2 (u k)).norm) N
  let E : Ω → ℝ≥0∞ := fun ω => ⨆ N, ENNReal.ofReal ((X N ω)^2)
  have hEm : Measurable E := Measurable.iSup fun N => ((hXm N).pow_const 2).ennreal_ofReal
  have hEint : (∫⁻ ω, E ω ∂P) ≤ ENNReal.ofReal
      (4 * ∫ ω, (M T ω)^2 ∂P) := by
    rw [show (∫⁻ ω, E ω ∂P) = ⨆ N, ∫⁻ ω, ENNReal.ofReal ((X N ω)^2) ∂P from
      lintegral_iSup (fun N => ((hXm N).pow_const 2).ennreal_ofReal) (by
        intro i j hij ω
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hX0 i ω) (hXmono hij ω) 2))]
    apply iSup_le
    intro N
    rw [← ofReal_integral_eq_lintegral_ofReal (hX2 N).integrable_sq
      (Eventually.of_forall fun ω => sq_nonneg (X N ω))]
    exact ENNReal.ofReal_le_ofReal (finite_martingale_doob_L2 ℱ M hM h2 T u hu N)
  have hEfinite : (∫⁻ ω, E ω ∂P) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEint
  have hEae : ∀ᵐ ω ∂P, E ω < ⊤ := ae_lt_top hEm hEfinite
  let V : Ω → ℝ := fun ω => Real.sqrt ((E ω).toReal)
  have hVm : Measurable V := hEm.ennreal_toReal.sqrt
  have hVsq (ω : Ω) : (V ω)^2 = (E ω).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have hV2 : MemLp V 2 P := (memLp_two_iff_integrable_sq hVm.aestronglyMeasurable).mpr
    ((integrable_toReal_of_lintegral_ne_top hEm.aemeasurable hEfinite).congr
      (Eventually.of_forall fun ω => (hVsq ω).symm))
  refine ⟨V, hVm, hV2, fun ω => Real.sqrt_nonneg _, ?_, ?_⟩
  · filter_upwards [hEae] with ω hω n
    have hsq : ‖M (u n) ω‖^2 ≤ (V ω)^2 := by
      rw [hVsq]
      calc
        _ ≤ (X n ω)^2 := pow_le_pow_left₀ (norm_nonneg _)
          (Finset.le_sup' (fun k => ‖M (u k) ω‖) (by simp : n ∈ Finset.range (n+1))) 2
        _ = (ENNReal.ofReal ((X n ω)^2)).toReal := by rw [ENNReal.toReal_ofReal (sq_nonneg _)]
        _ ≤ _ := ENNReal.toReal_mono hω.ne (le_iSup (fun N => ENNReal.ofReal ((X N ω)^2)) n)
    nlinarith [Real.sqrt_nonneg ((E ω).toReal), norm_nonneg (M (u n) ω)]
  · simp_rw [hVsq]
    rw [integral_toReal hEm.aemeasurable hEae]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEint
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      (integral_nonneg fun ω => sq_nonneg (M T ω)))] at h

/-- Doob's continuous-time L² maximal estimate, as a measurable finite-valued
AE common dominator on the entire closed horizon. -/
lemma exists_L2_maximal_dominator_on_horizon (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (h2 : ∀ t, MemLp (M t) 2 P) (T : ℝ≥0)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => M t ω) (Iic T)) :
    ∃ V : Ω → ℝ, Measurable V ∧ MemLp V 2 P ∧
      (∀ ω, 0 ≤ V ω) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, ‖M t ω‖ ≤ V ω) ∧
      (∫ ω, (V ω)^2 ∂P) ≤ 4 * ∫ ω, (M T ω)^2 ∂P := by
  have : Nonempty (Iic T) := ⟨⟨T, le_rfl⟩⟩
  let u : ℕ → ℝ≥0 := fun n => (denseSeq (Iic T) n).val
  obtain ⟨V, hVm, hV2, hV0, hV, hbound⟩ :=
    exists_countable_L2_maximal_dominator ℱ M hM h2 T u (fun n => (denseSeq (Iic T) n).property)
  refine ⟨V, hVm, hV2, hV0, ?_, hbound⟩
  filter_upwards [hc, hV] with ω hω hVω
  have hcont : Continuous (fun t : Iic T => ‖M t.val ω‖) :=
    hω.domRestrict.norm
  have hclosed : IsClosed {t : Iic T | ‖M t.val ω‖ ≤ V ω} :=
    isClosed_le hcont continuous_const
  have hrange : range (denseSeq (Iic T)) ⊆ {t : Iic T | ‖M t.val ω‖ ≤ V ω} := by
    rintro t ⟨n, rfl⟩
    exact hVω n
  intro t ht
  exact closure_minimal hrange hclosed ((denseRange_denseSeq (Iic T)) ⟨t, ht⟩)

/-- The same continuous-time estimate for globally continuous sample paths. -/
lemma exists_L2_maximal_dominator (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (h2 : ∀ t, MemLp (M t) 2 P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) :
    ∃ V : Ω → ℝ, Measurable V ∧ MemLp V 2 P ∧
      (∀ ω, 0 ≤ V ω) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, ‖M t ω‖ ≤ V ω) ∧
      (∫ ω, (V ω)^2 ∂P) ≤ 4 * ∫ ω, (M T ω)^2 ∂P :=
  exists_L2_maximal_dominator_on_horizon ℱ M hM h2 T
    (hc.mono fun _ω hω => hω.continuousOn)

end InterlacingDiffusions
