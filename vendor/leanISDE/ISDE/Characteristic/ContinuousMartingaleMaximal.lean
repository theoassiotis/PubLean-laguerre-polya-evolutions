import ISDE.State
import LaguerreEvolution.Internal.SDEPairExpectationEnvelope
import MatrixBougerol.L2MartingaleLimit

/-! Continuous-time terminal second-moment control for the noise sums
in (132)–(133) of arXiv:2408.00717v2. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal (real_martingale_square_submartingale
  countable_nonnegative_submartingale_maximal_on_horizon)

section TerminalBound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private def deterministicStoppedFiltration (ℱ : Filtration Time mΩ) (T : Time) : Filtration Time mΩ where
  seq t := ℱ (min t T)
  mono' _ _ h := ℱ.mono (min_le_min_right _ h)
  le' t := ℱ.le (min t T)

omit [IsProbabilityMeasure P] in
private theorem martingale_deterministically_stopped (ℱ : Filtration Time mΩ)
    (M : Time → Ω → ℝ) (hM : Martingale M ℱ P) (T : Time) :
    Martingale (fun t => M (min t T)) (deterministicStoppedFiltration ℱ T) P :=
  ⟨fun t => hM.stronglyAdapted (min t T), fun _ _ h => hM.condExp_ae_eq (min_le_min_right T h)⟩

omit [IsProbabilityMeasure P] in
private theorem memLp_martingale_of_terminal_memLp (ℱ : Filtration Time mΩ)
    (M : Time → Ω → ℝ) (hM : Martingale M ℱ P) {s t : Time} (hst : s ≤ t)
    (hMt : MemLp (M t) 2 P) : MemLp (M s) 2 P :=
  (memLp_congr_ae (hM.condExp_ae_eq hst)).mp (hMt.condExp (by norm_num))

private theorem integral_sq_submartingale_mono (ℱ : Filtration Time mΩ)
    (M : Time → Ω → ℝ) (hM : Martingale M ℱ P) (hM2 : ∀ t, MemLp (M t) 2 P) :
    Monotone (fun t => ∫ w, M t w ^ 2 ∂P) := by
  have hsq := real_martingale_square_submartingale ℱ M hM hM2
  intro s t hst
  calc
    _ ≤ ∫ w, P[(fun w => M t w ^ 2) | ℱ s] w ∂P :=
      integral_mono_ae (hM2 s).integrable_sq integrable_condExp (hsq.2.1 s t hst)
    _ = _ := integral_condExp (ℱ.le s)

/-- Doob's maximal bound on a continuous finite time interval, using
only the second moment at its terminal time. -/
theorem continuous_martingale_maximal_sq (ℱ : Filtration Time mΩ) (M : Time → Ω → ℝ)
    (hM : Martingale M ℱ P) (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w))
    (T : Time) (hT : MemLp (M T) 2 P) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) ^ 2 * P {w | ∃ t ≤ T, (ε : ℝ) < ‖M t w‖} ≤
      ENNReal.ofReal (∫ w, M T w ^ 2 ∂P) := by
  let M₀ (t : Time) := M (min t T)
  let ℱ₀ := deterministicStoppedFiltration ℱ T
  have hM₀ : Martingale M₀ ℱ₀ P := martingale_deterministically_stopped ℱ M hM T
  have hLp (t : Time) : MemLp (M₀ t) 2 P :=
    memLp_martingale_of_terminal_memLp ℱ M hM (min_le_right t T) hT
  have hcap (t : Time) (ht : t ≤ T) : (∫ w, M₀ t w ^ 2 ∂P) ≤ ∫ w, M T w ^ 2 ∂P := by
    simpa only [M₀, min_self] using integral_sq_submartingale_mono ℱ₀ M₀ hM₀ hLp ht
  let : Nonempty (Icc (0 : Time) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
  let d := denseSeq (Icc (0 : Time) T)
  let u (n : ℕ) := (d n).val
  have hu (n : ℕ) : u n ≤ T := (d n).property.2
  have hsq := real_martingale_square_submartingale ℱ₀ M₀ hM₀ hLp
  have hd := countable_nonnegative_submartingale_maximal_on_horizon ℱ₀
    (fun t w => M₀ t w ^ 2) hsq (fun _ _ => sq_nonneg _) T _ hcap u hu (ε ^ 2)
  have hsub : ∀ᵐ w ∂P, (∃ t ≤ T, (ε : ℝ) < ‖M t w‖) →
      ∃ n, ((ε ^ 2 : ℝ≥0) : ℝ) ≤ M₀ (u n) w ^ 2 := by
    filter_upwards [hMc] with w hw
    rintro ⟨t,ht,he⟩
    have ho : IsOpen {s : Icc (0 : Time) T | (ε : ℝ) < ‖M s.val w‖} :=
      isOpen_lt continuous_const ((hw.comp continuous_subtype_val).norm)
    obtain ⟨n, hn⟩ := (denseRange_denseSeq (Icc (0 : Time) T)).exists_mem_open ho
      ⟨⟨t,bot_le,ht⟩,he⟩
    have hn' : (ε : ℝ) < ‖M (u n) w‖ := hn
    refine ⟨n,?_⟩
    rw [NNReal.coe_pow, show M₀ (u n) w = M (u n) w from congrFun (congrArg M (min_eq_left (hu n))) w]
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ ε.coe_nonneg (norm_nonneg (M (u n) w))).mpr hn'.le
  have hmeas := measure_mono_ae (s := {w | ∃ t ≤ T, (ε : ℝ) < ‖M t w‖}) hsub
  refine (mul_le_mul_right hmeas ((ε : ℝ≥0∞) ^ 2)).trans ?_
  rw [← ENNReal.coe_pow]
  exact hd

theorem continuous_martingale_maximal_probability_le (ℱ : Filtration Time mΩ)
    (M : Time → Ω → ℝ) (hM : Martingale M ℱ P) (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w))
    (T : Time) (hT : MemLp (M T) 2 P) {ε : ℝ} (hε : 0 < ε) :
    P.real {w | ∃ t ≤ T, ε < ‖M t w‖} ≤ (∫ w, M T w ^ 2 ∂P) / ε ^ 2 := by
  have h := continuous_martingale_maximal_sq ℱ M hM hMc T hT (⟨ε,hε.le⟩ : ℝ≥0)
  have hI : 0 ≤ ∫ w, M T w ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hI] at hr
  change ε ^ 2 * P.real {w | ∃ t ≤ T, ε < ‖M t w‖} ≤ ∫ w, M T w ^ 2 ∂P at hr
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  simpa only [mul_comm] using hr

end TerminalBound

section Subsequence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private theorem exists_strictMono_dominating_cutoffs (a : ℕ → ℕ) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ ∀ k, a k ≤ K k := by
  let K : ℕ → ℕ := Nat.rec (a 0) (fun k r => max (r + 1) (a (k + 1)))
  refine ⟨K, strictMono_nat_of_lt_succ (fun k => ?_), fun k => ?_⟩
  · change K k < max (K k + 1) (a (k + 1))
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  · cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _

private theorem tendstoUniformlyOn_of_add_subsequence {α : Type*} {F : ℕ → α → ℝ}
    {f : α → ℝ} {S : Set α} (m : ℕ)
    (h : TendstoUniformlyOn (fun k => F (k + m)) f atTop S) : TendstoUniformlyOn F f atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h ε hε)
  refine eventually_atTop.mpr ⟨N + m, fun n hn x hx => ?_⟩
  have hnm : m ≤ n := (Nat.le_add_left _ _).trans hn
  have hsub : N ≤ n - m := by omega
  simpa only [Nat.sub_add_cancel hnm] using hN (n - m) hsub x hx

/-- A single subsequence gives continuous uniform limits for a countable
family of martingale sequences on their respective finite horizons. Only
the pairwise terminal `L²` Cauchy estimates on those horizons are needed. -/
theorem exists_common_subsequence_uniformOn_of_terminal_l2_cauchy
    (ℱ : Filtration Time mΩ) (T : ℕ → Time) (M : ℕ → ℕ → Time → Ω → ℝ)
    (hM : ∀ m n, Martingale (M m n) ℱ P)
    (hc : ∀ m n, ∀ᵐ w ∂P, Continuous (fun t => M m n t w))
    (hT : ∀ m n, MemLp (M m n (T m)) 2 P)
    (hC : ∀ m (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
      (∫ w, (M m j (T m) w - M m i (T m) w) ^ 2 ∂P) ≤ ε) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ ∃ U : ℕ → Time → Ω → ℝ,
      ∀ᵐ w ∂P, ∀ m, Continuous (fun t => U m t w) ∧
        TendstoUniformlyOn (fun k t => M m (K k) t w) (fun t => U m t w) atTop (Icc 0 (T m)) := by
  choose a ha using fun m k : ℕ => hC m ((1 / 4 : ℝ) ^ k) (by positivity)
  let N (k : ℕ) := (Finset.range (k + 1)).sup (fun m => a m k)
  obtain ⟨K,hK,hKN⟩ := exists_strictMono_dominating_cutoffs N
  have hk (m k : ℕ) (hm : m ≤ k) : a m k ≤ K k :=
    (Finset.le_sup (f := fun m => a m k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (hKN k)
  let W (m k : ℕ) (t : Time) := M m (K (k + m)) (min t (T m))
  let 𝒢 (m : ℕ) := deterministicStoppedFiltration ℱ (T m)
  have hW (m k : ℕ) : Martingale (W m k) (𝒢 m) P :=
    martingale_deterministically_stopped ℱ _ (hM m (K (k + m))) (T m)
  have hWc (m k : ℕ) : ∀ᵐ w ∂P, Continuous (fun t => W m k t w) :=
    (hc m (K (k + m))).mono fun w hw => hw.comp (continuous_id.min continuous_const)
  have hW2 (m k : ℕ) (t : Time) : MemLp (W m k t) 2 P :=
    memLp_martingale_of_terminal_memLp ℱ _ (hM m (K (k + m))) (min_le_right t (T m)) (hT m (K (k + m)))
  have hGeo (m : ℕ) (t : Time) : ∃ A : ℝ, 0 ≤ A ∧ ∀ k,
      (∫ w, (W m (k + 1) t w - W m k t w) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k := by
    refine ⟨1, zero_le_one, fun k => ?_⟩
    let Z (r : Time) := W m (k + 1) r - W m k r
    have hZ : Martingale Z (𝒢 m) P := (hW m (k+1)).sub (hW m k)
    have hZ2 (r : Time) : MemLp (Z r) 2 P := (hW2 m (k+1) r).sub (hW2 m k r)
    have hMono := integral_sq_submartingale_mono (𝒢 m) Z hZ hZ2 (min_le_right t (T m))
    have hmono : (∫ w, (W m (k + 1) t w - W m k t w) ^ 2 ∂P) ≤
        ∫ w, (W m (k + 1) (T m) w - W m k (T m) w) ^ 2 ∂P := by
      simpa only [Z, W, Pi.sub_apply, min_assoc, min_self] using hMono
    have hA := ha m (k + m) (K (k + m)) (K ((k + m) + 1)) (hk m (k+m) (Nat.le_add_left _ _))
      ((hk m (k+m) (Nat.le_add_left _ _)).trans (hK (Nat.lt_succ_self _)).le)
    apply hmono.trans
    simp only [W, min_self]
    rw [show (k + 1) + m = k + m + 1 by omega]
    apply hA.trans
    rw [one_mul, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  let U (m : ℕ) := MatrixBougerol.L2MartingaleLimit.l2MartingaleLimit (W m)
  have hU (m : ℕ) : ∀ᵐ w ∂P, Continuous (fun t => U m t w) ∧
      ∀ t, TendstoUniformlyOn (fun k r => W m k r w) (fun r => U m r w) atTop (Icc 0 t) :=
    MatrixBougerol.L2MartingaleLimit.l2MartingaleLimit_common_paths (𝒢 m) (W m)
      (hW m) (hWc m) (hW2 m) (hGeo m)
  refine ⟨K,hK,U,?_⟩
  filter_upwards [ae_all_iff.mpr hU] with w hw m
  refine ⟨(hw m).1, tendstoUniformlyOn_of_add_subsequence m ?_⟩
  apply ((hw m).2 (T m)).congr
  exact Eventually.of_forall fun k r hr => by simp only [W, min_eq_left hr.2]

/-- Localized martingale limits give one subsequential continuous limit on
all compact prefixes of the original process. Each sample and horizon can
use any one of the countably many localizations that leaves that prefix
unchanged. -/
theorem exists_subsequence_compactUniform_of_localized_terminal_l2_cauchy
    (ℱ : Filtration Time mΩ) (T : ℕ → Time) (M : ℕ → ℕ → Time → Ω → ℝ)
    (X : ℕ → Time → Ω → ℝ)
    (hM : ∀ m n, Martingale (M m n) ℱ P)
    (hc : ∀ m n, ∀ᵐ w ∂P, Continuous (fun t => M m n t w))
    (hT : ∀ m n, MemLp (M m n (T m)) 2 P)
    (hC : ∀ m (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
      (∫ w, (M m j (T m) w - M m i (T m) w) ^ 2 ∂P) ≤ ε)
    (hAgree : ∀ᵐ w ∂P, ∀ T₀ : Time,
      ∃ m, T₀ ≤ T m ∧ ∀ n t, t ≤ T₀ → M m n t w = X n t w) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ ∃ U : Time → Ω → ℝ,
      ∀ᵐ w ∂P, Continuous (fun t => U t w) ∧ ∀ T₀,
        TendstoUniformlyOn (fun k t => X (K k) t w) (fun t => U t w) atTop (Icc 0 T₀) := by
  obtain ⟨K, hK, V, hV⟩ := exists_common_subsequence_uniformOn_of_terminal_l2_cauchy ℱ T M hM hc hT hC
  let U (t : Time) (w : Ω) := limsup (fun k => X (K k) t w) atTop
  refine ⟨K,hK,U,?_⟩
  filter_upwards [hV,hAgree] with w hw ha
  have hLocal (T₀ : Time) : ∃ m,
      EqOn (fun t => U t w) (fun t => V m t w) (Icc 0 T₀) ∧
      TendstoUniformlyOn (fun k t => X (K k) t w) (fun t => V m t w) atTop (Icc 0 T₀) := by
    obtain ⟨m, hle, he⟩ := ha T₀
    have h := ((hw m).2.mono (Icc_subset_Icc_right hle)).congr
      (Eventually.of_forall fun k t ht => he (K k) t ht.2)
    exact ⟨m, fun t ht => (h.tendsto_at ht).limsup_eq, h⟩
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨m, he, _⟩ := hLocal (t + 1)
    have hn : (fun r => U r w) =ᶠ[𝓝 t] (fun r => V m r w) := by
      filter_upwards [Iio_mem_nhds (lt_add_of_pos_right t zero_lt_one)] with r hr
      exact he ⟨bot_le, hr.le⟩
    exact (hw m).1.continuousAt.congr_of_eventuallyEq hn
  · intro T₀
    obtain ⟨m, he, h⟩ := hLocal T₀
    exact h.congr_right (fun t ht => (he ht).symm)

end Subsequence

end ISDE
