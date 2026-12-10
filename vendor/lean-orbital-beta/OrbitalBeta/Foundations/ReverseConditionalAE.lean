module

public import OrbitalBeta.Foundations.ReverseConditionalL2
public import Mathlib.Probability.Martingale.OptionalStopping

/-! Reverse conditional expectations: finite-window maximal estimates and
almost-everywhere convergence. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal
namespace OrbitalBeta.Foundations

lemma submartingale_abs_of_martingale {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    {f : ℕ → Ω → ℝ} (hf : Martingale f F μ) :
    Submartingale (fun n ω => |f n ω|) F μ := by
  refine ⟨fun n => by simpa only [Real.norm_eq_abs] using (hf.stronglyMeasurable n).norm, ?_,
    fun n => (hf.integrable n).abs⟩
  intro i j hij
  filter_upwards [hf.condExp_ae_eq hij, abs_condExp_ae_le_condExp_abs (μ := μ) (m := F i) (f j)]
    with ω hω hbound
  change |μ[f j | F i] ω| ≤ μ[(fun ω => |f j ω|) | F i] ω at hbound
  rw [hω] at hbound
  exact hbound

def reverseWindowFiltration {Ω : Type*} [MeasurableSpace Ω]
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω))
    (hanti : Antitone m) (n M : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
  ⟨fun j => m (n + (M-n-j)), fun i j hij => hanti (by omega), fun j => hm _⟩

/-- Weak L1 reverse maximal inequality on a finite window. -/
theorem reverse_condExp_maximal_ineq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    (X : Ω → ℝ) (n M : ℕ) (hnM : n ≤ M) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ k, n ≤ k ∧ k ≤ M ∧ (ε : ℝ) ≤ |μ[X | m k] ω|} ≤
      ENNReal.ofReal (∫ ω, |μ[X | m n] ω| ∂μ) := by
  let F := reverseWindowFiltration m hm hanti n M
  let f : ℕ → Ω → ℝ := fun j => μ[X | F j]
  have hsub : Submartingale (fun j ω => |f j ω|) F μ :=
    submartingale_abs_of_martingale μ F (martingale_condExp X F μ)
  have hmax := maximal_ineq hsub (fun j ω => abs_nonneg (f j ω)) (ε := ε) (M-n)
  have hset : {ω | ∃ k, n ≤ k ∧ k ≤ M ∧ (ε : ℝ) ≤ |μ[X | m k] ω|} ⊆
      {ω | (ε : ℝ) ≤ (Finset.range (M-n+1)).sup' Finset.nonempty_range_add_one
        (fun j => |f j ω|)} := by
    rintro ω ⟨k, hnk, hkM, hk⟩
    change (ε : ℝ) ≤ _
    apply (Finset.le_sup'_iff _).mpr
    refine ⟨M-k, Finset.mem_range.mpr (by omega), ?_⟩
    have heq : n + (M-n-(M-k)) = k := by omega
    simpa only [f, F, reverseWindowFiltration, heq] using hk
  calc
    _ ≤ (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤
      (Finset.range (M-n+1)).sup' Finset.nonempty_range_add_one (fun j => |f j ω|)} := by
      exact mul_le_mul' le_rfl (measure_mono hset)
    _ ≤ ENNReal.ofReal (∫ ω in {ω | (ε : ℝ) ≤
      (Finset.range (M-n+1)).sup' Finset.nonempty_range_add_one (fun j => |f j ω|)},
        |f (M-n) ω| ∂μ) := hmax
    _ ≤ ENNReal.ofReal (∫ ω, |f (M-n) ω| ∂μ) :=
      ENNReal.ofReal_le_ofReal (setIntegral_le_integral
        ((martingale_condExp X F μ).integrable (M-n)).abs
        (Eventually.of_forall (fun ω => abs_nonneg _)))
    _ = _ := by simp only [f, F, reverseWindowFiltration, Nat.sub_self, add_zero]



/-- The same maximal estimate over the whole infinite tail. -/
theorem reverse_condExp_tail_maximal_ineq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    (X : Ω → ℝ) (n : ℕ) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ k, n ≤ k ∧ (ε : ℝ) ≤ |μ[X | m k] ω|} ≤
      ENNReal.ofReal (∫ ω, |μ[X | m n] ω| ∂μ) := by
  let S : ℕ → Set Ω := fun M =>
    {ω | ∃ k, n ≤ k ∧ k ≤ n+M ∧ (ε : ℝ) ≤ |μ[X | m k] ω|}
  have hS : Monotone S := by
    intro i j hij ω hω
    obtain ⟨k, hk, hki, hε⟩ := hω
    exact ⟨k, hk, hki.trans (Nat.add_le_add_left hij n), hε⟩
  have heq : {ω | ∃ k, n ≤ k ∧ (ε : ℝ) ≤ |μ[X | m k] ω|} = ⋃ M, S M := by
    ext ω
    constructor
    · rintro ⟨k, hk, hε⟩
      exact mem_iUnion.mpr ⟨k, k, hk, by omega, hε⟩
    · intro hω
      obtain ⟨M, k, hk, _, hε⟩ := mem_iUnion.mp hω
      exact ⟨k, hk, hε⟩
  rw [heq, hS.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun M => reverse_condExp_maximal_ineq μ m hm hanti X n (n+M) (by omega) ε

/-- If reverse conditional expectations tend to zero in L1, the full sequence
converges almost everywhere to zero. -/
theorem ae_tendsto_condExp_zero_of_tendsto_integral_abs {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    (X : Ω → ℝ)
    (hzero : Tendsto (fun n => ENNReal.ofReal (∫ ω, |μ[X | m n] ω| ∂μ))
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[X | m n] ω) atTop (𝓝 0) := by
  have hgood (ε : ℝ≥0) (hε : ε ≠ 0) :
      ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ k ≥ N, |μ[X | m k] ω| < (ε : ℝ) := by
    let B : Set Ω := {ω | ∀ n : ℕ, ∃ k, n ≤ k ∧ (ε : ℝ) ≤ |μ[X | m k] ω|}
    have hBn (n : ℕ) : B ⊆ {ω | ∃ k, n ≤ k ∧ (ε : ℝ) ≤ |μ[X | m k] ω|} :=
      fun ω hω => hω n
    have hB : (ε : ℝ≥0∞) * μ B = 0 := by
      apply le_antisymm _ (by positivity)
      apply ge_of_tendsto hzero
      exact Eventually.of_forall fun n =>
        (mul_le_mul' le_rfl (measure_mono (hBn n))).trans
          (reverse_condExp_tail_maximal_ineq μ m hm hanti X n ε)
    have hBnull : μ B = 0 := (mul_eq_zero.mp hB).resolve_left (by simpa using hε)
    rw [ae_iff]
    have hsets : {ω | ¬ ∃ N : ℕ, ∀ k ≥ N, |μ[X | m k] ω| < (ε : ℝ)} = B := by
      ext ω
      simp only [B, mem_ofPred_eq]
      push Not
      rfl
    rwa [hsets]
  have hall : ∀ᵐ ω ∂μ, ∀ r : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      |μ[X | m k] ω| < (((2 : ℝ≥0)⁻¹ ^ r : ℝ≥0) : ℝ) :=
    ae_all_iff.mpr fun r => hgood _ (pow_ne_zero _ (inv_ne_zero (by norm_num)))
  filter_upwards [hall] with ω hω
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (2 : ℝ)⁻¹ ^ r < ε :=
    exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨N, hN⟩ := hω r
  refine ⟨N, fun k hk => ?_⟩
  simpa only [Real.dist_eq, sub_zero, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    using (hN k hk).trans hr



/-- An L2 reverse conditional limit which is measurable at every level is also
the almost-everywhere limit of the whole sequence. -/
theorem ae_tendsto_condExp_of_tendsto_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    {X g : Ω → ℝ} (hX : MemLp X 2 μ) (hg : MemLp g 2 μ)
    (hgmeas : @Measurable Ω ℝ (⨅ n, m n) inferInstance g)
    (hlim : Tendsto (fun n => eLpNorm (μ[X | m n] - g) 2 μ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[X | m n] ω) atTop (𝓝 (g ω)) := by
  have hgmn (n : ℕ) : @StronglyMeasurable Ω ℝ _ (m n) g :=
    (hgmeas.mono (iInf_le m n) le_rfl).stronglyMeasurable
  have heq (n : ℕ) : μ[X-g | m n] =ᵐ[μ] μ[X | m n] - g := by
    have h := condExp_sub (hX.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      (hg.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) (m n)
    rw [condExp_of_stronglyMeasurable (hm n) (hgmn n)
      (hg.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))] at h
    exact h
  have hzero : Tendsto (fun n => ENNReal.ofReal (∫ ω, |μ[X-g | m n] ω| ∂μ))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) (fun n => ?_)
    have hnorm : ENNReal.ofReal (∫ ω, |μ[X-g | m n] ω| ∂μ) =
        eLpNorm (μ[X-g | m n]) 1 μ := by
      have hint : Integrable (μ[X-g | m n]) μ := integrable_condExp
      rw [eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable]
      simpa only [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_enorm hint
    rw [hnorm, ← eLpNorm_congr_ae (heq n)]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hAE := ae_tendsto_condExp_zero_of_tendsto_integral_abs μ m hm hanti (X-g) hzero
  have hall : ∀ᵐ ω ∂μ, ∀ n, μ[X-g | m n] ω = μ[X | m n] ω - g ω :=
    ae_all_iff.mpr heq
  filter_upwards [hAE, hall] with ω hω hωeq
  have h := hω.add_const (g ω)
  simpa only [hωeq, sub_add_cancel, zero_add] using h

/-- Reverse L2 conditional expectations converge almost everywhere, with an
exact common-tail-measurable representative of their L2 limit. -/
theorem condExp_exists_tail_measurable_ae_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω)) (hanti : Antitone m)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∃ g : Ω → ℝ, ∃ hg : MemLp g 2 μ,
      @Measurable Ω ℝ (⨅ n, m n) inferInstance g ∧
      Tendsto (fun n => (hX.condExp (m := m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp
        (μ[X | m n])) atTop (𝓝 (hg.toLp g)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => μ[X | m n] ω) atTop (𝓝 (g ω)) := by
  obtain ⟨g, hg, hgmeas, hlim, _⟩ :=
    condExp_exists_tail_measurable_L2_limit μ m hm hanti hX
  refine ⟨g, hg, hgmeas, hlim, ?_⟩
  apply ae_tendsto_condExp_of_tendsto_eLpNorm μ m hm hanti hX hg hgmeas
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => μ[X | m n])
    (fun n => hX.condExp (m := m n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)) g hg).mp hlim

end OrbitalBeta.Foundations
