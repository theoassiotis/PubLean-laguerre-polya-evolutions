module

public import MatrixBougerol.MartingaleSublinear

/-! Almost-sure continuous-time convergence from actual geometric tail
second moments. Countable maximal control covers the entire future horizon. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace MatrixBougerol.MartingaleTailConvergence

set_option backward.isDefEq.respectTransparency false in
lemma ae_eventually_martingale_small_on_unbounded_horizon {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : ℕ → Filtration ℝ≥0 mΩ)
    (M : ℕ → ℝ≥0 → Ω → ℝ) (hM : ∀ n, Martingale (M n) (ℱ n) P)
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => M n t ω))
    (h2 : ∀ n t, MemLp (M n t) 2 P) (C : ℝ) (hC : 0 ≤ C)
    (he : ∀ n t, (∫ ω, M n t ω ^ 2 ∂P) ≤ C * (1 / 4 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t, ‖M n t ω‖ ≤ (3 / 4 : ℝ) ^ n := by
  let u := TopologicalSpace.denseSeq ℝ≥0
  let A := fun n => {ω | ∃ k, (3 / 4 : ℝ) ^ n ≤ ‖M n (u k) ω‖}
  have hb (n) : (3 / 4 : ℝ) ^ n * P.real (A n) ≤ Real.sqrt C * (1 / 2 : ℝ) ^ n := by
    have hm := countable_martingale_maximal (ℱ n) (M n) (hM n)
      (Real.sqrt C * (1 / 2 : ℝ) ^ n)
      (fun t => integral_norm_le_sqrt_geometric_energy (M n t) (h2 n t) C hC n (he n t))
      u ((3 / 4 : ℝ≥0) ^ n)
    have hr := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hm
    simpa only [A, measureReal_def, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_pow,
      NNReal.coe_div, NNReal.coe_ofNat, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.sqrt C * (1 / 2 : ℝ) ^ n)] using hr
  have hbc := ae_eventually_notMem_of_geometric_probability A (Real.toNNReal (Real.sqrt C))
    (fun n => by simpa only [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using hb n)
  filter_upwards [hbc, ae_all_iff.mpr hc] with ω hω hcω
  filter_upwards [hω] with n hn t
  have hd := TopologicalSpace.denseRange_denseSeq ℝ≥0
  exact hd.induction_on (p := fun s : ℝ≥0 => ‖M n s ω‖ ≤ (3 / 4 : ℝ) ^ n)
    t (isClosed_le (hcω n).norm continuous_const)
    (fun k => (lt_of_not_ge (fun h => hn ⟨k, h⟩)).le)

/-- Deterministic continuous-time Cauchy criterion with uniform future bounds. -/
theorem exists_limit_of_geometric_future_bounds (f : ℝ≥0 → ℝ) (s : ℕ → ℝ≥0)
    (h : ∀ᶠ n : ℕ in atTop, ∀ t, ‖f (s n + t) - f (s n)‖ ≤ (3/4 : ℝ)^n) :
    ∃ L : ℝ, Tendsto f atTop (nhds L) := by
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp h
  have hp : Tendsto (fun n : ℕ => (2 : ℝ)*(3/4 : ℝ)^n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤3/4) (by norm_num : (3/4:ℝ)<1)).const_mul 2
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (hp.eventually (gt_mem_nhds hε))
  let N := max N₀ N₁
  refine ⟨f '' Ici (s N), Filter.image_mem_map (Ici_mem_atTop _), ?_⟩
  rintro x ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩
  have hb v (hv : s N ≤ v) : ‖f v-f (s N)‖ ≤ (3/4:ℝ)^N := by
    simpa only [add_tsub_cancel_of_le hv] using hN₀ N (le_max_left _ _) (v-s N)
  have ht := dist_triangle (f u) (f (s N)) (f v)
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at ht
  have hvr : ‖f (s N)-f v‖ = ‖f v-f (s N)‖ := norm_sub_rev _ _
  rw [hvr] at ht
  exact (ht.trans (add_le_add (hb u hu) (hb v hv))).trans_lt (by
    simpa only [two_mul] using hN₁ N (le_max_right _ _))


set_option backward.isDefEq.respectTransparency false in
/-- Actual continuous martingale convergence with geometric second-moment
bounds for its full future increments. The produced terminal version is
ambient measurable. No convergence or uniform-integrability premise occurs. -/
theorem continuous_martingale_converges_of_geometric_tail_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hU : Martingale U ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (h2 : ∀ t, MemLp (U t) 2 P) (s : ℕ → ℝ≥0) (C : ℝ) (hC : 0 ≤ C)
    (he : ∀ n t, (∫ ω, (U (s n+t) ω-U (s n) ω)^2 ∂P) ≤ C*(1/4 : ℝ)^n) :
    ∃ L : Ω → ℝ, Measurable L ∧
      ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => U t ω) atTop (nhds (L ω)) := by
  classical
  let 𝒢 : ℕ → Filtration ℝ≥0 mΩ := fun n =>
    { seq := fun t => ℱ (s n+t)
      mono' := fun a b hab => ℱ.mono (add_le_add (le_refl (s n)) hab)
      le' := fun t => ℱ.le (s n+t) }
  let M := fun n t ω => U (s n+t) ω-U (s n) ω
  have hM n : Martingale (M n) (𝒢 n) P := by
    have hr : Martingale (fun t => U (s n+t)) (𝒢 n) P :=
      ⟨fun t => hU.stronglyAdapted _,
        fun a b hab => hU.condExp_ae_eq (add_le_add (le_refl (s n)) hab)⟩
    have hz : Martingale (fun _ : ℝ≥0 => U (s n)) (𝒢 n) P := by
      apply martingale_const_fun
      · change StronglyMeasurable[ℱ (s n + (0 : ℝ≥0))] (U (s n))
        rw [show s n + (0 : ℝ≥0) = s n from add_zero _]
        exact hU.stronglyMeasurable (s n)
      · exact hU.integrable _
    exact hr.sub hz
  have hMc n : ∀ᵐ ω ∂P, Continuous (fun t => M n t ω) :=
    hc.mono fun ω h => (h.comp (continuous_const.add continuous_id)).sub continuous_const
  have hM2 n t : MemLp (M n t) 2 P := (h2 _).sub (h2 _)
  have hm := ae_eventually_martingale_small_on_unbounded_horizon 𝒢 M hM hMc hM2 C hC he
  have hex : ∀ᵐ ω ∂P, ∃ L : ℝ, Tendsto (fun t : ℝ≥0 => U t ω) atTop (nhds L) :=
    hm.mono fun ω hω => exists_limit_of_geometric_future_bounds (fun t => U t ω) s hω
  let L : Ω → ℝ := fun ω => if h : ∃ L : ℝ,
    Tendsto (fun t : ℝ≥0 => U t ω) atTop (nhds L) then h.choose else 0
  have hL : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => U t ω) atTop (nhds (L ω)) := by
    filter_upwards [hex] with ω hω
    simpa only [L, dite_eq_left hω] using hω.choose_spec
  have hLn : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => U (n : ℝ≥0) ω) atTop (nhds (L ω)) :=
    hL.mono fun ω hω => hω.comp tendsto_natCast_atTop_atTop
  have hLm : AEStronglyMeasurable L P := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n : ℕ => ((hU.stronglyMeasurable (n : ℝ≥0)).mono (ℱ.le _)).aestronglyMeasurable) hLn
  refine ⟨hLm.mk L, hLm.stronglyMeasurable_mk.measurable, ?_⟩
  filter_upwards [hL,hLm.ae_eq_mk] with ω hω heq
  simpa only [← heq] using hω

end MatrixBougerol.MartingaleTailConvergence
