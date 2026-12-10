module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Tactic

/-! Brownian oscillation against a deterministically bounded drift at time zero. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

private theorem iIndepFun_of_antitone_times {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : HasIndepIncrements B P)
    {t : ℕ → ℝ≥0} (ht : Antitone t) :
    iIndepFun (fun n ω => B (t n) ω - B (t (n + 1)) ω) P := by
  classical
  refine iIndepFun_iff_finset.2 fun s => ?_
  obtain rfl | hs := s.eq_empty_or_nonempty
  · have := (hB 0 (fun _ => 0) (fun _ _ _ => le_rfl)).isProbabilityMeasure
    exact iIndepFun.of_subsingleton
  · change iIndepFun (fun (n : s) ω => B (t n.val) ω - B (t (n.val + 1)) ω) P
    let k := s.max' hs + 1
    let g (n : s) : Fin k := ⟨n.val, Nat.lt_add_one_of_le (s.le_max' n.val n.property)⟩
    have hg : Function.Injective g := fun i j hij =>
      Subtype.ext (congrArg Fin.val hij)
    let u (i : Fin (k + 1)) := t i.rev.val
    have hu : Monotone u := by
      intro i j hij
      exact ht (Fin.rev_le_rev.mpr hij)
    have h := (hB k u hu).precomp (Fin.rev_injective.comp hg)
    simpa only [u, Function.comp_apply, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev,
      Fin.val_castSucc, Fin.val_succ, g] using h

set_option maxHeartbeats 1200000 in
/-- Any Brownian motion has positive increments arbitrarily near zero that
dominate a specified bounded-rate drift. No augmented filtration or chosen
continuous modification is required by this statement. -/
theorem brownian_origin_oscillation_above {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (D : ℝ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧
      D * (t : ℝ) < B t ω := by
  classical
  let t (n : ℕ) : ℝ≥0 := (1 / 2 : ℝ≥0)^n
  have htPos (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have htAnti : Antitone t := fun _ _ hn =>
    pow_le_pow_right_of_le_one' (by norm_num) hn
  have htZero : Tendsto t atTop (𝓝 (0 : ℝ≥0)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let K (n : ℕ) (ω : Ω) := B (t n) ω - B (t (n+1)) ω
  have hKm (n : ℕ) : AEMeasurable (K n) P :=
    (hB.aemeasurable _).sub (hB.aemeasurable _)
  let J (n : ℕ) := (hKm n).mk (K n)
  have hJm (n : ℕ) : Measurable (J n) := (hKm n).measurable_mk
  have hJK (n : ℕ) : K n =ᵐ[P] J n := (hKm n).ae_eq_mk
  have hJi : iIndepFun J P :=
    (iIndepFun_of_antitone_times hB.hasIndepIncrements htAnti).congr hJK
  let m (n : ℕ) := MeasurableSpace.comap (J n) inferInstance
  let tail (n : ℕ) := ⨆ k ≥ n, m k
  let G (n : ℕ) (ω : Ω) := limsup (fun j : ℕ =>
    ∑ k ∈ Finset.range j, J (n + k) ω) atTop
  have hm (n : ℕ) : m n ≤ mΩ := measurable_iff_comap_le.mp (hJm n)
  have hGm (n : ℕ) : Measurable[tail n] (G n) := by
    apply Measurable.limsup
    intro j
    apply Finset.measurable_fun_sum
    intro k _
    exact measurable_iff_comap_le.mpr
      ((le_iSup (fun _ : n ≤ n+k => m (n+k)) (Nat.le_add_right n k)).trans
        (le_iSup (fun i => ⨆ _ : n ≤ i, m i) (n+k)))
  have hGe : ∀ᵐ ω ∂P, ∀ n, G n ω = B (t n) ω := by
    filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero, ae_all_iff.mpr hJK] with ω hcont hzero hEq n
    have hshift : Tendsto (fun j => t (n + j)) atTop (𝓝 (0 : ℝ≥0)) :=
      (tendsto_add_atTop_iff_nat n).mpr htZero |>.congr' (Eventually.of_forall fun j => by
        rw [Nat.add_comm j n])
    have hlim : Tendsto (fun j : ℕ => B (t n) ω - B (t (n+j)) ω)
        atTop (𝓝 (B (t n) ω)) := by
      simpa only [hzero, sub_zero, Function.comp_apply] using tendsto_const_nhds.sub ((hcont.tendsto _).comp hshift)
    have heq (j : ℕ) : (∑ k ∈ Finset.range j, J (n+k) ω) =
        B (t n) ω - B (t (n+j)) ω := by
      calc
        _ = ∑ k ∈ Finset.range j, (B (t (n+k)) ω - B (t (n+(k+1))) ω) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [← hEq (n+k)]
          change B (t (n+k)) ω - B (t ((n+k)+1)) ω = _
          rw [Nat.add_assoc]
        _ = _ := Finset.sum_range_sub' (fun k => B (t (n+k)) ω) j
    change limsup _ atTop = _
    rw [funext heq]
    exact hlim.limsup_eq
  let E (n : ℕ) : Set Ω := {ω | D * (t n : ℝ) < G n ω}
  have hEm (n : ℕ) : MeasurableSet[tail n] (E n) :=
    measurableSet_lt measurable_const (hGm n)
  let V (N : ℕ) := ⋃ n ≥ N, E n
  let H := ⋂ N, V N
  have hTailAnti : Antitone tail := by
    intro i j hij
    apply iSup_le
    intro k
    apply iSup_le
    intro hjk
    exact (le_iSup (fun _ : i ≤ k => m k) (hij.trans hjk)).trans
      (le_iSup (fun v => ⨆ _ : i ≤ v, m v) k)
  have hHtail : MeasurableSet[limsup m atTop] H := by
    rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro N
    change MeasurableSet[tail N] H
    have heq : H = ⋂ k : ℕ, ⋃ n ≥ N+k, E n := by
      ext ω
      simp only [H, V, mem_iInter, mem_iUnion]
      constructor
      · intro h k
        exact h (N+k)
      · intro h k
        obtain ⟨n, hn, he⟩ := h k
        exact ⟨n,(Nat.le_add_left k N).trans hn,he⟩
    rw [heq]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun hn => ?_
    exact hTailAnti ((Nat.le_add_right N k).trans hn) (E n) (hEm n)
  have hV (N : ℕ) : MeasurableSet (V N) := by
    refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun hn => ?_
    exact (iSup_le fun k => iSup_le fun _ => hm k) (E n) (hEm n)
  have hPA : 0 < gaussianReal 0 1 (Ioi (1 : ℝ)) := by
    by_contra! h
    have hz := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
      (nonpos_iff_eq_zero.mp h)
    simp only [Real.volume_Ioi, ENNReal.top_ne_zero] at hz
  have hSlope : ∀ᶠ n in atTop, D * (t n : ℝ) < Real.sqrt (t n : ℝ) := by
    have hZero : Tendsto (fun n => D * Real.sqrt (t n : ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_zero, Real.sqrt_zero, mul_zero, Function.comp_apply] using
        ((Real.continuous_sqrt.tendsto _).comp
          ((NNReal.continuous_coe.tendsto _).comp htZero)).const_mul D
    filter_upwards [hZero.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with n hn
    have hS := Real.sqrt_pos.2 (show 0 < (t n : ℝ) from htPos n)
    have h := mul_lt_mul_of_pos_right hn hS
    rwa [one_mul, mul_assoc, Real.mul_self_sqrt (t n).coe_nonneg] at h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hSlope
  have hLower (N : ℕ) : gaussianReal 0 1 (Ioi (1 : ℝ)) ≤ P (V N) := by
    let n := max N n₀
    have hS := Real.sqrt_pos.2 (show 0 < (t n : ℝ) from htPos n)
    have hGauss : HasLaw (fun ω => (Real.sqrt (t n : ℝ))⁻¹ * B (t n) ω)
        (gaussianReal 0 1) P := by
      simpa only [mul_one] using ((hB.smul (htPos n).ne').hasLaw_eval 1)
    rw [← hGauss.map_eq, Measure.map_apply_of_aemeasurable hGauss.aemeasurable measurableSet_Ioi]
    have hEq : P {ω | Real.sqrt (t n : ℝ) < B (t n) ω} =
        P {ω | Real.sqrt (t n : ℝ) < G n ω} := by
      apply measure_congr
      filter_upwards [hGe] with ω hω
      simp only [hω n, eq_self]
    have hp : (fun ω => (Real.sqrt (t n : ℝ))⁻¹ * B (t n) ω) ⁻¹' Ioi 1 =
        {ω | Real.sqrt (t n : ℝ) < B (t n) ω} := by
      ext ω
      simp only [mem_preimage, mem_Ioi, mem_ofPred_eq, ← div_eq_inv_mul]
      exact (lt_div_iff₀ hS).trans (by rw [one_mul])
    rw [hp, hEq]
    apply measure_mono
    intro ω hω
    exact mem_iUnion_of_mem n (mem_iUnion_of_mem (le_max_left N n₀)
      ((hn₀ n (le_max_right N n₀)).trans hω))
  have hVanti : Antitone V := by
    intro i j hij ω hω
    obtain ⟨n, hn, he⟩ : ∃ n ≥ j, ω ∈ E n := by
      simpa only [V, mem_iUnion, exists_prop] using hω
    exact mem_iUnion_of_mem n (mem_iUnion_of_mem (hij.trans hn) he)
  have hHne : P H ≠ 0 := by
    apply ne_of_gt (hPA.trans_le ?_)
    change _ ≤ P (⋂ N, V N)
    rw [hVanti.measure_iInter (fun N => (hV N).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact le_iInf hLower
  have hHone : P H = 1 :=
    (measure_zero_or_one_of_measurableSet_limsup_atTop hm hJi.iIndep hHtail).resolve_left hHne
  have hHm : MeasurableSet H := MeasurableSet.iInter hV
  have hEH : ∀ᵐ ω ∂P, ω ∈ H  :=
    (ae_mem_iff_measure_eq hHm.nullMeasurableSet).2 (hHone.trans measure_univ.symm)
  filter_upwards [hEH, hGe] with ω hω hG ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htZero.eventually (gt_mem_nhds hε))
  obtain ⟨n, hn, he⟩ : ∃ n ≥ N, ω ∈ E n := by
    exact by simpa only [V, mem_iUnion, exists_prop] using mem_iInter.mp hω N
  exact ⟨t n, htPos n, hN n hn, by simpa only [E, mem_ofPred_eq, hG n] using he⟩

/-- Brownian increments in both directions dominate any bounded-rate drift
arbitrarily close to the origin. -/
theorem brownian_origin_oscillates_against_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (D : ℝ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      (∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ D * (t : ℝ) < B t ω) ∧
      (∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ B t ω < -(D * (t : ℝ))) := by
  filter_upwards [brownian_origin_oscillation_above hB D,
    brownian_origin_oscillation_above hB.neg D] with ω hp hm ε hε
  obtain ⟨t, ht, htε, h⟩ := hm ε hε
  refine ⟨hp ε hε, t, ht, htε, ?_⟩
  change D * (t : ℝ) < -B t ω at h
  linarith only [h]

end InterlacingDiffusions.Stochastic
