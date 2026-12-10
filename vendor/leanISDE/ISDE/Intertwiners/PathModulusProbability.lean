import ISDE.Intertwiners.PathObservableModulus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Convert uniform stopped-window bounds into an ordinary modulus of
continuity bound. An interval with many exits must contain many short
waiting times. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators Classical ENNReal NNReal ProbabilityTheory Topology

namespace ISDE

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetrizableSpace E] [SecondCountableTopology E]

theorem measurable_pathTestExitTimes (g : C(E, ℝ)) (ε : ℝ) (C : Time) (j : ℕ) :
    Measurable (pathTestExitTimes g ε C j) :=
  WithTop.measurable_untopA.comp (isStoppingTime_pathTestExitTimes g ε C j).measurable'

theorem measurableSet_pathShortExitEvent (g : C(E, ℝ)) (ε : ℝ) (T C δ : Time) (j : ℕ) :
    MeasurableSet (pathShortExitEvent g ε T C δ j) := by
  have hj := measurable_pathTestExitTimes g ε C j
  have hj' := measurable_pathTestExitTimes g ε C (j+1)
  have hm : Measurable (fun p : Path E => pathTestExitTimes g ε C (j+1) p - pathTestExitTimes g ε C j p) :=
    hj'.sub hj
  exact (hj measurableSet_Iic).inter (hm measurableSet_Iic)

/-- A short recursive exit before the cap is detected by a genuine change
of the stopped test in the specified time window. -/
theorem measure_pathShortExitEvent_le_of_stopped (μ : Measure (Path E)) (g : C(E, ℝ))
    {ε : ℝ} (hε : 0 < ε) (T C δ : Time) (hC : T+δ < C) (r : ℝ≥0∞)
    (h : ∀ τ : Path E → Time, IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)) →
      μ {p | ∃ v ≤ δ, ε/2 < ‖g (p (τ p+v)) - g (p (τ p))‖} ≤ r) (j : ℕ) :
    μ (pathShortExitEvent g ε T C δ j) ≤ r := by
  let τ := pathTestExitTimes g ε C j
  let τ' := pathTestExitTimes g ε C (j+1)
  apply le_trans (measure_mono ?_) (h τ (isStoppingTime_pathTestExitTimes g ε C j))
  rintro p ⟨hT,hd⟩
  have hm : τ p ≤ τ' p := monotone_pathTestExitTimes g hε C p (Nat.le_succ j)
  have he : τ p + (τ' p - τ p) = τ' p := add_tsub_cancel_of_le hm
  have hle : τ' p ≤ T+δ := by
    rw [← he]
    exact add_le_add hT hd
  refine ⟨τ' p-τ p,hd,?_⟩
  rw [he]
  change ε/2 < ‖g (p (pathTestExitTime g ε C τ p)) - g (p (τ p))‖
  rw [norm_at_pathTestExitTime g hε C τ p (hle.trans_lt hC)]
  linarith

private theorem manyExits_le_two_mul_shortCount (g : C(E, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (T C δ : Time) (hδ : 0 < δ) (N : ℕ) (hN : 2*(T:ℝ) ≤ (N:ℝ)*(δ:ℝ))
    (p : Path E) (hp : pathTestExitTimes g ε C N p ≤ T) :
    N ≤ 2 * ((Finset.range N).filter (fun j => p ∈ pathShortExitEvent g ε T C δ j)).card := by
  classical
  let u (j : ℕ) := pathTestExitTimes g ε C j p
  let S := (Finset.range N).filter (fun j => p ∈ pathShortExitEvent g ε T C δ j)
  let L := (Finset.range N).filter (fun j => p ∉ pathShortExitEvent g ε T C δ j)
  have hm := monotone_pathTestExitTimes g hε C p
  have hmem {j : ℕ} (hj : j ∈ L) : (δ:ℝ) ≤ (u (j+1):ℝ)-(u j:ℝ) := by
    rcases Finset.mem_filter.mp hj with ⟨hRange,hLong⟩
    have hTj : u j ≤ T := (hm (Finset.mem_range.mp hRange).le).trans hp
    have hd : δ ≤ u (j+1)-u j := le_of_lt (lt_of_not_ge (fun hle => hLong ⟨hTj,hle⟩))
    have hreal : (δ:ℝ) ≤ ((u (j+1)-u j : Time):ℝ) := by exact_mod_cast hd
    rwa [NNReal.coe_sub (hm (Nat.le_succ j))] at hreal
  have hLong : (δ:ℝ)*(L.card:ℝ) ≤ (T:ℝ) := by
    calc
      _ = ∑ _j ∈ L, (δ:ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ L, ((u (j+1):ℝ)-(u j:ℝ)) := Finset.sum_le_sum fun _ hj => hmem hj
      _ ≤ ∑ j ∈ Finset.range N, ((u (j+1):ℝ)-(u j:ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ =>
          sub_nonneg.mpr (by exact_mod_cast hm (Nat.le_succ j)))
      _ = (u N:ℝ) - (u 0:ℝ) := Finset.sum_range_sub (fun j => (u j:ℝ)) N
      _ ≤ (T:ℝ) := by
        have hu : (u 0:ℝ) = 0 := rfl
        rw [hu,sub_zero]
        exact_mod_cast hp
  have hcard : S.card + L.card = N := by
    simpa only [S,L,Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range N)
        (p := fun j => p ∈ pathShortExitEvent g ε T C δ j)
  have hcard' : (S.card:ℝ) + (L.card:ℝ) = N := by exact_mod_cast hcard
  have hδ' : 0 < (δ:ℝ) := by exact_mod_cast hδ
  have hT' : (T:ℝ) ≤ (δ:ℝ)*((N:ℝ)/2) := by linarith
  have hL : (L.card:ℝ) ≤ (N:ℝ)/2 := le_of_mul_le_mul_left (hLong.trans hT') hδ'
  have hS : (N:ℝ) ≤ 2 * (S.card:ℝ) := by linarith
  exact_mod_cast hS

/-- For sufficiently many exits before `T`, at least half of the waiting
times must be short. A uniform probability bound for each short waiting
time therefore bounds the probability of many exits. -/
theorem measure_many_pathTestExits_le (μ : Measure (Path E)) (g : C(E, ℝ))
    {ε : ℝ} (hε : 0 < ε) (T C δ : Time) (hδ : 0 < δ) (N : ℕ) (hN : 0 < N)
    (hLarge : 2*(T:ℝ) ≤ (N:ℝ)*(δ:ℝ)) (r : ℝ≥0∞)
    (hr : ∀ j < N, μ (pathShortExitEvent g ε T C δ j) ≤ r) :
    μ {p | pathTestExitTimes g ε C N p ≤ T} ≤ 2*r := by
  classical
  let A := {p | pathTestExitTimes g ε C N p ≤ T}
  let B (j : ℕ) := pathShortExitEvent g ε T C δ j
  let I (j : ℕ) : Path E → ℝ≥0∞ := (B j).indicator (fun _ => 1)
  have hA : MeasurableSet A := measurableSet_le (measurable_pathTestExitTimes g ε C N) measurable_const
  have hB (j : ℕ) : MeasurableSet (B j) := measurableSet_pathShortExitEvent g ε T C δ j
  have hI (j : ℕ) : Measurable (I j) := measurable_const.indicator (hB j)
  have hcount (p : Path E) : ∑ j ∈ Finset.range N, I j p =
      (((Finset.range N).filter (fun j => p ∈ B j)).card : ℝ≥0∞) := by
    simp [I, Set.indicator, Finset.sum_filter, Finset.sum_const]
  have hb (p : Path E) : A.indicator (fun _ => (N:ℝ≥0∞)) p ≤
      2 * ∑ j ∈ Finset.range N, I j p := by
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem hp, hcount]
      exact_mod_cast manyExits_le_two_mul_shortCount g hε T C δ hδ N hLarge p hp
    · rw [Set.indicator_of_notMem hp]
      exact zero_le
  have h := lintegral_mono (μ := μ) hb
  rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ (fun j _ => hI j)] at h
  have hIt (j : ℕ) : (∫⁻ p, I j p ∂μ) = μ (B j) := by
    simp [I, lintegral_indicator (hB j), Measure.restrict_apply]
  simp_rw [hIt] at h
  have hSum : ∑ j ∈ Finset.range N, μ (B j) ≤ (N:ℝ≥0∞)*r := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun j hj => hr j (Finset.mem_range.mp hj))
  have hMul : (N:ℝ≥0∞) * μ A ≤ (N:ℝ≥0∞) * (2*r) := by
    calc
      _ ≤ 2 * ∑ j ∈ Finset.range N, μ (B j) := by simpa [mul_comm] using h
      _ ≤ 2 * ((N:ℝ≥0∞)*r) := by gcongr
      _ = _ := by ac_rfl
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hN.ne') (by simp)).mp hMul

/-- Two control scales for stopped changes bound the ordinary modulus, at
the finer scale. The coarse scale controls the number of exits and the fine
scale controls pairs of exits that are close. -/
theorem measure_pathOscillationEvent_le_of_stopped (μ : Measure (Path E)) (g : C(E, ℝ))
    {ε : ℝ} (hε : 0 < ε) (T C δ₀ δ₁ : Time) (hδ₀ : 0 < δ₀)
    (hC₀ : T+δ₀ < C) (hC₁ : T+δ₁ < C) (N : ℕ) (hN : 0 < N)
    (hLarge : 2*(T:ℝ) ≤ (N:ℝ)*(δ₀:ℝ)) (r₀ r₁ : ℝ≥0∞)
    (h₀ : ∀ τ : Path E → Time, IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)) →
      μ {p | ∃ v ≤ δ₀, ε/2 < ‖g (p (τ p+v)) - g (p (τ p))‖} ≤ r₀)
    (h₁ : ∀ τ : Path E → Time, IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)) →
      μ {p | ∃ v ≤ δ₁, ε/2 < ‖g (p (τ p+v)) - g (p (τ p))‖} ≤ r₁) :
    μ (pathOscillationEvent g T δ₁ (3*ε)) ≤ 2*r₀ + (N:ℝ≥0∞)*r₁ := by
  have h0 := measure_many_pathTestExits_le μ g hε T C δ₀ hδ₀ N hN hLarge r₀
    (fun j _ => measure_pathShortExitEvent_le_of_stopped μ g hε T C δ₀ hC₀ r₀ h₀ j)
  have h1 (j : ℕ) := measure_pathShortExitEvent_le_of_stopped μ g hε T C δ₁ hC₁ r₁ h₁ j
  refine (measure_mono (pathOscillationEvent_subset_exitEvents g hε T C δ₁ N)).trans
    ((measure_union_le _ _).trans (add_le_add h0 ?_))
  calc
    _ ≤ ∑ j ∈ Finset.range N, μ (pathShortExitEvent g ε T C δ₁ j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range N, r₁ := Finset.sum_le_sum fun j _ => h1 j
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

end ISDE
