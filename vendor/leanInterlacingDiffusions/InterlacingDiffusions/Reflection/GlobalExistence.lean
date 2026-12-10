module

public import InterlacingDiffusions.Reflection.FiniteHorizon
public import InterlacingDiffusions.Reflection.RegulatorUniqueness

/-! Global deterministic existence for walls that remain strictly separated
at every finite time. No endpoint assertion for collapsing walls is made. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

def prefixTime (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1

theorem le_prefixTime_ceil (t : ℝ≥0) : t ≤ prefixTime ⌈t⌉₊ :=
  (Nat.le_ceil t).trans (le_add_of_nonneg_right (by norm_num))

theorem lt_prefixTime_ceil (t : ℝ≥0) : t < prefixTime ⌈t⌉₊ :=
  (Nat.le_ceil t).trans_lt (lt_add_of_pos_right _ (by norm_num))

theorem stoppedContinuous_twice (f : C(ℝ≥0, ℝ)) {a b : ℝ≥0} (hab : a ≤ b) :
    stoppedContinuous (stoppedContinuous f b) a = stoppedContinuous f a := by
  ext t
  change f (min (min t a) b) = f (min t a)
  rw [min_eq_left ((min_le_right _ _).trans hab)]

theorem finitePrefix_compatibility {z l r : C(ℝ≥0, ℝ)}
    (F : ∀ n : ℕ, TwoWallSolution (stoppedContinuous z (prefixTime n))
      (stoppedContinuous l (prefixTime n)) (stoppedContinuous r (prefixTime n)))
    (hsep : ∀ t, l t < r t) (n m : ℕ) (t : ℝ≥0)
    (htn : t ≤ prefixTime n) (htm : t ≤ prefixTime m) :
    (F n).path t = (F m).path t ∧ (F n).lowerPush t = (F m).lowerPush t ∧
      (F n).upperPush t = (F m).upperPush t := by
  suffices hordered : ∀ n m : ℕ, n ≤ m → ∀ t, t ≤ prefixTime n →
      (F n).path t = (F m).path t ∧ (F n).lowerPush t = (F m).lowerPush t ∧
        (F n).upperPush t = (F m).upperPush t by
    rcases le_total n m with h | h
    · exact hordered n m h t htn
    · obtain ⟨hp, hL, hU⟩ := hordered m n h t htm
      exact ⟨hp.symm, hL.symm, hU.symm⟩
  intro n m hnm t ht
  have hnm' : prefixTime n ≤ prefixTime m := by
    dsimp [prefixTime]
    gcongr
  let R := ((F m).stopped (prefixTime n)).reframe
    (stoppedContinuous_twice z hnm') (stoppedContinuous_twice l hnm')
    (stoppedContinuous_twice r hnm')
  have hp := (F n).path_unique R
  have hk := (F n).regulators_unique R (fun s => hsep (min s (prefixTime n)))
  have hp' := congrArg (fun f : C(ℝ≥0, ℝ) => f t) hp
  have hL := congrArg (fun k : StieltjesFunction ℝ≥0 => k t) hk.1
  have hU := congrArg (fun k : StieltjesFunction ℝ≥0 => k t) hk.2
  change (F n).path t = (F m).path (min t (prefixTime n)) at hp'
  change (F n).lowerPush t = (F m).lowerPush (min t (prefixTime n)) at hL
  change (F n).upperPush t = (F m).upperPush (min t (prefixTime n)) at hU
  simpa only [min_eq_left ht] using And.intro hp' (And.intro hL hU)

def patchPrefixes (f : ℕ → ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := f ⌈t⌉₊ t

theorem patchPrefixes_eq (f : ℕ → ℝ≥0 → ℝ)
    (hcompat : ∀ n m t, t ≤ prefixTime n → t ≤ prefixTime m → f n t = f m t)
    (n : ℕ) {t : ℝ≥0} (ht : t ≤ prefixTime n) : patchPrefixes f t = f n t :=
  hcompat _ _ _ (le_prefixTime_ceil t) ht

theorem continuous_patchPrefixes (f : ℕ → ℝ≥0 → ℝ) (hc : ∀ n, Continuous (f n))
    (hcompat : ∀ n m t, t ≤ prefixTime n → t ≤ prefixTime m → f n t = f m t) :
    Continuous (patchPrefixes f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (hc ⌈t⌉₊).continuousAt.congr
  filter_upwards [Iio_mem_nhds (lt_prefixTime_ceil t)] with s hs
  exact (patchPrefixes_eq f hcompat _ hs.le).symm

theorem monotone_patchPrefixes (f : ℕ → ℝ≥0 → ℝ) (hm : ∀ n, Monotone (f n))
    (hcompat : ∀ n m t, t ≤ prefixTime n → t ≤ prefixTime m → f n t = f m t) :
    Monotone (patchPrefixes f) := by
  intro s t hst
  rw [patchPrefixes_eq f hcompat ⌈t⌉₊ (hst.trans (le_prefixTime_ceil t)),
    patchPrefixes_eq f hcompat ⌈t⌉₊ (le_prefixTime_ceil t)]
  exact hm _ hst

theorem stieltjes_restrict_eq_of_prefix (k k' : StieltjesFunction ℝ≥0) (T : ℝ≥0)
    (heq : ∀ t, t ≤ T → k t = k' t) :
    k.measure.restrict (Iic T) = k'.measure.restrict (Iic T) := by
  have hstop : stoppedStieltjes k T = stoppedStieltjes k' T :=
    StieltjesFunction.ext (fun t => heq _ (min_le_right _ _))
  rw [← stoppedStieltjes_measure, ← stoppedStieltjes_measure, hstop]

theorem measure_null_of_prefix_cover (μ : Measure ℝ≥0) (ν : ℕ → Measure ℝ≥0)
    {E : Set ℝ≥0} (hE : MeasurableSet E) (A : ℕ → Set ℝ≥0)
    (hμ : ∀ n, μ.restrict (Iic (prefixTime n)) = (ν n).restrict (Iic (prefixTime n)))
    (hsub : ∀ n, E ∩ Iic (prefixTime n) ⊆ A n) (hnull : ∀ n, ν n (A n) = 0) : μ E = 0 := by
  have hz (n : ℕ) : μ (E ∩ Iic (prefixTime n)) = 0 := by
    rw [← Measure.restrict_apply hE, hμ n, Measure.restrict_apply hE]
    exact measure_mono_null (hsub n) (hnull n)
  have hcover : E = ⋃ n : ℕ, E ∩ Iic (prefixTime n) := by
    ext t
    simp only [mem_iUnion, mem_inter_iff, mem_Iic]
    exact ⟨fun ht => ⟨⌈t⌉₊, ht, le_prefixTime_ceil t⟩, fun ⟨_, ht, _⟩ => ht⟩
  rw [hcover]
  exact measure_iUnion_null hz

/-- Glue an actual family of finite-prefix solutions using their proved uniqueness. -/
theorem exists_twoWallSolution_of_prefix_family (z l r : C(ℝ≥0, ℝ))
    (F : ∀ n : ℕ, TwoWallSolution (stoppedContinuous z (prefixTime n))
      (stoppedContinuous l (prefixTime n)) (stoppedContinuous r (prefixTime n)))
    (hsep : ∀ t, l t < r t) :
    Nonempty (TwoWallSolution z l r) := by
  have hC := finitePrefix_compatibility F hsep
  let X : ℝ≥0 → ℝ := patchPrefixes (fun n => (F n).path)
  let L : ℝ≥0 → ℝ := patchPrefixes (fun n => (F n).lowerPush)
  let U : ℝ≥0 → ℝ := patchPrefixes (fun n => (F n).upperPush)
  have hX n {t} (ht : t ≤ prefixTime n) : X t = (F n).path t :=
    patchPrefixes_eq _ (fun n m t hn hm => (hC n m t hn hm).1) n ht
  have hL n {t} (ht : t ≤ prefixTime n) : L t = (F n).lowerPush t :=
    patchPrefixes_eq _ (fun n m t hn hm => (hC n m t hn hm).2.1) n ht
  have hU n {t} (ht : t ≤ prefixTime n) : U t = (F n).upperPush t :=
    patchPrefixes_eq _ (fun n m t hn hm => (hC n m t hn hm).2.2) n ht
  have hcX : Continuous X := continuous_patchPrefixes _ (fun n => (F n).path.continuous)
    (fun n m t hn hm => (hC n m t hn hm).1)
  have hcL : Continuous L := continuous_patchPrefixes _ (fun n => (F n).continuous_lower)
    (fun n m t hn hm => (hC n m t hn hm).2.1)
  have hcU : Continuous U := continuous_patchPrefixes _ (fun n => (F n).continuous_upper)
    (fun n m t hn hm => (hC n m t hn hm).2.2)
  have hmL : Monotone L := monotone_patchPrefixes _ (fun n => (F n).lowerPush.mono)
    (fun n m t hn hm => (hC n m t hn hm).2.1)
  have hmU : Monotone U := monotone_patchPrefixes _ (fun n => (F n).upperPush.mono)
    (fun n m t hn hm => (hC n m t hn hm).2.2)
  let KL : StieltjesFunction ℝ≥0 := ⟨L, hmL, fun _ => hcL.continuousAt.continuousWithinAt⟩
  let KU : StieltjesFunction ℝ≥0 := ⟨U, hmU, fun _ => hcU.continuousAt.continuousWithinAt⟩
  have hμL n : KL.measure.restrict (Iic (prefixTime n)) =
      (F n).lowerPush.measure.restrict (Iic (prefixTime n)) :=
    stieltjes_restrict_eq_of_prefix KL (F n).lowerPush _ (fun t ht => hL n ht)
  have hμU n : KU.measure.restrict (Iic (prefixTime n)) =
      (F n).upperPush.measure.restrict (Iic (prefixTime n)) :=
    stieltjes_restrict_eq_of_prefix KU (F n).upperPush _ (fun t ht => hU n ht)
  have hcontactL : KL.measure {t | l t < X t} = 0 := by
    apply measure_null_of_prefix_cover KL.measure (fun n => (F n).lowerPush.measure)
      (isOpen_lt l.continuous hcX).measurableSet
      (fun n => {t | stoppedContinuous l (prefixTime n) t < (F n).path t}) hμL
    · intro n t ht
      change stoppedContinuous l (prefixTime n) t < (F n).path t
      have h := ht.1
      change l t < X t at h
      rw [hX n ht.2] at h
      change l (min t (prefixTime n)) < (F n).path t
      rw [min_eq_left (show t ≤ prefixTime n from ht.2)]
      exact h
    · exact fun n => (F n).lower_contact
  have hcontactU : KU.measure {t | X t < r t} = 0 := by
    apply measure_null_of_prefix_cover KU.measure (fun n => (F n).upperPush.measure)
      (isOpen_lt hcX r.continuous).measurableSet
      (fun n => {t | (F n).path t < stoppedContinuous r (prefixTime n) t}) hμU
    · intro n t ht
      change (F n).path t < stoppedContinuous r (prefixTime n) t
      have h := ht.1
      change X t < r t at h
      rw [hX n ht.2] at h
      change (F n).path t < r (min t (prefixTime n))
      rw [min_eq_left (show t ≤ prefixTime n from ht.2)]
      exact h
    · exact fun n => (F n).upper_contact
  refine ⟨{
    path := ⟨X, hcX⟩
    lowerPush := KL
    upperPush := KU
    continuous_lower := hcL
    continuous_upper := hcU
    lower_zero := ?_
    upper_zero := ?_
    decomposition := ?_
    lower_bound := ?_
    upper_bound := ?_
    lower_contact := hcontactL
    upper_contact := hcontactU }⟩
  · change L 0 = 0
    rw [hL 0 (by dsimp [prefixTime]; norm_num)]
    exact (F 0).lower_zero
  · change U 0 = 0
    rw [hU 0 (by dsimp [prefixTime]; norm_num)]
    exact (F 0).upper_zero
  · intro t
    change X t = z t + L t - U t
    have ht := le_prefixTime_ceil t
    rw [hX _ ht, hL _ ht, hU _ ht, (F _).decomposition]
    simp only [stoppedContinuous_apply, min_eq_left ht]
  · intro t
    change l t ≤ X t
    have ht := le_prefixTime_ceil t
    rw [hX _ ht]
    simpa only [stoppedContinuous_apply, min_eq_left ht] using (F ⌈t⌉₊).lower_bound t
  · intro t
    change X t ≤ r t
    have ht := le_prefixTime_ceil t
    rw [hX _ ht]
    simpa only [stoppedContinuous_apply, min_eq_left ht] using (F ⌈t⌉₊).upper_bound t

/-- Actual global existence when the continuous walls are strictly separated
at every finite time. Individual regulators may have unbounded total variation
over the unbounded time axis; no global finiteness assertion is imposed. -/
theorem exists_twoWallSolution_global (z l r : C(ℝ≥0, ℝ))
    (hsep : ∀ t, l t < r t) (hinitL : l 0 ≤ z 0) (hinitU : z 0 ≤ r 0) :
    Nonempty (TwoWallSolution z l r) := by
  apply exists_twoWallSolution_of_prefix_family z l r
    (fun n => Classical.choice (exists_twoWallSolution_on_prefix z l r (prefixTime n)
      (fun t _ => hsep t) hinitL hinitU)) hsep

end InterlacingDiffusions.Reflection
