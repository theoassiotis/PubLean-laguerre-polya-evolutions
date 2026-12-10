module

public import LaguerreEvolution.Internal.FiniteIntervalItoProcess
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic

/-! Weak maximal inequalities on arbitrary countable deterministic samples.
The finite-time order is produced by sorting, not assumed of the samples. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def sortedItoTime (s : Finset ℝ≥0) (k : ℕ) : ℝ≥0 :=
  if hk : k < s.card then s.orderEmbOfFin rfl ⟨k, hk⟩ else s.sup id

lemma sortedItoTime_mono (s : Finset ℝ≥0) : Monotone (sortedItoTime s) := by
  classical
  intro i j hij
  by_cases hi : i < s.card <;> by_cases hj : j < s.card
  · simp only [sortedItoTime, dite_eq_left hi, dite_eq_left hj]
    exact (s.orderEmbOfFin rfl).monotone hij
  · simp only [sortedItoTime, dite_eq_left hi, dite_eq_right hj]
    exact Finset.le_sup (f := id) (s.orderEmbOfFin_mem rfl ⟨i, hi⟩)
  · exact False.elim (hi (hij.trans_lt hj))
  · simp only [sortedItoTime, dite_eq_right hi, dite_eq_right hj, le_refl]

lemma sortedItoTime_mem (s : Finset ℝ≥0) {t : ℝ≥0} (ht : t ∈ s) :
    ∃ k < s.card, sortedItoTime s k = t := by
  have hr : t ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact ht
  obtain ⟨k, hk⟩ := hr
  exact ⟨k, k.isLt, by simpa only [sortedItoTime, dite_eq_left k.isLt] using hk⟩

def sampledItoFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (u : ℕ → ℝ≥0) (hu : Monotone u) : Filtration ℕ mΩ :=
  ⟨fun n => ℱ (u n), fun _ _ h => ℱ.mono (hu h), fun n => ℱ.le (u n)⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma finite_martingale_maximal (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M ℱ P) (s : Finset ℝ≥0) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ t ∈ s, (ε : ℝ) ≤ ‖M t ω‖} ≤
      ENNReal.ofReal (∫ ω, ‖M (s.sup id) ω‖ ∂P) := by
  classical
  let u := sortedItoTime s
  let 𝒢 := sampledItoFiltration ℱ u (sortedItoTime_mono s)
  have hnorm := realMartingale_norm_submartingale ℱ M hM
  have hsub : Submartingale (fun n ω => ‖M (u n) ω‖) 𝒢 P :=
    ⟨fun n => hnorm.stronglyMeasurable (u n),
      fun i j hij => hnorm.2.1 _ _ (sortedItoTime_mono s hij), fun n => hnorm.integrable (u n)⟩
  have hmax := maximal_ineq hsub (fun _ _ => norm_nonneg _) (ε := ε) s.card
  have hsubset : {ω | ∃ t ∈ s, (ε : ℝ) ≤ ‖M t ω‖} ⊆
      {ω | (ε : ℝ) ≤ (Finset.range (s.card + 1)).sup' Finset.nonempty_range_add_one
        (fun k => ‖M (u k) ω‖)} := by
    rintro ω ⟨t, ht, hε⟩
    obtain ⟨k, hk, hkt⟩ := sortedItoTime_mem s ht
    apply hε.trans
    rw [← hkt]
    exact Finset.le_sup' (fun k => ‖M (u k) ω‖) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))
  calc
    _ ≤ (ε : ℝ≥0∞) * P {ω | (ε : ℝ) ≤
        (Finset.range (s.card + 1)).sup' Finset.nonempty_range_add_one (fun k => ‖M (u k) ω‖)} :=
      by gcongr
    _ ≤ _ := hmax.trans (ENNReal.ofReal_le_ofReal (by
      have hu : u s.card = s.sup id := by simp only [u, sortedItoTime, lt_self_iff_false, dite_false]
      rw [hu]
      exact setIntegral_le_integral ((hM.integrable (s.sup id)).norm)
        (Filter.Eventually.of_forall fun ω => norm_nonneg (M (s.sup id) ω))))

lemma countable_martingale_maximal (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M ℱ P) (R : ℝ) (hR : ∀ t, (∫ ω, ‖M t ω‖ ∂P) ≤ R)
    (u : ℕ → ℝ≥0) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ n, (ε : ℝ) ≤ ‖M (u n) ω‖} ≤ ENNReal.ofReal R := by
  classical
  let A : ℕ → Set Ω := fun N => {ω | ∃ n ≤ N, (ε : ℝ) ≤ ‖M (u n) ω‖}
  have hmono : Monotone A := by
    intro N K hNK ω
    rintro ⟨n, hn, hε⟩
    exact ⟨n, hn.trans hNK, hε⟩
  have heq : {ω | ∃ n, (ε : ℝ) ≤ ‖M (u n) ω‖} = ⋃ N, A N := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, A]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, n, le_rfl, hn⟩
    · rintro ⟨N, n, _, hn⟩; exact ⟨n, hn⟩
  rw [heq, hmono.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro N
  have hset : A N = {ω | ∃ t ∈ (Finset.range (N + 1)).image u, (ε : ℝ) ≤ ‖M t ω‖} := by
    ext ω
    simp only [A, mem_ofPred_eq, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff,
      exists_exists_and_eq_and]
  rw [hset]
  exact (finite_martingale_maximal ℱ M hM _ ε).trans (ENNReal.ofReal_le_ofReal (hR _))

end LaguerreGeneral.Internal
