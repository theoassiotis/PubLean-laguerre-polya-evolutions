module

public import LaguerreEvolution.Internal.SimpleItoSum
public import LaguerreEvolution.Internal.BrownianIntervalIntegral
import Mathlib.Tactic

/-! Finite simple Itô integration at every nonnegative time, relative to a
given filtered Brownian driver. No Brownian or Jacobi process is constructed. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace LaguerreGeneral.Internal

noncomputable def simpleItoProcess {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) (r : ℝ≥0) : Ω → ℝ :=
  fun ω => ∑ i ∈ Finset.range N, brownianIntervalIntegral B (t i) (t (i + 1)) (ξ i) r ω

lemma simpleItoProcess_add {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0)
    (ξ η : ℕ → Ω → ℝ) (N : ℕ) :
    simpleItoProcess B t (ξ + η) N = simpleItoProcess B t ξ N + simpleItoProcess B t η N := by
  funext r ω
  simp only [simpleItoProcess, brownianIntervalIntegral, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma simpleItoProcess_smul {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0)
    (c : ℝ) (ξ : ℕ → Ω → ℝ) (N : ℕ) :
    simpleItoProcess B t (c • ξ) N = c • simpleItoProcess B t ξ N := by
  funext r ω
  simp only [simpleItoProcess, brownianIntervalIntegral, Pi.smul_apply, smul_eq_mul,
    mul_assoc, Finset.mul_sum]

set_option backward.isDefEq.respectTransparency false in
lemma simpleItoProcess_terminal {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ξ : ℕ → Ω → ℝ) (N : ℕ) (r : ℝ≥0) (hr : t N ≤ r) :
    simpleItoProcess B t ξ N r = simpleItoSum B t ξ N := by
  funext ω
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i < N := Finset.mem_range.mp hi
  simp only [brownianIntervalIntegral, min_eq_right ((ht (Nat.succ_le_of_lt hin)).trans hr),
    min_eq_right ((ht hin.le).trans hr)]

lemma simpleItoProcess_zero {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) : simpleItoProcess B t ξ 0 = 0 := by
  funext r ω
  exact Finset.sum_range_zero _

set_option backward.isDefEq.respectTransparency false in
lemma simpleItoProcess_zero_time {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) : simpleItoProcess B t ξ N 0 = 0 := by
  funext ω
  change (∑ i ∈ Finset.range N, ξ i ω * (B (min (0 : ℝ≥0) (t (i + 1))) ω -
    B (min (0 : ℝ≥0) (t i)) ω)) = 0
  apply Finset.sum_eq_zero
  intro i _
  rw [min_eq_left (show (0 : ℝ≥0) ≤ t (i + 1) from bot_le),
    min_eq_left (show (0 : ℝ≥0) ≤ t i from bot_le), sub_self, mul_zero]

lemma simpleItoProcess_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i)) (hξ2 : ∀ i, MemLp (ξ i) 2 P)
    (hind : ∀ s u, s ≤ u →
      Indep (MeasurableSpace.comap (fun ω => B u ω - B s ω) inferInstance) (ℱ s) P)
    (N : ℕ) (r : ℝ≥0) : MemLp (simpleItoProcess B t ξ N r) 2 P := by
  exact memLp_finsetSum (Finset.range N) fun i _ =>
    brownianIntervalIntegral_memLp_two hB ℱ (t i) (t (i + 1)) (ht i.le_succ)
      (ξ i) (hξ i) (hξ2 i) hind r

set_option backward.isDefEq.respectTransparency false in
lemma simpleItoProcess_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i)) (hξ2 : ∀ i, MemLp (ξ i) 2 P)
    (hind : ∀ s u, s ≤ u →
      Indep (MeasurableSpace.comap (fun ω => B u ω - B s ω) inferInstance) (ℱ s) P)
    (N : ℕ) : Martingale (simpleItoProcess B t ξ N) ℱ P := by
  induction N with
  | zero =>
    rw [simpleItoProcess_zero]
    exact martingale_zero ℝ ℱ P
  | succ N ih =>
    have heq : simpleItoProcess B t ξ (N + 1) = simpleItoProcess B t ξ N +
        brownianIntervalIntegral B (t N) (t (N + 1)) (ξ N) := by
      funext r ω
      exact Finset.sum_range_succ ..
    rw [heq]
    exact ih.add (brownianIntervalIntegral_martingale hB ℱ hBadp (t N) (t (N + 1))
      (ht N.le_succ) (ξ N) (hξ N) (hξ2 N) hind)

lemma simpleItoProcess_continuous_paths {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (N : ℕ) :
    ∀ᵐ ω ∂P, Continuous (fun r => simpleItoProcess B t ξ N r ω) := by
  filter_upwards [hB.cont] with ω hω
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((hω.comp (continuous_id.min continuous_const)).sub
    (hω.comp (continuous_id.min continuous_const)))

set_option backward.isDefEq.respectTransparency false in
lemma simpleItoProcess_isometry {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i)) (hξ2 : ∀ i, MemLp (ξ i) 2 P)
    (hind : ∀ s u, s ≤ u →
      Indep (MeasurableSpace.comap (fun ω => B u ω - B s ω) inferInstance) (ℱ s) P)
    (N : ℕ) (r : ℝ≥0) :
    (∫ ω, (simpleItoProcess B t ξ N r ω) ^ 2 ∂P) =
      ∑ i ∈ Finset.range N, (((min r (t (i + 1)) : ℝ≥0) : ℝ) - ((min r (t i) : ℝ≥0) : ℝ)) * ∫ ω, ξ i ω ^ 2 ∂P := by
  classical
  let τ : ℕ → ℝ≥0 := fun i => min r (t i)
  let η : ℕ → Ω → ℝ := fun i => if t i ≤ r then ξ i else 0
  have hτ : Monotone τ := fun _ _ hij => min_le_min le_rfl (ht hij)
  have hη (i) : StronglyMeasurable[ℱ (τ i)] (η i) := by
    by_cases hi : t i ≤ r
    · change StronglyMeasurable[ℱ (min r (t i))] (if t i ≤ r then ξ i else 0)
      rw [ite_eq_left hi, min_eq_right hi]
      exact hξ i
    · simp only [η, ite_eq_right hi]
      exact stronglyMeasurable_zero
  have hη2 (i) : MemLp (η i) 2 P := by
    by_cases hi : t i ≤ r
    · simpa only [η, ite_eq_left hi] using hξ2 i
    · simp only [η, ite_eq_right hi]
      exact MemLp.zero
  have heq : simpleItoProcess B t ξ N r = simpleItoSum B τ η N := by
    funext ω
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : t i ≤ r
    · simp only [brownianIntervalIntegral, η, τ, ite_eq_left hi]
    · have hri : r ≤ t i := le_of_not_ge hi
      have hri' : r ≤ t (i + 1) := hri.trans (ht i.le_succ)
      simp only [brownianIntervalIntegral, η, τ, ite_eq_right hi, min_eq_left hri, min_eq_left hri',
        sub_self, mul_zero, Pi.zero_apply]
  rw [heq, simpleItoSum_isometry hB ℱ hBadp τ hτ η hη hη2
    (fun i => hind (τ i) (τ (i + 1)) (hτ i.le_succ)) N]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : t i ≤ r
  · simp only [η, τ, ite_eq_left hi]
  · have hri : r ≤ t i := le_of_not_ge hi
    have hri' : r ≤ t (i + 1) := hri.trans (ht i.le_succ)
    simp only [τ, min_eq_left hri, min_eq_left hri', sub_self, zero_mul]

lemma simpleItoProcess_integral_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i)) (hξ2 : ∀ i, MemLp (ξ i) 2 P)
    (hind : ∀ s u, s ≤ u →
      Indep (MeasurableSpace.comap (fun ω => B u ω - B s ω) inferInstance) (ℱ s) P)
    (N : ℕ) (r : ℝ≥0) : (∫ ω, simpleItoProcess B t ξ N r ω ∂P) = 0 := by
  have h := (simpleItoProcess_martingale hB ℱ hBadp t ht ξ hξ hξ2 hind N).setIntegral_eq
    (show (0 : ℝ≥0) ≤ r from bot_le) (s := Set.univ) MeasurableSet.univ
  simpa only [setIntegral_univ, simpleItoProcess_zero_time, Pi.zero_apply, integral_zero] using h.symm

end LaguerreGeneral.Internal
