import ISDE.HuaPickrellEquilibriumLift
import ISDE.Intertwiners.SignedOrbitalEmbedding
import Mathlib.Data.Fintype.CardEmbedding
import OrbitalBeta.Foundations.OVPointConfiguration

/-! The deterministic factorial-statistic limit for the normalized signed
rows of the Hua–Pickrell equilibrium. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations

private def headLabel (m : ℕ) : Fin m ⊕ Fin m ↪ ℕ ⊕ ℕ where
  toFun := Sum.map Fin.val Fin.val
  inj' := Sum.map_injective.mpr ⟨Fin.val_injective, Fin.val_injective⟩

private theorem mem_range_headLabel (m : ℕ) (i : ℕ ⊕ ℕ) :
    i ∈ range (headLabel m) ↔ Sum.elim (· < m) (· < m) i := by
  cases i with
  | inl i =>
      constructor
      · rintro ⟨j, hj⟩
        cases j with
        | inl j => exact (Sum.inl.inj hj) ▸ j.isLt
        | inr j => cases hj
      · intro hi
        exact ⟨Sum.inl ⟨i, hi⟩, rfl⟩
  | inr i =>
      constructor
      · rintro ⟨j, hj⟩
        cases j with
        | inl j => cases hj
        | inr j => exact (Sum.inr.inj hj) ▸ j.isLt
      · intro hi
        exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩

private noncomputable def headTuple (k m : ℕ) :
    (Fin k ↪ (Fin m ⊕ Fin m)) ↪ (Fin k ↪ (ℕ ⊕ ℕ)) where
  toFun e := e.trans (headLabel m)
  inj' := by
    intro e e' h
    ext i
    exact (headLabel m).injective (congrArg (fun a : Fin k ↪ (ℕ ⊕ ℕ) => a i) h)

private theorem mem_range_headTuple {k m : ℕ} (e : Fin k ↪ (ℕ ⊕ ℕ)) :
    e ∈ range (headTuple k m) ↔ ∀ j, e j ∈ range (headLabel m) := by
  constructor
  · rintro ⟨e, rfl⟩ j
    exact ⟨e j, rfl⟩
  · intro h
    choose p hp using h
    let e' : Fin k ↪ (Fin m ⊕ Fin m) :=
      ⟨p, fun i j h => e.injective (by simpa only [hp i, hp j] using congrArg (headLabel m) h)⟩
    refine ⟨e', ?_⟩
    ext i
    exact hp i

/-- Outside one fixed finite head, the rows of a convergent sequence of
enhanced states lie in an arbitrarily small neighborhood of zero. -/
private theorem eventually_small_signed_tail {u : ℕ → Omega} {ω : Omega}
    (h : Tendsto u atTop (𝓝 ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, (∀ i ∉ range (headLabel m), |huaPickrellSignedPoint ω i| < ε) ∧
      ∀ᶠ n in atTop, ∀ i ∉ range (headLabel m), |huaPickrellSignedPoint (u n) i| < ε := by
  obtain ⟨mp, hpω, hp⟩ := exists_uniform_small_ordered_tail
    (fun n => (u n).plus_nonneg) (fun n => (u n).plus_antitone) ω.plus_nonneg ω.plus_antitone
    (tendsto_zero_of_nonneg_square_summable ω.plus_nonneg ω.plus_sq_summable)
    (fun i => (continuous_alphaPlus_eval i).continuousAt.tendsto.comp h) ε hε
  obtain ⟨mm, hmω, hm⟩ := exists_uniform_small_ordered_tail
    (fun n => (u n).minus_nonneg) (fun n => (u n).minus_antitone) ω.minus_nonneg ω.minus_antitone
    (tendsto_zero_of_nonneg_square_summable ω.minus_nonneg ω.minus_sq_summable)
    (fun i => (continuous_alphaMinus_eval i).continuousAt.tendsto.comp h) ε hε
  use max mp mm
  have split (X : Omega) (p : ∀ i, mp ≤ i → |X.alphaPlus i| < ε)
      (q : ∀ i, mm ≤ i → |X.alphaMinus i| < ε) :
      ∀ i ∉ range (headLabel (max mp mm)), |huaPickrellSignedPoint X i| < ε := by
    intro i hi
    rw [mem_range_headLabel] at hi
    cases i with
    | inl i => exact p i ((le_max_left _ _).trans (Nat.le_of_not_lt hi))
    | inr i =>
      simpa only [huaPickrellSignedPoint, Sum.elim_inr, abs_neg] using
        q i ((le_max_right _ _).trans (Nat.le_of_not_lt hi))
  refine ⟨split ω hpω hmω, ?_⟩
  filter_upwards [hp, hm] with n hn hn'
  exact split (u n) hn hn'

private theorem continuous_signedPoint (i : ℕ ⊕ ℕ) :
    Continuous (fun w => huaPickrellSignedPoint w i) := by
  cases i with
  | inl i => exact continuous_alphaPlus_eval i
  | inr i => exact (continuous_alphaMinus_eval i).neg

/-- Continuous factorial tests vanishing when any coordinate is near zero
converge under the enhanced topology. One finite head suffices for the limit
and all late rows. -/
theorem tendsto_huaPickrellFactorialStatistic {k : ℕ} {u : ℕ → Omega} {ω : Omega}
    (h : Tendsto u atTop (𝓝 ω)) (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Continuous f)
    (hzero : ∃ ε > 0, ∀ y, (∃ j, |y j| < ε) → f y = 0) :
    Tendsto (fun n => huaPickrellFactorialStatistic f (u n)) atTop
      (𝓝 (huaPickrellFactorialStatistic f ω)) := by
  classical
  obtain ⟨ε, hε, hzero⟩ := hzero
  obtain ⟨m, hmω, hm⟩ := eventually_small_signed_tail h hε
  have hpunct (y : Fin k → ℝ) :
      {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}.indicator f y = f y := by
    by_cases hy : y ∈ {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}
    · exact indicator_of_mem hy _
    · obtain ⟨j, hj⟩ := not_forall.mp (show ¬ ∀ j, y j ∈ huaPickrellPointSpace from hy)
      have hj : y j = 0 := not_ne_iff.mp hj
      exact (indicator_of_notMem hy _).trans (hzero y ⟨j, by simpa only [hj, abs_zero]⟩).symm
  let T := Finset.univ.map (headTuple k m)
  have heq (x : Omega) (hx : ∀ i ∉ range (headLabel m), |huaPickrellSignedPoint x i| < ε) :
      huaPickrellFactorialStatistic f x = ∑ e ∈ T, f (fun j => huaPickrellSignedPoint x (e j)) := by
    simp only [huaPickrellFactorialStatistic, hpunct]
    apply tsum_eq_sum
    intro e he
    have hr : e ∉ range (headTuple k m) := by
      simpa only [T, Finset.mem_map, Finset.mem_univ, true_and, mem_range] using he
    obtain ⟨j, hj⟩ := not_forall.mp (mt (mem_range_headTuple e).mpr hr)
    exact hzero _ ⟨j, hx (e j) hj⟩
  rw [heq ω hmω]
  apply (tendsto_finsetSum T (fun e _ => (hf.tendsto _).comp ?_)).congr'
  · filter_upwards [hm] with n hn
    exact (heq (u n) hn).symm
  · exact tendsto_pi_nhds.mpr (fun j => ((continuous_signedPoint (e j)).tendsto ω).comp h)

private noncomputable def nonzeroLabel (n : ℕ) (b : Row (n + 1)) (j : Fin (n + 1)) : ℕ ⊕ ℕ :=
  if 0 < b.val j then Sum.inl j.val else Sum.inr j.rev.val

private theorem signedPoint_nonzeroLabel (n : ℕ) (b : Row (n + 1)) (j : Fin (n + 1)) :
    huaPickrellSignedPoint (embedOrbitalRow n b) (nonzeroLabel n b j) =
      b.val j / (n + 1 : ℕ) := by
  unfold nonzeroLabel
  split_ifs with hj
  · simp only [huaPickrellSignedPoint, Sum.elim_inl, embedOrbitalRow_alphaPlus,
      dite_eq_left j.isLt, max_eq_left hj.le, Fin.eta]
  · have hi : (⟨n - j.rev.val, by omega⟩ : Fin (n + 1)) = j := by
      apply Fin.ext
      simp [Fin.val_rev]
      omega
    have hj' := neg_nonneg.mpr (le_of_not_gt hj)
    simp only [huaPickrellSignedPoint, Sum.elim_inr, embedOrbitalRow_alphaMinus,
      dite_eq_left j.rev.isLt, hi, max_eq_left hj', neg_div, neg_neg]

private noncomputable def nonzeroLabelEquiv (n : ℕ) (b : Row (n + 1)) :
    {j : Fin (n + 1) // b.val j / (n + 1 : ℕ) ≠ 0} ≃
      {i : ℕ ⊕ ℕ // huaPickrellSignedPoint (embedOrbitalRow n b) i ≠ 0} := by
  let f (j : {j : Fin (n + 1) // b.val j / (n + 1 : ℕ) ≠ 0}) :
      {i : ℕ ⊕ ℕ // huaPickrellSignedPoint (embedOrbitalRow n b) i ≠ 0} :=
    ⟨nonzeroLabel n b j, by rw [signedPoint_nonzeroLabel]; exact j.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    have hval := congrArg Subtype.val h
    change nonzeroLabel n b i.val = nonzeroLabel n b j.val at hval
    unfold nonzeroLabel at hval
    apply Subtype.ext
    by_cases hi : 0 < b.val i.val <;> by_cases hj : 0 < b.val j.val
    · simp only [if_pos hi, if_pos hj, Sum.inl.injEq] at hval
      exact Fin.ext hval
    · simp [hi, hj] at hval
    · simp [hi, hj] at hval
    · simp only [if_neg hi, if_neg hj, Sum.inr.injEq] at hval
      exact Fin.rev_injective (Fin.ext hval)
  · rintro ⟨i, hi⟩
    cases i with
    | inl k =>
      change (embedOrbitalRow n b).alphaPlus k ≠ 0 at hi
      rw [embedOrbitalRow_alphaPlus] at hi
      split_ifs at hi with hk
      · let j : Fin (n + 1) := ⟨k, hk⟩
        have hj : 0 < b.val j := by
          by_contra! h
          exact hi (by simp [j, max_eq_right h])
        refine ⟨⟨j, div_ne_zero hj.ne' (by positivity)⟩, Subtype.ext ?_⟩
        simp [f, nonzeroLabel, hj, j]
      · exact (hi rfl).elim
    | inr k =>
      change -(embedOrbitalRow n b).alphaMinus k ≠ 0 at hi
      have hi' : (embedOrbitalRow n b).alphaMinus k ≠ 0 :=
        fun h => hi (by rw [h, neg_zero])
      rw [embedOrbitalRow_alphaMinus] at hi'
      split_ifs at hi' with hk
      · let j : Fin (n + 1) := ⟨n - k, by omega⟩
        have hj : b.val j < 0 := by
          by_contra! h
          exact hi' (by simp [j, max_eq_right (neg_nonpos.mpr h)])
        refine ⟨⟨j, div_ne_zero hj.ne (by positivity)⟩, Subtype.ext ?_⟩
        have hjr : j.rev.val = k := by
          simp [j, Fin.val_rev]
          omega
        change nonzeroLabel n b j = Sum.inr k
        rw [nonzeroLabel, if_neg (not_lt.mpr hj.le), hjr]
      · exact (hi' rfl).elim

private theorem nonzeroLabelEquiv_value (n : ℕ) (b : Row (n + 1))
    (j : {j : Fin (n + 1) // b.val j / (n + 1 : ℕ) ≠ 0}) :
    huaPickrellSignedPoint (embedOrbitalRow n b) (nonzeroLabelEquiv n b j).val =
      b.val j / (n + 1 : ℕ) :=
  signedPoint_nonzeroLabel n b j

private noncomputable def embeddingSubtypeEquiv {A L : Type*} (S : Set L) :
    (A ↪ S) ≃ {e : A ↪ L // ∀ j, e j ∈ S} where
  toFun e := ⟨e.trans (Embedding.subtype _), fun j => (e j).property⟩
  invFun e := ⟨fun j => ⟨e.val j, e.property j⟩,
    fun _ _ h => e.val.injective (congrArg Subtype.val h)⟩
  left_inv e := by ext; rfl
  right_inv e := by apply Subtype.ext; ext; rfl

private theorem tsum_factorial_nonzero {k : ℕ} {L : Type*} (x : L → ℝ)
    (f : (Fin k → ℝ) → ℝ≥0∞) :
    (∑' e : Fin k ↪ L, {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}.indicator f
       (fun j => x (e j))) =
      ∑' e : Fin k ↪ {i : L // x i ≠ 0}, f (fun j => x (e j).val) := by
  let S : Set (Fin k ↪ L) := {e | ∀ j, x (e j) ≠ 0}
  calc
    _ = ∑' e : Fin k ↪ L, S.indicator (fun e => f (fun j => x (e j))) e := rfl
    _ = ∑' e : S, f (fun j => x (e.val j)) := (tsum_subtype S _).symm
    _ = _ := ((embeddingSubtypeEquiv {i : L | x i ≠ 0}).tsum_eq
      (fun e : S => f (fun j => x (e.val j)))).symm

/-- The normalized unordered factorial sum computed from the embedded
signed label rows agrees with the sum over the original finite labels. -/
theorem huaPickrellFactorialStatistic_embedOrbitalRow {k : ℕ} (n : ℕ) (b : Row (n + 1))
    (f : (Fin k → ℝ) → ℝ≥0∞) :
    huaPickrellFactorialStatistic f (embedOrbitalRow n b) =
      ∑ e : Fin k ↪ Fin (n + 1),
        {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}.indicator f
          (fun j => b.val (e j) / (n + 1 : ℕ)) := by
  classical
  unfold huaPickrellFactorialStatistic
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin k ↪ Fin (n + 1))),
    tsum_factorial_nonzero (huaPickrellSignedPoint (embedOrbitalRow n b)) f,
    tsum_factorial_nonzero (fun j : Fin (n + 1) => b.val j / (n + 1 : ℕ)) f]
  let E := Equiv.embeddingCongr (Equiv.refl (Fin k)) (nonzeroLabelEquiv n b)
  rw [← E.tsum_eq (fun e : Fin k ↪ {i : ℕ ⊕ ℕ //
    huaPickrellSignedPoint (embedOrbitalRow n b) i ≠ 0} =>
      f (fun j => huaPickrellSignedPoint (embedOrbitalRow n b) (e j).val))]
  apply tsum_congr
  intro e
  congr 1
  funext j
  exact nonzeroLabelEquiv_value n b (e j)

/-- The indicator that all coordinates of a tuple lie in a common window. -/
noncomputable def huaPickrellBoxTest {k : ℕ} (K : Set ℝ) (y : Fin k → ℝ) : ℝ≥0∞ :=
  {y : Fin k → ℝ | ∀ j, y j ∈ K}.indicator (fun _ => 1) y

theorem measurableSet_huaPickrellBox {k : ℕ} {K : Set ℝ} (hK : MeasurableSet K) :
    MeasurableSet {y : Fin k → ℝ | ∀ j, y j ∈ K} := by
  rw [show {y : Fin k → ℝ | ∀ j, y j ∈ K} = ⋂ j, (fun y : Fin k → ℝ => y j) ⁻¹' K by
    ext y; simp]
  exact MeasurableSet.iInter fun j => (measurable_pi_apply j) hK

theorem measurable_huaPickrellBoxTest {k : ℕ} {K : Set ℝ} (hK : MeasurableSet K) :
    Measurable (huaPickrellBoxTest K : (Fin k → ℝ) → ℝ≥0∞) :=
  measurable_const.indicator (measurableSet_huaPickrellBox hK)

private theorem huaPickrellFactorialStatistic_box_eq {k : ℕ}
    (n : ℕ) (b : Row (n + 1)) {K : Set ℝ} (hK : K ⊆ huaPickrellPointSpace) :
    huaPickrellFactorialStatistic (k := k) (huaPickrellBoxTest K) (embedOrbitalRow n b) =
      (((Nat.card {j : Fin (n + 1) // b.val j / (n + 1 : ℕ) ∈ K}).descFactorial k : ℕ) : ℝ≥0∞) := by
  classical
  rw [huaPickrellFactorialStatistic_embedOrbitalRow]
  let x := fun j : Fin (n + 1) => b.val j / (n + 1 : ℕ)
  let S : Set (Fin (n + 1)) := {j | x j ∈ K}
  let T : Set (Fin k ↪ Fin (n + 1)) := {e | ∀ j, e j ∈ S}
  have hterm (e : Fin k ↪ Fin (n + 1)) :
      {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}.indicator (huaPickrellBoxTest K)
        (fun j => x (e j)) = T.indicator (fun _ => 1) e := by
    by_cases he : e ∈ T
    · have hp : (fun j => x (e j)) ∈ {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace} :=
        fun j => hK (he j)
      rw [indicator_of_mem he, indicator_of_mem hp]
      exact indicator_of_mem (show (fun j => x (e j)) ∈ {y : Fin k → ℝ | ∀ j, y j ∈ K}
        from he) _
    · rw [indicator_of_notMem he]
      by_cases hp : (fun j => x (e j)) ∈ {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}
      · rw [indicator_of_mem hp, huaPickrellBoxTest]
        exact indicator_of_notMem (show (fun j => x (e j)) ∉ {y : Fin k → ℝ | ∀ j, y j ∈ K}
          from he) _
      · exact indicator_of_notMem hp _
  change (∑ e : Fin k ↪ Fin (n+1),
    {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}.indicator (huaPickrellBoxTest K)
      (fun j => x (e j))) = _
  simp_rw [hterm]
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin k ↪ Fin (n + 1)))]
  have he := (embeddingSubtypeEquiv (A := Fin k) S).tsum_eq (fun _ : T => (1 : ℝ≥0∞))
  haveI : Fintype S := Fintype.ofFinite _
  calc
    _ = ∑' _ : T, (1 : ℝ≥0∞) := (tsum_subtype T _).symm
    _ = ∑' _ : Fin k ↪ S, (1 : ℝ≥0∞) := he.symm
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
        Fintype.card_embedding_eq, Fintype.card_fin, ← Nat.card_eq_fintype_card]
      rfl

private theorem card_pow_le_descFactorial (p d : ℕ) :
    p ^ d ≤ (2*d) ^ d + 2^d * p.descFactorial d := by
  by_cases h : p ≤ 2*d
  · exact (Nat.pow_le_pow_left h _).trans (Nat.le_add_right _ _)
  · have hp : p ≤ 2 * (p + 1 - d) := by omega
    calc
      p ^ d ≤ (2 * (p + 1 - d))^d := Nat.pow_le_pow_left hp _
      _ ≤ 2^d * p.descFactorial d := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial p d)
      _ ≤ _ := Nat.le_add_left _ _

/-- A bounded factorial test in a compact window has square bounded by
the box statistic of twice its rank, up to a finite constant. -/
theorem huaPickrellFactorialStatistic_sq_le_box {k : ℕ} {K : Set ℝ}
    (hK : K ⊆ huaPickrellPointSpace) (f : (Fin k → ℝ) → ℝ≥0∞)
    {C : ℝ≥0∞} (hC : ∀ y, f y ≤ C)
    (hzero : ∀ y, (∃ j, y j ∉ K) → f y = 0) (n : ℕ) (b : Row (n + 1)) :
    (huaPickrellFactorialStatistic f (embedOrbitalRow n b))^2 ≤
      C^2 * (((2 * (2*k) : ℕ) : ℝ≥0∞) ^ (2*k) +
        2^(2*k) * huaPickrellFactorialStatistic (k := 2*k) (huaPickrellBoxTest K)
          (embedOrbitalRow n b)) := by
  have hb : huaPickrellFactorialStatistic f (embedOrbitalRow n b) ≤
      C * huaPickrellFactorialStatistic (k := k) (huaPickrellBoxTest K) (embedOrbitalRow n b) := by
    simp only [huaPickrellFactorialStatistic]
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro e
    let y := fun j => huaPickrellSignedPoint (embedOrbitalRow n b) (e j)
    change {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}.indicator f y ≤
      C * {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}.indicator (huaPickrellBoxTest K) y
    by_cases hp : y ∈ {y : Fin k → ℝ | ∀ j, y j ∈ huaPickrellPointSpace}
    · rw [indicator_of_mem hp, indicator_of_mem hp]
      by_cases h : y ∈ {y : Fin k → ℝ | ∀ j, y j ∈ K}
      · rw [huaPickrellBoxTest, indicator_of_mem h, mul_one]
        exact hC y
      · rw [hzero y (not_forall.mp (show ¬ ∀ j, y j ∈ K from h))]
        exact bot_le
    · rw [indicator_of_notMem hp]
      exact bot_le
  let p := Nat.card {j : Fin (n + 1) // b.val j / (n + 1 : ℕ) ∈ K}
  rw [huaPickrellFactorialStatistic_box_eq n b hK] at hb ⊢
  change _ ≤ C^2 * (((2 * (2*k) : ℕ) : ℝ≥0∞) ^ (2*k) +
    2^(2*k) * (p.descFactorial (2*k) : ℝ≥0∞))
  have hp : (p.descFactorial k : ℝ≥0∞) ≤ (p : ℝ≥0∞)^k := by
    exact_mod_cast Nat.descFactorial_le_pow p k
  calc
    _ ≤ (C * (p : ℝ≥0∞)^k)^2 := by gcongr; exact hb.trans (by gcongr)
    _ = C^2 * (p : ℝ≥0∞)^(2*k) := by rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
    _ ≤ _ := by gcongr; exact_mod_cast card_pow_le_descFactorial p (2*k)

end ISDE
