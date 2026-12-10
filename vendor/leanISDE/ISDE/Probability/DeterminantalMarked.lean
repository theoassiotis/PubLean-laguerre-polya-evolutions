import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Finite-support factorial expansions and bounds for marked determinantal tests. -/

open Filter Function Finset MeasureTheory Set
open scoped ENNReal Topology

namespace ISDE

noncomputable section

private theorem finset_map_univ_eq_iff {α : Type*} {k : ℕ}
    (e : Fin k ↪ α) (t : Finset α) :
    Finset.univ.map e = t ↔ ∀ x, (∃ i, e i = x) ↔ x ∈ t := by
  rw [Finset.ext_iff]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]

private def embeddingsWithImageEquiv {α : Type*} {k : ℕ} (t : Finset α) :
    {e : Fin k ↪ α // Finset.univ.map e = t} ≃ (Fin k ≃ t) where
  toFun e := Equiv.ofBijective
    (fun i => ⟨e.val i, (finset_map_univ_eq_iff e.val t).mp e.property _ |>.mp ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => e.val.injective (congrArg Subtype.val h), fun x => by
      obtain ⟨i, hi⟩ := (finset_map_univ_eq_iff e.val t).mp e.property x.val |>.mpr x.property
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun E := ⟨⟨fun i => (E i).val, fun _ _ h => E.injective (Subtype.ext h)⟩, by
    apply (finset_map_univ_eq_iff _ t).mpr
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      exact (E i).property
    · intro hx
      exact ⟨E.symm ⟨x, hx⟩, congrArg Subtype.val (E.apply_symm_apply ⟨x, hx⟩)⟩⟩
  left_inv e := Subtype.ext (Embedding.ext fun _ => rfl)
  right_inv E := Equiv.ext fun _ => rfl

private theorem card_embeddingsWithImage {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (t : Finset α) (ht : t.card = k) :
    ((Finset.univ : Finset (Fin k ↪ α)).filter
      (fun e => Finset.univ.map e = t)).card = k.factorial := by
  classical
  let A := (Finset.univ : Finset (Fin k ↪ α)).filter (fun e => Finset.univ.map e = t)
  let E : A ≃ {e : Fin k ↪ α // Finset.univ.map e = t} :=
    Equiv.subtypeEquivRight (fun e => by simp [A])
  let e₀ : t ≃ Fin k := Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans ht)
  calc
    _ = Fintype.card A := (Fintype.card_coe A).symm
    _ = Fintype.card (Equiv.Perm (Fin k)) := Fintype.card_congr
      ((E.trans (embeddingsWithImageEquiv t)).trans (Equiv.equivCongr (Equiv.refl _) e₀))
    _ = _ := by simp [Fintype.card_perm]

private theorem sum_embedding_product {α : Type*} [Fintype α] {k : ℕ} (g : α → ℝ≥0∞) :
    (∑ e : Fin k ↪ α, ∏ i, g (e i)) =
      (k.factorial : ℝ≥0∞) *
        ∑ t ∈ (Finset.univ : Finset α).powersetCard k, ∏ i ∈ t, g i := by
  classical
  let image (e : Fin k ↪ α) := (Finset.univ : Finset (Fin k)).map e
  have hMaps : ∀ e ∈ (Finset.univ : Finset (Fin k ↪ α)),
      image e ∈ (Finset.univ : Finset α).powersetCard k := by
    intro e _
    simp [image, Finset.mem_powersetCard]
  rw [← Finset.sum_fiberwise_of_maps_to hMaps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hprod (e : Fin k ↪ α) (he : e ∈ Finset.univ.filter (fun e => image e = t)) :
      (∏ i, g (e i)) = ∏ i ∈ t, g i := by
    rw [← Finset.prod_map]
    change (∏ i ∈ image e, g i) = _
    rw [(Finset.mem_filter.mp he).2]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_eq_mul,
    card_embeddingsWithImage t (Finset.mem_powersetCard.mp ht).2]

private def embeddingsIntoFinsetEquiv {A L : Type*} (S : Finset L) :
    (A ↪ S) ≃ {e : A ↪ L // ∀ j, e j ∈ S} where
  toFun e := ⟨e.trans (Embedding.subtype (· ∈ S)), fun j => (e j).property⟩
  invFun e := ⟨fun j => ⟨e.val j, e.property j⟩,
    fun _ _ h => e.val.injective (congrArg Subtype.val h)⟩
  left_inv _ := Embedding.ext fun _ => Subtype.ext rfl
  right_inv _ := Subtype.ext (Embedding.ext fun _ => rfl)

private theorem tsum_embedding_product_eq_finset {k : ℕ} {L : Type*}
    (S : Finset L) (g : L → ℝ≥0∞) (hS : ∀ i ∉ S, g i = 0) :
    (∑' e : Fin k ↪ L, ∏ i, g (e i)) =
      ∑ e : Fin k ↪ S, ∏ i, g (e i).val := by
  classical
  let T : Set (Fin k ↪ L) := {e | ∀ i, e i ∈ S}
  have hz (e : Fin k ↪ L) :
      T.indicator (fun a : Fin k ↪ L => ∏ i, g (a i)) e = ∏ i, g (e i) := by
    by_cases he : e ∈ T
    · exact indicator_of_mem he _
    · rw [indicator_of_notMem he]
      obtain ⟨i, hi⟩ := not_forall.mp he
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (hS (e i) hi)).symm
  calc
    _ = ∑' e : Fin k ↪ L, T.indicator (fun a : Fin k ↪ L => ∏ i, g (a i)) e :=
      tsum_congr (fun e => (hz e).symm)
    _ = ∑' e : T, ∏ i, g (e.val i) := (tsum_subtype T _).symm
    _ = ∑' e : Fin k ↪ S, ∏ i, g (e i).val :=
      ((embeddingsIntoFinsetEquiv S).tsum_eq (fun e : T => ∏ i, g (e.val i))).symm
    _ = _ := tsum_fintype _

/-- Each unordered subset contributes once after dividing the ordered
factorial sum by the number of its orders. -/
theorem prod_one_add_eq_tsum_factorial {L : Type*} (S : Finset L) (g : L → ℝ≥0∞)
    (hg : ∀ i ∉ S, g i = 0) :
    (∏ i ∈ S, (1 + g i)) =
      ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ * ∑' e : Fin k ↪ L, ∏ i, g (e i) := by
  classical
  let T : Finset S := Finset.univ
  have ht (k : ℕ) :
      (k.factorial : ℝ≥0∞)⁻¹ * (∑' e : Fin k ↪ L, ∏ i, g (e i)) =
        ∑ U ∈ T.powersetCard k, ∏ i ∈ U, g i.val := by
    rw [tsum_embedding_product_eq_finset S g hg,
      sum_embedding_product (fun i : S => g i.val), ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero k) (by simp), one_mul]
  rw [← Finset.prod_attach S (fun i => 1 + g i)]
  change (∏ i ∈ T, (1 + g i.val)) = _
  rw [Finset.prod_one_add, Finset.powerset_card_biUnion,
    Finset.sum_biUnion (T.pairwise_disjoint_powersetCard.set_pairwise _)]
  simp_rw [ht]
  symm
  apply tsum_eq_sum
  intro k hk
  have hk' : T.card < k := by simpa using Nat.le_of_not_lt (mt Finset.mem_range.mpr hk)
  rw [Finset.powersetCard_eq_empty.mpr hk', Finset.sum_empty]

/-- The rank-zero term is one. Positive-rank terms integrate the product
test against the kernel determinant, divided by the number of label orders. -/
def determinantalMarkedTerm (kernel : ℝ → ℝ → ℝ) (E : Set ℝ) (q : ℝ → ℝ≥0∞) :
    ℕ → ℝ≥0∞
  | 0 => 1
  | k + 1 =>
    ((k + 1).factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ y : Fin (k + 1) → ℝ,
        (∏ i, q (y i)) * ENNReal.ofReal (Matrix.of (fun i j => kernel (y i) (y j))).det
        ∂volume.restrict {y : Fin (k + 1) → ℝ | ∀ i, y i ∈ E}

private theorem abs_kernelDeterminant_le (kernel : ℝ → ℝ → ℝ) {k : ℕ} (y : Fin k → ℝ)
    {C : ℝ} (hB : ∀ i j, |kernel (y i) (y j)| ≤ C) :
    |(Matrix.of (fun i j => kernel (y i) (y j))).det| ≤ (k.factorial : ℝ) * C ^ k := by
  classical
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), C ^ k := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _ : Fin k, C :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hB (σ i) i)
        _ = C ^ k := by simp
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

private theorem determinantalMarkedTerm_le_geometric (kernel : ℝ → ℝ → ℝ) (E : Set ℝ)
    {K : Set ℝ} (hK : MeasurableSet K) {q : ℝ → ℝ≥0∞} (hqSupport : ∀ x ∉ K, q x = 0)
    {Q : ℝ≥0∞} (hQ : ∀ x ∈ K, q x ≤ Q)
    {C : ℝ} (hC : 0 ≤ C) (hKernel : ∀ x ∈ K, ∀ y ∈ K, |kernel x y| ≤ C)
    (k : ℕ) :
    determinantalMarkedTerm kernel E q k ≤ (Q * ENNReal.ofReal C * volume K) ^ k := by
  cases k with
  | zero => simp [determinantalMarkedTerm]
  | succ k =>
    let B : Set (Fin (k + 1) → ℝ) := {y | ∀ i, y i ∈ K}
    let a : ℝ≥0∞ := ((k + 1).factorial : ℝ≥0∞)
    let b : ℝ≥0∞ := Q * ENNReal.ofReal C
    have hB : MeasurableSet B := by
      rw [show B = ⋂ i : Fin (k + 1), (fun y : Fin (k + 1) → ℝ => y i) ⁻¹' K by
        ext y; simp [B]]
      exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hK
    have hVol : (volume : Measure (Fin (k + 1) → ℝ)) B = (volume K) ^ (k + 1) := by
      rw [show B = Set.pi Set.univ (fun _ : Fin (k + 1) => K) by ext x; simp [B],
        volume_pi, Measure.pi_pi]
      simp
    have hpoint (y : Fin (k + 1) → ℝ) :
        (∏ i, q (y i)) * ENNReal.ofReal ((Matrix.of (fun i j => kernel (y i) (y j))).det) ≤
          B.indicator (fun _ => a * b ^ (k + 1)) y := by
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy]
        have hQpow : (∏ i, q (y i)) ≤ Q ^ (k + 1) := by
          calc
            _ ≤ ∏ _ : Fin (k + 1), Q :=
              Finset.prod_le_prod (fun i _ => hQ (y i) (hy i))
            _ = _ := by simp
        have hDet : ENNReal.ofReal ((Matrix.of (fun i j => kernel (y i) (y j))).det) ≤
            a * (ENNReal.ofReal C) ^ (k + 1) := by
          calc
            _ ≤ ENNReal.ofReal (((k + 1).factorial : ℝ) * C ^ (k + 1)) :=
              ENNReal.ofReal_mono ((le_abs_self _).trans
                (abs_kernelDeterminant_le kernel y (fun i j => hKernel _ (hy i) _ (hy j))))
            _ = _ := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hC]
        calc
          _ ≤ Q ^ (k + 1) * (a * (ENNReal.ofReal C) ^ (k + 1)) := by gcongr
          _ = _ := by dsimp [b]; rw [mul_pow]; ac_rfl
      · obtain ⟨i, hi⟩ := not_forall.mp hy
        have hzero : (∏ i, q (y i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (hqSupport (y i) hi)
        rw [hzero, zero_mul, indicator_of_notMem hy]
    change a⁻¹ * (∫⁻ y : Fin (k + 1) → ℝ,
      (∏ i, q (y i)) * ENNReal.ofReal ((Matrix.of (fun i j => kernel (y i) (y j))).det)
      ∂volume.restrict _) ≤ (b * volume K) ^ (k + 1)
    calc
      _ ≤ a⁻¹ * (∫⁻ y : Fin (k + 1) → ℝ, B.indicator (fun _ => a * b ^ (k + 1)) y) := by
        exact mul_le_mul_of_nonneg_left (lintegral_mono' Measure.restrict_le_self hpoint) bot_le
      _ = a⁻¹ * ((a * b ^ (k + 1)) * (volume K) ^ (k + 1)) := by
        rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, hVol]
      _ = (a⁻¹ * a) * (b ^ (k + 1) * (volume K) ^ (k + 1)) := by ac_rfl
      _ = _ := by
        have ha : a ≠ 0 := by
          change ((k + 1).factorial : ℝ≥0∞) ≠ 0
          exact_mod_cast Nat.factorial_ne_zero (k + 1)
        rw [ENNReal.inv_mul_cancel ha (by simp [a]), one_mul, ← mul_pow]

/-- A compact support and uniform kernel bound give a geometric majorant
for the exponential marks for all sufficiently small nonnegative parameters. -/
theorem exists_pos_tsum_determinantalMarkedTerm_exp_lt_top
    (kernel : ℝ → ℝ → ℝ) (E : Set ℝ) {K : Set ℝ} (hK : IsCompact K)
    {C : ℝ} (hC : 0 ≤ C) (hKernel : ∀ x ∈ K, ∀ y ∈ K, |kernel x y| ≤ C)
    {f : ℝ → ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfSupport : ∀ x ∉ K, f x = 0)
    {D : ℝ} (hD : ∀ x, f x ≤ D) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ →
      (∑' k, determinantalMarkedTerm kernel E
        (fun x => ENNReal.ofReal (Real.exp (t * f x) - 1)) k) < ∞ := by
  let V := (volume K).toReal
  let m (t : ℝ) := (Real.exp (t * D) - 1) * C * V
  have hcont : ContinuousAt m 0 := by dsimp [m]; fun_prop
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), m t < 1 :=
    hcont.eventually (gt_mem_nhds (show m 0 < 1 by simp [m]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  have hm : m t < 1 := hball (by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht] using htδ)
  have hD₀ : 0 ≤ D := (hf₀ 0).trans (hD 0)
  let Q := ENNReal.ofReal (Real.exp (t * D) - 1)
  have hQ₀ : 0 ≤ Real.exp (t * D) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht hD₀))
  have hV : ENNReal.ofReal V = volume K := ENNReal.ofReal_toReal hK.measure_lt_top.ne
  have hRatio : Q * ENNReal.ofReal C * volume K < 1 := by
    rw [← hV, show Q = ENNReal.ofReal (Real.exp (t * D) - 1) from rfl,
      ← ENNReal.ofReal_mul hQ₀, ← ENNReal.ofReal_mul (mul_nonneg hQ₀ hC),
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hm
  let q (x : ℝ) := ENNReal.ofReal (Real.exp (t * f x) - 1)
  have hqSupport (x : ℝ) (hx : x ∉ K) : q x = 0 := by
    simp [q, hfSupport x hx]
  have hQ (x : ℝ) : q x ≤ Q :=
    ENNReal.ofReal_mono (sub_le_sub_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hD x) ht)) 1)
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun k =>
    determinantalMarkedTerm_le_geometric kernel E hK.measurableSet hqSupport
      (fun x _ => hQ x) hC hKernel k))
  rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
  exact tsub_pos_of_lt hRatio

end

end ISDE
