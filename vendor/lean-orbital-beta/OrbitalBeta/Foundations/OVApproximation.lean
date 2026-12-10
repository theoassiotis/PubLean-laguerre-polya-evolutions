module

public import OrbitalBeta.Foundations.OVLimits
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.Metrizable.Basic

/-! Sorted finite realizations and O-V approximating rows. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace OrbitalBeta.Foundations
open Draft

/-- Sorting a finite tuple retains every entry, with its multiplicity. -/
def sortedRow {N : ℕ} (x : Fin N → ℝ) : Row N :=
  ⟨fun i => x (Tuple.sort x i.rev), fun _ _ hij => Tuple.monotone_sort x (Fin.rev_le_rev.mpr hij)⟩

theorem sortedRow_sum_comp {N : ℕ} (x : Fin N → ℝ) (f : ℝ → ℝ) :
    (∑ i, f ((sortedRow x).val i)) = ∑ i, f (x i) :=
  Equiv.sum_comp ((Fin.revPerm : Equiv.Perm (Fin N)).trans (Tuple.sort x)) (fun i => f (x i))

theorem sortedRow_eq_of_antitone {N : ℕ} (x : Fin N → ℝ) (hx : Antitone x) :
    (sortedRow x).val = x := by
  exact Tuple.unique_antitone (σ := (Fin.revPerm : Equiv.Perm (Fin N)).trans (Tuple.sort x))
    (τ := Equiv.refl _) (sortedRow x).property hx

def truncateAt (f : ℕ → ℝ) (K : ℕ) (k : ℕ) : ℝ := if k < K then f k else 0

lemma truncateAt_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (K k : ℕ) :
    0 ≤ truncateAt f K k := by
  unfold truncateAt
  split_ifs
  · exact hf k
  · exact le_rfl

lemma truncateAt_antitone {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hm : Antitone f) (K : ℕ) :
    Antitone (truncateAt f K) := by
  intro i j hij
  unfold truncateAt
  split_ifs with hj hi
  · exact hm hij
  · omega
  · exact hf i
  · rfl

lemma sum_truncateAt_fin (f : ℕ → ℝ) {K N : ℕ} (hKN : K ≤ N) :
    (∑ i : Fin N, truncateAt f K i.val) = ∑ k ∈ Finset.range K, f k := by
  rw [Fin.sum_univ_eq_sum_range (truncateAt f K) N]
  have hsub : (∑ k ∈ Finset.range K, truncateAt f K k) =
      ∑ k ∈ Finset.range N, truncateAt f K k := by
    apply Finset.sum_subset (Finset.range_mono hKN)
    intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    simp only [truncateAt, ite_eq_right (not_lt.mpr hk)]
  rw [← hsub]
  apply Finset.sum_congr rfl
  intro k hk
  exact ite_eq_left (Finset.mem_range.mp hk)

def finiteSpikes (ω : Omega) (K N : ℕ) (i : Fin N) : ℝ :=
  truncateAt ω.alphaPlus K i.val - truncateAt ω.alphaMinus K i.rev.val

lemma finiteSpikes_antitone (ω : Omega) (K N : ℕ) : Antitone (finiteSpikes ω K N) := by
  intro i j hij
  exact sub_le_sub
    (truncateAt_antitone ω.plus_nonneg ω.plus_antitone K hij)
    (truncateAt_antitone ω.minus_nonneg ω.minus_antitone K (Fin.rev_le_rev.mpr hij))

lemma sum_finiteSpikes (ω : Omega) {K N : ℕ} (hKN : K ≤ N) :
    (∑ i : Fin N, finiteSpikes ω K N i) =
      (∑ k ∈ Finset.range K, ω.alphaPlus k) - ∑ k ∈ Finset.range K, ω.alphaMinus k := by
  unfold finiteSpikes
  rw [Finset.sum_sub_distrib]
  have hrev := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N))
    (fun i : Fin N => truncateAt ω.alphaMinus K i.val)
  rw [show (∑ i : Fin N, truncateAt ω.alphaMinus K i.rev.val) =
      ∑ i : Fin N, truncateAt ω.alphaMinus K i.val from hrev]
  rw [sum_truncateAt_fin _ hKN, sum_truncateAt_fin _ hKN]

lemma sum_sq_finiteSpikes (ω : Omega) {K N : ℕ} (hKN : 2*K ≤ N) :
    (∑ i : Fin N, (finiteSpikes ω K N i)^2) =
      (∑ k ∈ Finset.range K, (ω.alphaPlus k)^2) +
        ∑ k ∈ Finset.range K, (ω.alphaMinus k)^2 := by
  have hp (i : Fin N) : (finiteSpikes ω K N i)^2 =
      truncateAt (fun k => (ω.alphaPlus k)^2) K i.val +
      truncateAt (fun k => (ω.alphaMinus k)^2) K i.rev.val := by
    have hrev : i.val + i.rev.val + 1 = N := by
      simp only [Fin.val_rev]
      omega
    unfold finiteSpikes truncateAt
    split_ifs <;> first | omega | ring
  simp_rw [hp]
  rw [Finset.sum_add_distrib]
  have hrev := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N))
    (fun i : Fin N => truncateAt (fun k => (ω.alphaMinus k)^2) K i.val)
  rw [show (∑ i : Fin N, truncateAt (fun k => (ω.alphaMinus k)^2) K i.rev.val) =
      ∑ i : Fin N, truncateAt (fun k => (ω.alphaMinus k)^2) K i.val from hrev]
  rw [sum_truncateAt_fin _ (by omega : K ≤ N), sum_truncateAt_fin _ (by omega : K ≤ N)]

def finiteSpikeShift (ω : Omega) (K : ℕ) : ℝ :=
  ω.gamma1 - (∑ k ∈ Finset.range K, ω.alphaPlus k) + ∑ k ∈ Finset.range K, ω.alphaMinus k

def finiteSpikeRow (ω : Omega) (K N : ℕ) : Row N :=
  ⟨fun i => (N:ℝ) * finiteSpikes ω K N i + finiteSpikeShift ω K, by
    intro i j hij
    exact add_le_add (mul_le_mul_of_nonneg_left
      (finiteSpikes_antitone ω K N hij) (Nat.cast_nonneg N)) le_rfl⟩

def finiteSpikeArray (ω : Omega) (K : ℕ) : Array := fun n => finiteSpikeRow ω K (n+1)

lemma finiteSpikeRow_normalized (ω : Omega) (K : ℕ) {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (finiteSpikeRow ω K N).val i / (N:ℝ) =
      finiteSpikes ω K N i + finiteSpikeShift ω K / (N:ℝ) := by
  change ((N:ℝ) * finiteSpikes ω K N i + finiteSpikeShift ω K) / (N:ℝ) = _
  field_simp

lemma gamma1At_finiteSpikeArray (ω : Omega) (K n : ℕ) (hKn : K ≤ n+1) :
    gamma1At (finiteSpikeArray ω K) n = ω.gamma1 := by
  have hN : (n+1:ℕ) ≠ 0 := by omega
  unfold gamma1At rowSum finiteSpikeArray
  rw [Finset.sum_div]
  simp_rw [finiteSpikeRow_normalized ω K (Nat.succ_pos n)]
  rw [Finset.sum_add_distrib, sum_finiteSpikes ω hKn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold finiteSpikeShift
  field_simp
  ring

lemma deltaAt_finiteSpikeArray (ω : Omega) (K n : ℕ) (hKn : 2*K ≤ n+1) :
    deltaAt (finiteSpikeArray ω K) n =
      ((∑ k ∈ Finset.range K, (ω.alphaPlus k)^2) +
        ∑ k ∈ Finset.range K, (ω.alphaMinus k)^2) +
      (2 * finiteSpikeShift ω K *
        ((∑ k ∈ Finset.range K, ω.alphaPlus k) - ∑ k ∈ Finset.range K, ω.alphaMinus k)) /
          ((n+1:ℕ):ℝ) + (finiteSpikeShift ω K)^2 / ((n+1:ℕ):ℝ) := by
  unfold deltaAt finiteSpikeArray
  simp_rw [finiteSpikeRow_normalized ω K (Nat.succ_pos n), add_sq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_sq_finiteSpikes ω hKn]
  have hlin : (∑ i : Fin (n+1), 2 * finiteSpikes ω K (n+1) i *
      (finiteSpikeShift ω K / ((n+1:ℕ):ℝ))) =
      2 * (finiteSpikeShift ω K / ((n+1:ℕ):ℝ)) *
        ((∑ k ∈ Finset.range K, ω.alphaPlus k) - ∑ k ∈ Finset.range K, ω.alphaMinus k) := by
    rw [← sum_finiteSpikes ω (by omega : K ≤ n+1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hlin]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma alphaPlusAt_finiteSpikeArray (ω : Omega) (K n k : ℕ) (hn : K+k ≤ n) :
    alphaPlusAt (finiteSpikeArray ω K) n k =
      max (truncateAt ω.alphaPlus K k + finiteSpikeShift ω K / ((n+1:ℕ):ℝ)) 0 := by
  have hk : k < n+1 := by omega
  have hrev : ¬ ((⟨k,hk⟩ : Fin (n+1)).rev.val < K) := by
    simp only [Fin.val_rev]
    omega
  rw [alphaPlusAt, dite_eq_left hk]
  change max ((finiteSpikeRow ω K (n+1)).val ⟨k,hk⟩) 0 / ((n+1:ℕ):ℝ) = _
  rw [← max_div_div_right (Nat.cast_nonneg (n+1)), zero_div,
    finiteSpikeRow_normalized ω K (Nat.succ_pos n)]
  simp only [finiteSpikes, truncateAt, hrev, ite_false, sub_zero, Nat.succ_eq_add_one]

lemma alphaMinusAt_finiteSpikeArray (ω : Omega) (K n k : ℕ) (hn : K+k ≤ n) :
    alphaMinusAt (finiteSpikeArray ω K) n k =
      max (truncateAt ω.alphaMinus K k - finiteSpikeShift ω K / ((n+1:ℕ):ℝ)) 0 := by
  have hk : k < n+1 := by omega
  let j : Fin (n+1) := ⟨n-k, by omega⟩
  have hj : j.val = n-k := rfl
  have hjrev : j.rev.val = k := by simp only [Fin.val_rev]; dsimp [j]; omega
  have hjK : ¬ j.val < K := by dsimp [j]; omega
  rw [alphaMinusAt, dite_eq_left hk]
  change max (- (finiteSpikeRow ω K (n+1)).val j) 0 / ((n+1:ℕ):ℝ) = _
  rw [← max_div_div_right (Nat.cast_nonneg (n+1)), zero_div, neg_div,
    finiteSpikeRow_normalized ω K (Nat.succ_pos n)]
  congr 1
  simp only [finiteSpikes, hjrev, truncateAt, hjK, ite_false, zero_sub, Nat.succ_eq_add_one]
  ring

lemma tendsto_finiteSpikeShift_div (ω : Omega) (K : ℕ) :
    Tendsto (fun n : ℕ => finiteSpikeShift ω K / ((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
  simpa only [Nat.cast_add, Nat.cast_one, mul_zero, mul_one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (finiteSpikeShift ω K)

theorem ovLimit_finiteSpikeArray (ω : Omega) (K : ℕ)
    (hp : ∀ k, K ≤ k → ω.alphaPlus k = 0)
    (hm : ∀ k, K ≤ k → ω.alphaMinus k = 0) (hγ : ω.gamma2 = 0) :
    OVLimit (finiteSpikeArray ω K) ω := by
  have htrp (k : ℕ) : truncateAt ω.alphaPlus K k = ω.alphaPlus k := by
    unfold truncateAt
    split_ifs with h
    · rfl
    · exact (hp k (not_lt.mp h)).symm
  have htrm (k : ℕ) : truncateAt ω.alphaMinus K k = ω.alphaMinus k := by
    unfold truncateAt
    split_ifs with h
    · rfl
    · exact (hm k (not_lt.mp h)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have ht := ((tendsto_const_nhds (x := ω.alphaPlus k)).add (tendsto_finiteSpikeShift_div ω K)).max
      (tendsto_const_nhds (x := (0:ℝ)))
    have he : (fun n => alphaPlusAt (finiteSpikeArray ω K) n k) =ᶠ[atTop]
        (fun n => max (ω.alphaPlus k + finiteSpikeShift ω K / ((n+1:ℕ):ℝ)) 0) := by
      filter_upwards [eventually_ge_atTop (K+k)] with n hn
      rw [alphaPlusAt_finiteSpikeArray ω K n k hn, htrp]
    exact (tendsto_congr' he).mpr (by simpa only [add_zero, max_eq_left (ω.plus_nonneg k)] using ht)
  · intro k
    have ht := ((tendsto_const_nhds (x := ω.alphaMinus k)).sub (tendsto_finiteSpikeShift_div ω K)).max
      (tendsto_const_nhds (x := (0:ℝ)))
    have he : (fun n => alphaMinusAt (finiteSpikeArray ω K) n k) =ᶠ[atTop]
        (fun n => max (ω.alphaMinus k - finiteSpikeShift ω K / ((n+1:ℕ):ℝ)) 0) := by
      filter_upwards [eventually_ge_atTop (K+k)] with n hn
      rw [alphaMinusAt_finiteSpikeArray ω K n k hn, htrm]
    exact (tendsto_congr' he).mpr (by simpa only [sub_zero, max_eq_left (ω.minus_nonneg k)] using ht)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop K] with n hn
    exact (gamma1At_finiteSpikeArray ω K n (by omega)).symm
  · have hpSum : (∑' k, (ω.alphaPlus k)^2) = ∑ k ∈ Finset.range K, (ω.alphaPlus k)^2 := by
      apply tsum_eq_sum
      intro k hk
      rw [hp k (by simpa only [Finset.mem_range, not_lt] using hk)]
      norm_num
    have hmSum : (∑' k, (ω.alphaMinus k)^2) = ∑ k ∈ Finset.range K, (ω.alphaMinus k)^2 := by
      apply tsum_eq_sum
      intro k hk
      rw [hm k (by simpa only [Finset.mem_range, not_lt] using hk)]
      norm_num
    have hinv : Tendsto (fun n : ℕ => 1 / ((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht := ((tendsto_const_nhds (x :=
      ((∑ k ∈ Finset.range K, (ω.alphaPlus k)^2) +
        ∑ k ∈ Finset.range K, (ω.alphaMinus k)^2))).add
      (hinv.const_mul (2 * finiteSpikeShift ω K *
        ((∑ k ∈ Finset.range K, ω.alphaPlus k) - ∑ k ∈ Finset.range K, ω.alphaMinus k)))).add
      (hinv.const_mul ((finiteSpikeShift ω K)^2))
    have he : (fun n => deltaAt (finiteSpikeArray ω K) n) =ᶠ[atTop]
        (fun n => ((∑ k ∈ Finset.range K, (ω.alphaPlus k)^2) +
          ∑ k ∈ Finset.range K, (ω.alphaMinus k)^2) +
        (2 * finiteSpikeShift ω K *
          ((∑ k ∈ Finset.range K, ω.alphaPlus k) - ∑ k ∈ Finset.range K, ω.alphaMinus k)) /
          ((n+1:ℕ):ℝ) + (finiteSpikeShift ω K)^2 / ((n+1:ℕ):ℝ)) := by
      filter_upwards [eventually_ge_atTop (2*K)] with n hn
      exact deltaAt_finiteSpikeArray ω K n (by omega)
    apply (tendsto_congr' he).mpr
    simpa only [Omega.delta, hγ, hpSum, hmSum, zero_add, mul_zero, add_zero, mul_one_div] using ht

theorem exists_ovLimit_of_finiteSupport (ω : Omega)
    (hp : (Function.support ω.alphaPlus).Finite) (hm : (Function.support ω.alphaMinus).Finite)
    (hγ : ω.gamma2 = 0) : ∃ a : Array, OVLimit a ω := by
  obtain ⟨Kp,hKp⟩ := hp.bddAbove
  obtain ⟨Km,hKm⟩ := hm.bddAbove
  refine ⟨finiteSpikeArray ω (max Kp Km + 1), ovLimit_finiteSpikeArray ω _ ?_ ?_ hγ⟩
  · intro k hk
    by_contra h
    have := hKp (show k ∈ Function.support ω.alphaPlus from h)
    omega
  · intro k hk
    by_contra h
    have := hKm (show k ∈ Function.support ω.alphaMinus from h)
    omega

lemma sum_fin_val_real (N : ℕ) :
    (∑ i : Fin N, (i.val:ℝ)) = (N:ℝ)*((N:ℝ)-1)/2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add, Nat.cast_one]
    ring

lemma sum_fin_val_sq_real (N : ℕ) :
    (∑ i : Fin N, (i.val:ℝ)^2) = (N:ℝ)*((N:ℝ)-1)*(2*(N:ℝ)-1)/6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add, Nat.cast_one]
    ring

def centeredRamp (N : ℕ) (i : Fin N) : ℝ := (N:ℝ)-1-2*(i.val:ℝ)

lemma centeredRamp_antitone (N : ℕ) : Antitone (centeredRamp N) := by
  intro i j hij
  have h : (i.val:ℝ) ≤ (j.val:ℝ) := by exact_mod_cast hij
  unfold centeredRamp
  linarith

lemma sum_centeredRamp (N : ℕ) : (∑ i, centeredRamp N i) = 0 := by
  unfold centeredRamp
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_fin_val_real]
  ring

lemma sum_sq_centeredRamp (N : ℕ) :
    (∑ i, (centeredRamp N i)^2) = (N:ℝ)*((N:ℝ)^2-1)/3 := by
  have he (i : Fin N) : (centeredRamp N i)^2 =
      ((N:ℝ)-1)^2 - 4*((N:ℝ)-1)*(i.val:ℝ) + 4*(i.val:ℝ)^2 := by
    unfold centeredRamp
    ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    sum_fin_val_real, sum_fin_val_sq_real]
  ring

lemma centeredRamp_rev {N : ℕ} (i : Fin N) : centeredRamp N i.rev = -centeredRamp N i := by
  have hr : i.val + i.rev.val + 1 = N := by simp only [Fin.val_rev]; omega
  have hr' : (i.val:ℝ) + (i.rev.val:ℝ) + 1 = (N:ℝ) := by exact_mod_cast hr
  unfold centeredRamp
  linarith

lemma sum_finiteSpikes_mul_centeredRamp (ω : Omega) {K N : ℕ} (hKN : K ≤ N) :
    (∑ i : Fin N, finiteSpikes ω K N i * centeredRamp N i) =
      (N:ℝ) * (∑ k ∈ Finset.range K, (ω.alphaPlus k + ω.alphaMinus k)) -
        ∑ k ∈ Finset.range K, ((1+2*(k:ℝ))*(ω.alphaPlus k + ω.alphaMinus k)) := by
  have he (i : Fin N) : finiteSpikes ω K N i * centeredRamp N i =
      truncateAt (fun k => ω.alphaPlus k * ((N:ℝ)-1-2*(k:ℝ))) K i.val +
        truncateAt (fun k => ω.alphaMinus k * ((N:ℝ)-1-2*(k:ℝ))) K i.rev.val := by
    have hR : ((N:ℝ)-1-2*(i.rev.val:ℝ)) = -((N:ℝ)-1-2*(i.val:ℝ)) :=
      centeredRamp_rev i
    unfold finiteSpikes truncateAt centeredRamp
    simp only [hR]
    split_ifs <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  have hrev := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N))
    (fun i : Fin N => truncateAt (fun k => ω.alphaMinus k * ((N:ℝ)-1-2*(k:ℝ))) K i.val)
  rw [show (∑ i : Fin N, truncateAt (fun k => ω.alphaMinus k * ((N:ℝ)-1-2*(k:ℝ))) K i.rev.val) =
      ∑ i : Fin N, truncateAt (fun k => ω.alphaMinus k * ((N:ℝ)-1-2*(k:ℝ))) K i.val from hrev]
  rw [sum_truncateAt_fin _ hKN, sum_truncateAt_fin _ hKN, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

def bulkScale (ω : Omega) (N : ℕ) : ℝ := Real.sqrt (3*ω.gamma2/(N:ℝ))

def rampSpikeRow (ω : Omega) (K N : ℕ) : Row N :=
  ⟨fun i => (finiteSpikeRow ω K N).val i + bulkScale ω N * centeredRamp N i, by
    intro i j hij
    exact add_le_add ((finiteSpikeRow ω K N).property hij)
      (mul_le_mul_of_nonneg_left (centeredRamp_antitone N hij) (Real.sqrt_nonneg _))⟩

def rampSpikeArray (ω : Omega) (K : ℕ) : Array := fun n => rampSpikeRow ω K (n+1)

lemma bulkScale_sq (ω : Omega) {N : ℕ} (_hN : 0 < N) :
    (bulkScale ω N)^2 = 3*ω.gamma2/(N:ℝ) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) ω.gamma2_nonneg) (Nat.cast_nonneg N))

lemma tendsto_bulkScale (ω : Omega) :
    Tendsto (fun n : ℕ => bulkScale ω (n+1)) atTop (𝓝 0) := by
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (3*ω.gamma2)).sqrt
  simpa only [bulkScale, mul_one_div, mul_zero, Real.sqrt_zero, Nat.cast_add, Nat.cast_one] using h

lemma rampSpikeRow_normalized (ω : Omega) (K : ℕ) {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (rampSpikeRow ω K N).val i / (N:ℝ) =
      finiteSpikes ω K N i + finiteSpikeShift ω K / (N:ℝ) +
        bulkScale ω N / (N:ℝ) * centeredRamp N i := by
  change ((finiteSpikeRow ω K N).val i + bulkScale ω N * centeredRamp N i) / (N:ℝ) = _
  rw [add_div, finiteSpikeRow_normalized ω K hN]
  ring

lemma gamma1At_rampSpikeArray (ω : Omega) (K n : ℕ) (hKn : K ≤ n+1) :
    gamma1At (rampSpikeArray ω K) n = ω.gamma1 := by
  change (∑ i : Fin (n+1), ((finiteSpikeRow ω K (n+1)).val i +
    bulkScale ω (n+1) * centeredRamp (n+1) i)) / ((n+1:ℕ):ℝ) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_centeredRamp, mul_zero, add_zero]
  exact gamma1At_finiteSpikeArray ω K n hKn

lemma deltaAt_rampSpikeArray (ω : Omega) (K n : ℕ) (hKn : 2*K ≤ n+1) :
    deltaAt (rampSpikeArray ω K) n =
      ((∑ k ∈ Finset.range K, (ω.alphaPlus k)^2) +
        ∑ k ∈ Finset.range K, (ω.alphaMinus k)^2) +
      2 * bulkScale ω (n+1) *
        ((∑ k ∈ Finset.range K, (ω.alphaPlus k + ω.alphaMinus k)) -
          (∑ k ∈ Finset.range K, ((1+2*(k:ℝ))*(ω.alphaPlus k + ω.alphaMinus k))) /
            ((n+1:ℕ):ℝ)) +
      (2 * finiteSpikeShift ω K *
        ((∑ k ∈ Finset.range K, ω.alphaPlus k) - ∑ k ∈ Finset.range K, ω.alphaMinus k) +
        (finiteSpikeShift ω K)^2) / ((n+1:ℕ):ℝ) +
      ω.gamma2 * (1 - 1 / ((n+1:ℕ):ℝ)^2) := by
  have he (i : Fin (n+1)) : ((rampSpikeRow ω K (n+1)).val i / ((n+1:ℕ):ℝ))^2 =
      (finiteSpikes ω K (n+1) i)^2 +
      (2*bulkScale ω (n+1)/((n+1:ℕ):ℝ)) *
        (finiteSpikes ω K (n+1) i * centeredRamp (n+1) i) +
      (2*finiteSpikeShift ω K/((n+1:ℕ):ℝ)) * finiteSpikes ω K (n+1) i +
      ((bulkScale ω (n+1))^2/((n+1:ℕ):ℝ)^2) * (centeredRamp (n+1) i)^2 +
      (2*bulkScale ω (n+1)*finiteSpikeShift ω K/((n+1:ℕ):ℝ)^2) * centeredRamp (n+1) i +
      (finiteSpikeShift ω K)^2/((n+1:ℕ):ℝ)^2 := by
    rw [rampSpikeRow_normalized ω K (Nat.succ_pos n)]
    ring
  change (∑ i : Fin (n+1), ((rampSpikeRow ω K (n+1)).val i / ((n+1:ℕ):ℝ))^2) = _
  simp_rw [he]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sq_finiteSpikes ω hKn, sum_finiteSpikes_mul_centeredRamp ω (by omega : K ≤ n+1),
    sum_finiteSpikes ω (by omega : K ≤ n+1), sum_sq_centeredRamp, sum_centeredRamp,
    mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    bulkScale_sq ω (Nat.succ_pos n)]
  field_simp
  ring

lemma alphaPlusAt_rampSpikeArray (ω : Omega) (K n k : ℕ) (hn : K+k ≤ n) :
    alphaPlusAt (rampSpikeArray ω K) n k =
      max (truncateAt ω.alphaPlus K k + finiteSpikeShift ω K / ((n+1:ℕ):ℝ) +
        bulkScale ω (n+1) * (1 - (1+2*(k:ℝ))/((n+1:ℕ):ℝ))) 0 := by
  have hk : k < n+1 := by omega
  have hrev : ¬ ((⟨k,hk⟩ : Fin (n+1)).rev.val < K) := by
    simp only [Fin.val_rev]
    omega
  rw [alphaPlusAt, dite_eq_left hk]
  change max ((rampSpikeRow ω K (n+1)).val ⟨k,hk⟩) 0 / ((n+1:ℕ):ℝ) = _
  rw [← max_div_div_right (Nat.cast_nonneg (n+1)), zero_div,
    rampSpikeRow_normalized ω K (Nat.succ_pos n)]
  simp only [finiteSpikes, truncateAt, hrev, ite_false, sub_zero, Nat.succ_eq_add_one,
    centeredRamp]
  congr 1
  field_simp
  ring

lemma alphaMinusAt_rampSpikeArray (ω : Omega) (K n k : ℕ) (hn : K+k ≤ n) :
    alphaMinusAt (rampSpikeArray ω K) n k =
      max (truncateAt ω.alphaMinus K k - finiteSpikeShift ω K / ((n+1:ℕ):ℝ) +
        bulkScale ω (n+1) * (1 - (1+2*(k:ℝ))/((n+1:ℕ):ℝ))) 0 := by
  have hk : k < n+1 := by omega
  let j : Fin (n+1) := ⟨n-k, by omega⟩
  have hj : j.val = n-k := rfl
  have hjrev : j.rev.val = k := by simp only [Fin.val_rev]; dsimp [j]; omega
  have hjK : ¬ j.val < K := by dsimp [j]; omega
  rw [alphaMinusAt, dite_eq_left hk]
  change max (- (rampSpikeRow ω K (n+1)).val j) 0 / ((n+1:ℕ):ℝ) = _
  rw [← max_div_div_right (Nat.cast_nonneg (n+1)), zero_div, neg_div,
    rampSpikeRow_normalized ω K (Nat.succ_pos n)]
  congr 1
  have hr := centeredRamp_rev j
  have hr' : centeredRamp (n+1) j = -((n+1:ℕ):ℝ)+1+2*(k:ℝ) := by
    unfold centeredRamp
    have hj' : (j.val:ℝ) + (k:ℝ) = ((n:ℕ):ℝ) := by exact_mod_cast (by omega : j.val + k = n)
    push_cast
    linarith
  simp only [finiteSpikes, hjrev, truncateAt, hjK, ite_false, zero_sub,
    Nat.succ_eq_add_one, hr']
  field_simp
  ring

lemma tendsto_bulkCoordinate (ω : Omega) (k : ℕ) :
    Tendsto (fun n : ℕ => bulkScale ω (n+1) *
      (1 - (1+2*(k:ℝ))/((n+1:ℕ):ℝ))) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => 1 / ((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [mul_one_div, mul_zero, sub_zero, zero_mul] using
    (tendsto_bulkScale ω).mul ((tendsto_const_nhds (x := (1:ℝ))).sub
      (hinv.const_mul (1+2*(k:ℝ))))

theorem ovLimit_rampSpikeArray (ω : Omega) (K : ℕ)
    (hp : ∀ k, K ≤ k → ω.alphaPlus k = 0)
    (hm : ∀ k, K ≤ k → ω.alphaMinus k = 0) : OVLimit (rampSpikeArray ω K) ω := by
  have htrp (k : ℕ) : truncateAt ω.alphaPlus K k = ω.alphaPlus k := by
    unfold truncateAt
    split_ifs with h
    · rfl
    · exact (hp k (not_lt.mp h)).symm
  have htrm (k : ℕ) : truncateAt ω.alphaMinus K k = ω.alphaMinus k := by
    unfold truncateAt
    split_ifs with h
    · rfl
    · exact (hm k (not_lt.mp h)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have ht := (((tendsto_const_nhds (x := ω.alphaPlus k)).add
      (tendsto_finiteSpikeShift_div ω K)).add (tendsto_bulkCoordinate ω k)).max
      (tendsto_const_nhds (x := (0:ℝ)))
    have he : (fun n => alphaPlusAt (rampSpikeArray ω K) n k) =ᶠ[atTop]
        (fun n => max (ω.alphaPlus k + finiteSpikeShift ω K / ((n+1:ℕ):ℝ) +
          bulkScale ω (n+1) * (1-(1+2*(k:ℝ))/((n+1:ℕ):ℝ))) 0) := by
      filter_upwards [eventually_ge_atTop (K+k)] with n hn
      rw [alphaPlusAt_rampSpikeArray ω K n k hn, htrp]
    exact (tendsto_congr' he).mpr (by
      simpa only [add_zero, max_eq_left (ω.plus_nonneg k)] using ht)
  · intro k
    have ht := (((tendsto_const_nhds (x := ω.alphaMinus k)).sub
      (tendsto_finiteSpikeShift_div ω K)).add (tendsto_bulkCoordinate ω k)).max
      (tendsto_const_nhds (x := (0:ℝ)))
    have he : (fun n => alphaMinusAt (rampSpikeArray ω K) n k) =ᶠ[atTop]
        (fun n => max (ω.alphaMinus k - finiteSpikeShift ω K / ((n+1:ℕ):ℝ) +
          bulkScale ω (n+1) * (1-(1+2*(k:ℝ))/((n+1:ℕ):ℝ))) 0) := by
      filter_upwards [eventually_ge_atTop (K+k)] with n hn
      rw [alphaMinusAt_rampSpikeArray ω K n k hn, htrm]
    exact (tendsto_congr' he).mpr (by
      simpa only [sub_zero, add_zero, max_eq_left (ω.minus_nonneg k)] using ht)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop K] with n hn
    exact (gamma1At_rampSpikeArray ω K n (by omega)).symm
  · have hpSum : (∑' k, (ω.alphaPlus k)^2) = ∑ k ∈ Finset.range K, (ω.alphaPlus k)^2 := by
      apply tsum_eq_sum
      intro k hk
      rw [hp k (by simpa only [Finset.mem_range, not_lt] using hk)]
      norm_num
    have hmSum : (∑' k, (ω.alphaMinus k)^2) = ∑ k ∈ Finset.range K, (ω.alphaMinus k)^2 := by
      apply tsum_eq_sum
      intro k hk
      rw [hm k (by simpa only [Finset.mem_range, not_lt] using hk)]
      norm_num
    let A := (∑ k ∈ Finset.range K, (ω.alphaPlus k)^2) +
      ∑ k ∈ Finset.range K, (ω.alphaMinus k)^2
    let S := ∑ k ∈ Finset.range K, (ω.alphaPlus k + ω.alphaMinus k)
    let T := ∑ k ∈ Finset.range K, ((1+2*(k:ℝ))*(ω.alphaPlus k + ω.alphaMinus k))
    let D := (∑ k ∈ Finset.range K, ω.alphaPlus k) - ∑ k ∈ Finset.range K, ω.alphaMinus k
    let c := finiteSpikeShift ω K
    have hinv : Tendsto (fun n : ℕ => 1 / ((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht := ((((tendsto_const_nhds (x := A)).add
      (((tendsto_bulkScale ω).const_mul 2).mul
        ((tendsto_const_nhds (x := S)).sub (hinv.const_mul T)))).add
      (hinv.const_mul (2*c*D+c^2))).add
      (((tendsto_const_nhds (x := ω.gamma2))).mul
        ((tendsto_const_nhds (x := (1:ℝ))).sub (hinv.pow 2))))
    have hlim : Tendsto (fun n => A + 2*bulkScale ω (n+1)*(S-T/((n+1:ℕ):ℝ)) +
        (2*c*D+c^2)/((n+1:ℕ):ℝ) + ω.gamma2*(1-1/((n+1:ℕ):ℝ)^2))
        atTop (𝓝 (A+ω.gamma2)) := by
      simpa only [mul_one_div, mul_zero, zero_mul, sub_zero, add_zero, zero_pow two_ne_zero,
        one_div_pow, mul_one] using ht
    have hA : A + ω.gamma2 = ω.delta := by
      rw [Omega.delta, hpSum, hmSum]
      dsimp [A]
      ring
    rw [hA] at hlim
    apply (tendsto_congr' (f₁ := fun n => deltaAt (rampSpikeArray ω K) n) ?_).mpr hlim
    filter_upwards [eventually_ge_atTop (2*K)] with n hn
    exact deltaAt_rampSpikeArray ω K n (by omega)

theorem exists_ovLimit_of_finiteSupport_full (ω : Omega)
    (hp : (Function.support ω.alphaPlus).Finite) (hm : (Function.support ω.alphaMinus).Finite) :
    ∃ a : Array, OVLimit a ω := by
  obtain ⟨Kp,hKp⟩ := hp.bddAbove
  obtain ⟨Km,hKm⟩ := hm.bddAbove
  refine ⟨rampSpikeArray ω (max Kp Km + 1), ovLimit_rampSpikeArray ω _ ?_ ?_⟩
  · intro k hk
    by_contra h
    have := hKp (show k ∈ Function.support ω.alphaPlus from h)
    omega
  · intro k hk
    by_contra h
    have := hKm (show k ∈ Function.support ω.alphaMinus from h)
    omega

/-- A slow choice of stages allows all levels of the array to be retained
when passing from finite-parameter approximations to the full boundary. -/
lemma exists_slow_diagonal {X : Type*} [PseudoMetricSpace X]
    (f : ℕ → ℕ → X) (g : ℕ → X) (x : X)
    (hf : ∀ j, Tendsto (f j) atTop (𝓝 (g j))) (hg : Tendsto g atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun n => f (φ n) n) atTop (𝓝 x) := by
  classical
  have he (j : ℕ) : ∃ N, ∀ n ≥ N, dist (f j n) (g j) < 1 / ((j:ℝ)+1) :=
    Metric.tendsto_atTop.mp (hf j) _ (by positivity)
  choose N hN using he
  let φ : ℕ → ℕ := fun n => Nat.findGreatest (fun j => N j ≤ n) n
  have hφ : Tendsto φ atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (max j (N j))] with n hn
    exact Nat.le_findGreatest (le_trans (le_max_left _ _) hn)
      (le_trans (le_max_right _ _) hn)
  have hbound : ∀ᶠ n in atTop, dist (f (φ n) n) (g (φ n)) ≤ 1 / ((φ n:ℝ)+1) := by
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    have hb : N (φ n) ≤ n :=
      Nat.findGreatest_spec (P := fun j => N j ≤ n) (m := 0) (Nat.zero_le n) hn
    exact (hN (φ n) n hb).le
  have hnear : Tendsto (fun n => dist (f (φ n) n) (g (φ n))) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbound
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ)
  have hgdist := (hg.comp hφ).dist (tendsto_const_nhds (x := x))
  have hsum : Tendsto (fun n => dist (f (φ n) n) (g (φ n)) + dist (g (φ n)) x)
      atTop (𝓝 0) := by simpa only [dist_self, add_zero, Function.comp_def] using hnear.add hgdist
  have hdist : Tendsto (fun n => dist (f (φ n) n) x) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ _ _) hsum
  exact ⟨φ,hφ,tendsto_iff_dist_tendsto_zero.mpr hdist⟩

def truncateOmega (ω : Omega) (K : ℕ) : Omega where
  alphaPlus := truncateAt ω.alphaPlus K
  alphaMinus := truncateAt ω.alphaMinus K
  gamma1 := ω.gamma1
  gamma2 := ω.gamma2
  plus_nonneg := truncateAt_nonneg ω.plus_nonneg K
  minus_nonneg := truncateAt_nonneg ω.minus_nonneg K
  plus_antitone := truncateAt_antitone ω.plus_nonneg ω.plus_antitone K
  minus_antitone := truncateAt_antitone ω.minus_nonneg ω.minus_antitone K
  plus_sq_summable := by
    apply summable_of_ne_finset_zero (s := Finset.range K)
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp only [truncateAt, ite_eq_right (not_lt.mpr hk), zero_pow two_ne_zero]
  minus_sq_summable := by
    apply summable_of_ne_finset_zero (s := Finset.range K)
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp only [truncateAt, ite_eq_right (not_lt.mpr hk), zero_pow two_ne_zero]
  gamma2_nonneg := ω.gamma2_nonneg

lemma truncateOmega_zero (ω : Omega) (K k : ℕ) (hk : K ≤ k) :
    (truncateOmega ω K).alphaPlus k = 0 ∧ (truncateOmega ω K).alphaMinus k = 0 := by
  simp only [truncateOmega, truncateAt, ite_eq_right (not_lt.mpr hk), and_self]

lemma truncateOmega_delta (ω : Omega) (K : ℕ) :
    (truncateOmega ω K).delta = ω.gamma2 +
      (∑ k ∈ Finset.range K, (ω.alphaPlus k)^2) +
        ∑ k ∈ Finset.range K, (ω.alphaMinus k)^2 := by
  have hp : (∑' k, (truncateAt ω.alphaPlus K k)^2) =
      ∑ k ∈ Finset.range K, (ω.alphaPlus k)^2 := by
    rw [tsum_eq_sum (s := Finset.range K) (fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      simp only [truncateAt, ite_eq_right (not_lt.mpr hk), zero_pow two_ne_zero])]
    exact Finset.sum_congr rfl fun k hk => by
      simp only [truncateAt, ite_eq_left (Finset.mem_range.mp hk)]
  have hm : (∑' k, (truncateAt ω.alphaMinus K k)^2) =
      ∑ k ∈ Finset.range K, (ω.alphaMinus k)^2 := by
    rw [tsum_eq_sum (s := Finset.range K) (fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      simp only [truncateAt, ite_eq_right (not_lt.mpr hk), zero_pow two_ne_zero])]
    exact Finset.sum_congr rfl fun k hk => by
      simp only [truncateAt, ite_eq_left (Finset.mem_range.mp hk)]
  exact congrArg₂ (fun p m => ω.gamma2+p+m) hp hm

lemma tendsto_truncateOmega_deltaCoordinates (ω : Omega) :
    Tendsto (fun K => (truncateOmega ω K).deltaCoordinates) atTop (𝓝 ω.deltaCoordinates) := by
  have hp : Tendsto (fun K => (truncateOmega ω K).alphaPlus) atTop (𝓝 ω.alphaPlus) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (k+1)] with K hK
    exact (ite_eq_left (by omega : k < K)).symm
  have hm : Tendsto (fun K => (truncateOmega ω K).alphaMinus) atTop (𝓝 ω.alphaMinus) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (k+1)] with K hK
    exact (ite_eq_left (by omega : k < K)).symm
  have hd : Tendsto (fun K => (truncateOmega ω K).delta) atTop (𝓝 ω.delta) := by
    change Tendsto (fun K => (truncateOmega ω K).delta) atTop
      (𝓝 (ω.gamma2 + (∑' k, (ω.alphaPlus k)^2) + ∑' k, (ω.alphaMinus k)^2))
    simpa only [truncateOmega_delta] using
      ((tendsto_const_nhds (x := ω.gamma2)).add
        ω.plus_sq_summable.hasSum.tendsto_sum_nat).add ω.minus_sq_summable.hasSum.tendsto_sum_nat
  exact hp.prodMk_nhds (hm.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hd))



theorem exists_ovLimit (ω : Omega) : ∃ a : Array, OVLimit a ω := by
  let : MetricSpace DeltaSpace := TopologicalSpace.metrizableSpaceMetric DeltaSpace
  let A : ℕ → Array := fun K => rampSpikeArray (truncateOmega ω K) K
  have hA (K : ℕ) : OVLimit (A K) (truncateOmega ω K) :=
    ovLimit_rampSpikeArray _ K (fun k hk => (truncateOmega_zero ω K k hk).1)
      (fun k hk => (truncateOmega_zero ω K k hk).2)
  obtain ⟨φ, -, hφ⟩ := exists_slow_diagonal
    (fun K => statisticCoordinates (A K)) (fun K => (truncateOmega ω K).deltaCoordinates)
    ω.deltaCoordinates (fun K => (ovLimit_iff_tendsto_statisticCoordinates).mp (hA K))
    (tendsto_truncateOmega_deltaCoordinates ω)
  let a : Array := fun n => A (φ n) n
  refine ⟨a, ovLimit_iff_tendsto_statisticCoordinates.mpr ?_⟩
  exact hφ

end OrbitalBeta.Foundations
