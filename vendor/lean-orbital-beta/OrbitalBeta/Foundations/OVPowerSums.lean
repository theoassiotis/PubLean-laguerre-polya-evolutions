module

public import OrbitalBeta.Foundations.OVStatistics
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Real.Sqrt

/-!
Forward power-sum consequences of the O-V conditions in Proposition 2.3,
Assiotis–Najnudel arXiv:1905.08684v2. No interlacing hypothesis is used.
-/
@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology
namespace OrbitalBeta.Foundations
open Draft

/-- The paper's normalized power sum, at level `N = n + 1`. -/
def normalizedPowerSum (a : Draft.Array) (n p : ℕ) : ℝ :=
  ∑ j : Fin (n + 1), ((a n).val j / (n + 1 : ℕ)) ^ p

/-- The boundary power sums distinguish the first two orders from orders above two. -/
def boundaryPowerSum (ω : Omega) (p : ℕ) : ℝ :=
  if p = 1 then ω.gamma1 else if p = 2 then ω.delta else
    (∑' k, (ω.alphaPlus k)^p) + ∑' k, (-ω.alphaMinus k)^p

@[simp] theorem normalizedPowerSum_one (a : Draft.Array) (n : ℕ) :
    normalizedPowerSum a n 1 = gamma1At a n := by
  simp only [normalizedPowerSum, pow_one, gamma1At, rowSum, Finset.sum_div]

@[simp] theorem normalizedPowerSum_two (a : Draft.Array) (n : ℕ) :
    normalizedPowerSum a n 2 = deltaAt a n := rfl

@[simp] theorem boundaryPowerSum_one (ω : Omega) : boundaryPowerSum ω 1 = ω.gamma1 := by
  simp [boundaryPowerSum]

@[simp] theorem boundaryPowerSum_two (ω : Omega) : boundaryPowerSum ω 2 = ω.delta := by
  simp [boundaryPowerSum]

theorem tendsto_normalizedPowerSum_one {a : Draft.Array} {ω : Omega} (h : OVLimit a ω) :
    Tendsto (fun n => normalizedPowerSum a n 1) atTop (𝓝 (boundaryPowerSum ω 1)) := by
  simpa only [normalizedPowerSum_one, boundaryPowerSum_one] using h.2.2.1

theorem tendsto_normalizedPowerSum_two {a : Draft.Array} {ω : Omega} (h : OVLimit a ω) :
    Tendsto (fun n => normalizedPowerSum a n 2) atTop (𝓝 (boundaryPowerSum ω 2)) := by
  simpa only [normalizedPowerSum_two, boundaryPowerSum_two] using h.2.2.2

/-- A monotone tail's higher powers are bounded by its first value times its square mass. -/
theorem sum_Ico_pow_add_two_le (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (hanti : Antitone f)
    (r m q : ℕ) :
    (∑ k ∈ Finset.Ico r m, (f k)^(q + 2)) ≤
      (f r)^q * ∑ k ∈ Finset.Ico r m, (f k)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hf k) (hanti (Finset.mem_Ico.mp hk).1) q) (sq_nonneg _)

/-- A nonnegative decreasing square-summable sequence has summable powers above order two. -/
theorem summable_pow_add_two_of_antitone {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hanti : Antitone f) (hsq : Summable (fun k => (f k)^2)) (q : ℕ) :
    Summable (fun k => (f k)^(q + 2)) := by
  apply Summable.of_nonneg_of_le (fun k => pow_nonneg (hf k) _) _ (hsq.mul_left ((f 0)^q))
  intro k
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hf k) (hanti (Nat.zero_le k)) q) (sq_nonneg _)

/-- Every alpha sequence tends to zero; square summability is the only limiting input. -/
theorem tendsto_zero_of_nonneg_square_summable {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hsq : Summable (fun k => (f k)^2)) : Tendsto f atTop (𝓝 0) := by
  have h := Real.continuous_sqrt.tendsto 0 |>.comp hsq.tendsto_atTop_zero
  simpa only [Function.comp_def, Real.sqrt_sq (hf _), Real.sqrt_zero] using h

theorem summable_alphaPlus_pow (ω : Omega) {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun k => (ω.alphaPlus k)^p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  simpa only [add_comm 2] using
    summable_pow_add_two_of_antitone ω.plus_nonneg ω.plus_antitone ω.plus_sq_summable q

theorem summable_alphaMinus_pow (ω : Omega) {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun k => (ω.alphaMinus k)^p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  simpa only [add_comm 2] using
    summable_pow_add_two_of_antitone ω.minus_nonneg ω.minus_antitone ω.minus_sq_summable q

theorem summable_neg_alphaMinus_pow (ω : Omega) {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun k => (-ω.alphaMinus k)^p) := by
  simpa only [← neg_pow] using
    (summable_alphaMinus_pow ω hp).mul_left ((-1 : ℝ)^p)

/-- Coordinate convergence plus a uniform square bound implies convergence of every
higher power sum for nonnegative decreasing rows. No interlacing is required. -/
theorem tendsto_sum_range_pow_add_two {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n k, 0 ≤ f n k) (hanti : ∀ n, Antitone (f n))
    (hg : ∀ k, 0 ≤ g k) (hganti : Antitone g)
    (hgsq : Summable (fun k => (g k)^2))
    (hpoint : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (g k)))
    (hbound : ∀ᶠ n in atTop, (∑ k ∈ Finset.range (n + 1), (f n k)^2) ≤ C)
    {q : ℕ} (hq : 0 < q) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), (f n k)^(q + 2)) atTop
      (𝓝 (∑' k, (g k)^(q + 2))) := by
  have hgpow := summable_pow_add_two_of_antitone hg hganti hgsq q
  have hgzero := tendsto_zero_of_nonneg_square_summable hg hgsq
  have hsmall : Tendsto (fun r => (g r)^q * C) atTop (𝓝 0) := by
    simpa only [zero_pow (Nat.ne_of_gt hq), zero_mul] using (hgzero.pow q).mul_const C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨r, hrsmall, hrhead⟩ :=
    ((hsmall.eventually (gt_mem_nhds hthird)).and
      ((Metric.tendsto_nhds.mp hgpow.tendsto_sum_tsum_nat) (ε / 3) hthird)).exists
  have hhead : Tendsto (fun n => ∑ k ∈ Finset.range r, (f n k)^(q + 2)) atTop
      (𝓝 (∑ k ∈ Finset.range r, (g k)^(q + 2))) :=
    tendsto_finsetSum _ fun k _ => (hpoint k).pow _
  have htail : Tendsto (fun n => (f n r)^q * C) atTop (𝓝 ((g r)^q * C)) :=
    ((hpoint r).pow q).mul_const C
  filter_upwards [hbound, eventually_ge_atTop r,
    htail.eventually (gt_mem_nhds hrsmall),
    (Metric.tendsto_nhds.mp hhead) (ε / 3) hthird] with n hnb hnr hnsmall hnhead
  have hnr' : r ≤ n + 1 := by omega
  have hsqtail : (∑ k ∈ Finset.Ico r (n + 1), (f n k)^2) ≤ C := by
    apply le_trans _ hnb
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    · intro k _ _
      exact sq_nonneg _
  have htailbound : (∑ k ∈ Finset.Ico r (n + 1), (f n k)^(q + 2)) ≤ (f n r)^q * C :=
    (sum_Ico_pow_add_two_le (f n) (hf n) (hanti n) r (n + 1) q).trans
      (mul_le_mul_of_nonneg_left hsqtail (pow_nonneg (hf n r) _))
  have hdist : dist (∑ k ∈ Finset.range (n + 1), (f n k)^(q + 2))
      (∑ k ∈ Finset.range r, (f n k)^(q + 2)) < ε / 3 := by
    rw [← Finset.sum_range_add_sum_Ico _ hnr', Real.dist_eq, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun k _ => pow_nonneg (hf n k) _)]
    exact htailbound.trans_lt hnsmall
  calc
    dist (∑ k ∈ Finset.range (n + 1), (f n k)^(q + 2)) (∑' k, (g k)^(q + 2)) ≤
        dist (∑ k ∈ Finset.range (n + 1), (f n k)^(q + 2))
          (∑ k ∈ Finset.range r, (f n k)^(q + 2)) +
        dist (∑ k ∈ Finset.range r, (f n k)^(q + 2)) (∑' k, (g k)^(q + 2)) :=
      dist_triangle _ _ _
    _ ≤ dist (∑ k ∈ Finset.range (n + 1), (f n k)^(q + 2))
          (∑ k ∈ Finset.range r, (f n k)^(q + 2)) +
        (dist (∑ k ∈ Finset.range r, (f n k)^(q + 2))
          (∑ k ∈ Finset.range r, (g k)^(q + 2)) +
        dist (∑ k ∈ Finset.range r, (g k)^(q + 2)) (∑' k, (g k)^(q + 2))) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by linarith

/-- Splitting signs preserves every power, with root multiplicities and weak ties. -/
theorem normalizedPowerSum_eq_alphaAt (a : Draft.Array) (n : ℕ) {p : ℕ} (hp : 0 < p) :
    normalizedPowerSum a n p =
      (∑ k ∈ Finset.range (n + 1), (alphaPlusAt a n k)^p) +
      ∑ k ∈ Finset.range (n + 1), (-alphaMinusAt a n k)^p := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => (alphaPlusAt a n k)^p),
    ← Fin.sum_univ_eq_sum_range (fun k => (-alphaMinusAt a n k)^p)]
  have hm : (∑ k : Fin (n + 1), (-alphaMinusAt a n k)^p) =
      ∑ k : Fin (n + 1), (-(max (-(a n).val k) 0 / (n + 1 : ℕ)))^p := by
    simpa only [alphaMinusAt, dite_eq_left (Fin.is_lt _), Fin.revPerm_apply, Fin.rev,
      Nat.add_sub_add_right] using
      (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n + 1)))
        (fun k => (-(max (-(a n).val k) 0 / (n + 1 : ℕ)))^p))
  rw [hm, ← Finset.sum_add_distrib]
  unfold normalizedPowerSum
  apply Finset.sum_congr rfl
  intro j _
  simp only [alphaPlusAt, dite_eq_left j.is_lt]
  by_cases hj : 0 ≤ (a n).val j
  · simp [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), zero_pow (Nat.ne_of_gt hp)]
  · simp [max_eq_right (le_of_not_ge hj), max_eq_left (neg_nonneg.mpr (le_of_not_ge hj)),
      neg_div, zero_pow (Nat.ne_of_gt hp)]

/-- Proposition 2.3, forward implication at every order greater than two. -/
theorem tendsto_normalizedPowerSum_add_two {a : Draft.Array} {ω : Omega}
    (hω : OVLimit a ω) {q : ℕ} (hq : 0 < q) :
    Tendsto (fun n => normalizedPowerSum a n (q + 2)) atTop
      (𝓝 ((∑' k, (ω.alphaPlus k)^(q + 2)) + ∑' k, (-ω.alphaMinus k)^(q + 2))) := by
  have hb : ∀ᶠ n in atTop, deltaAt a n ≤ ω.delta + 1 :=
    (hω.2.2.2.eventually (gt_mem_nhds (lt_add_one ω.delta))).mono fun _ h => h.le
  have hbp : ∀ᶠ n in atTop,
      (∑ k ∈ Finset.range (n + 1), (alphaPlusAt a n k)^2) ≤ ω.delta + 1 := by
    filter_upwards [hb] with n hn
    have h := sum_alphaAt_sq_le_deltaAt a n (n + 1)
    have hm := Finset.sum_nonneg (s := Finset.range (n + 1))
      (fun k _ => sq_nonneg (alphaMinusAt a n k))
    linarith
  have hbm : ∀ᶠ n in atTop,
      (∑ k ∈ Finset.range (n + 1), (alphaMinusAt a n k)^2) ≤ ω.delta + 1 := by
    filter_upwards [hb] with n hn
    have h := sum_alphaAt_sq_le_deltaAt a n (n + 1)
    have hp := Finset.sum_nonneg (s := Finset.range (n + 1))
      (fun k _ => sq_nonneg (alphaPlusAt a n k))
    linarith
  have hp := tendsto_sum_range_pow_add_two (alphaPlusAt_nonneg a)
    (alphaPlusAt_antitone a) ω.plus_nonneg ω.plus_antitone ω.plus_sq_summable hω.1 hbp hq
  have hm := tendsto_sum_range_pow_add_two (alphaMinusAt_nonneg a)
    (alphaMinusAt_antitone a) ω.minus_nonneg ω.minus_antitone ω.minus_sq_summable hω.2.1 hbm hq
  have hneg : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), (-alphaMinusAt a n k)^(q + 2))
      atTop (𝓝 (∑' k, (-ω.alphaMinus k)^(q + 2))) := by
    have h := hm.const_mul ((-1 : ℝ)^(q + 2))
    simpa only [Finset.mul_sum, ← tsum_mul_left, ← neg_pow] using h
  simpa only [normalizedPowerSum_eq_alphaAt a _ (by omega : 0 < q + 2)] using hp.add hneg

/-- Proposition 2.3, forward implication, for every positive integral power. -/
theorem tendsto_normalizedPowerSum_of_ovLimit {a : Draft.Array} {ω : Omega}
    (hω : OVLimit a ω) {p : ℕ} (hp : 0 < p) :
    Tendsto (fun n => normalizedPowerSum a n p) atTop (𝓝 (boundaryPowerSum ω p)) := by
  by_cases h1 : p = 1
  · subst p
    simpa only [normalizedPowerSum_one, boundaryPowerSum_one] using hω.2.2.1
  by_cases h2 : p = 2
  · subst p
    simpa only [normalizedPowerSum_two, boundaryPowerSum_two] using hω.2.2.2
  have hp2 : 2 ≤ p := by omega
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp2
  have hq : 0 < q := by omega
  have h1' : q + 2 ≠ 1 := by omega
  have h2' : q + 2 ≠ 2 := by omega
  simpa only [add_comm 2, boundaryPowerSum, ite_eq_right h1', ite_eq_right h2'] using
    tendsto_normalizedPowerSum_add_two hω hq

end OrbitalBeta.Foundations
