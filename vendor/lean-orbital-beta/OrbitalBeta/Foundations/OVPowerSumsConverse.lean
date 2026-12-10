module

public import OrbitalBeta.Foundations.OVPowerSums
public import OrbitalBeta.Foundations.OVLimits
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Bounded





@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology
namespace OrbitalBeta.Foundations
open Draft

/-- Every positive normalized power sum has a finite real limit. -/
def PowerSumsConverge (a : Draft.Array) : Prop :=
  ∀ p : ℕ, 0 < p → ∃ L : ℝ,
    Tendsto (fun n => normalizedPowerSum a n p) atTop (𝓝 L)

/-- The first two convergent power sums are exactly the scalar O-V statistics. -/
theorem scalar_statistics_of_powerSumsConverge {a : Draft.Array} (h : PowerSumsConverge a) :
    (∃ g : ℝ, Tendsto (gamma1At a) atTop (𝓝 g)) ∧
      ∃ d : ℝ, Tendsto (deltaAt a) atTop (𝓝 d) := by
  constructor
  · simpa only [normalizedPowerSum_one] using h 1 (by omega)
  · simpa only [normalizedPowerSum_two] using h 2 (by omega)

/-- Convergence of the second power sum bounds the square mass at every level. -/
theorem exists_pos_deltaAt_bound {a : Draft.Array} {d : ℝ}
    (hd : Tendsto (deltaAt a) atTop (𝓝 d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, deltaAt a n ≤ C := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto (deltaAt a) hd).bddAbove
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro n
  exact (hB (Set.mem_range_self n)).trans (le_max_left _ _)

theorem normalizedEntry_sq_le_deltaAt (a : Draft.Array) (n : ℕ) (j : Fin (n + 1)) :
    ((a n).val j / (n + 1 : ℕ))^2 ≤ deltaAt a n := by
  exact Finset.single_le_sum (fun i _ => sq_nonneg ((a n).val i / (n + 1 : ℕ)))
    (Finset.mem_univ j)

theorem alphaPlusAt_sq_le_deltaAt (a : Draft.Array) (n k : ℕ) :
    (alphaPlusAt a n k)^2 ≤ deltaAt a n := by
  have h := sum_alphaAt_sq_le_deltaAt a n (k + 1)
  have hp := Finset.single_le_sum (s := Finset.range (k + 1))
    (fun i _ => sq_nonneg (alphaPlusAt a n i)) (by simp : k ∈ Finset.range (k + 1))
  have hm := Finset.sum_nonneg (s := Finset.range (k + 1))
    (fun i _ => sq_nonneg (alphaMinusAt a n i))
  linarith

theorem alphaMinusAt_sq_le_deltaAt (a : Draft.Array) (n k : ℕ) :
    (alphaMinusAt a n k)^2 ≤ deltaAt a n := by
  have h := sum_alphaAt_sq_le_deltaAt a n (k + 1)
  have hm := Finset.single_le_sum (s := Finset.range (k + 1))
    (fun i _ => sq_nonneg (alphaMinusAt a n i)) (by simp : k ∈ Finset.range (k + 1))
  have hp := Finset.sum_nonneg (s := Finset.range (k + 1))
    (fun i _ => sq_nonneg (alphaPlusAt a n i))
  linarith

/-- A single common compact interval contains every normalized coordinate. -/
theorem exists_normalizedEntry_bound {a : Draft.Array} {d : ℝ}
    (hd : Tendsto (deltaAt a) atTop (𝓝 d)) :
    ∃ S : ℝ, 0 < S ∧ ∀ n (j : Fin (n + 1)),
      |(a n).val j / (n + 1 : ℕ)| ≤ S := by
  obtain ⟨C, hC, hb⟩ := exists_pos_deltaAt_bound hd
  refine ⟨C + 1, by positivity, ?_⟩
  intro n j
  have hs := (normalizedEntry_sq_le_deltaAt a n j).trans (hb n)
  have hab := abs_nonneg ((a n).val j / (n + 1 : ℕ))
  have habsq := sq_abs ((a n).val j / (n + 1 : ℕ))
  nlinarith [sq_nonneg C]

/-- Weighted polynomial tests only use powers of order at least two. -/
theorem weighted_polynomial_statistics_converge {a : Draft.Array}
    (h : PowerSumsConverge a) (P : Polynomial ℝ) :
    ∃ L : ℝ, Tendsto (fun n => ∑ j : Fin (n + 1),
      ((a n).val j / (n + 1 : ℕ))^2 * P.eval ((a n).val j / (n + 1 : ℕ))) atTop (𝓝 L) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      obtain ⟨LP, hLP⟩ := hP
      obtain ⟨LQ, hLQ⟩ := hQ
      refine ⟨LP + LQ, ?_⟩
      simpa only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib] using hLP.add hLQ
  | monomial k c =>
      obtain ⟨L, hL⟩ := h (k + 2) (by omega)
      refine ⟨c * L, ?_⟩
      convert hL.const_mul c using 1
      funext n
      simp only [Polynomial.eval_monomial, normalizedPowerSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring

/-- Uniform polynomial approximation on the common compact coordinate interval. -/
theorem exists_polynomial_uniform_approx (g : ℝ → ℝ) (hg : Continuous g)
    (S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ x ∈ Set.Icc (-S) S, |P.eval x - g x| < ε := by
  let K := Set.Icc (-S) S
  obtain ⟨f, hf⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (polynomialFunctions K) (polynomialFunctions_separatesPoints K)
    (fun x : K => g x) (hg.comp continuous_subtype_val) ε hε
  have hmem := f.property
  change (f : C(K, ℝ)) ∈ (polynomialFunctions K : Set C(K, ℝ)) at hmem
  rw [polynomialFunctions_coe] at hmem
  obtain ⟨P, hP⟩ := hmem
  refine ⟨P, ?_⟩
  intro x hx
  have hh := hf ⟨x, hx⟩
  rw [← hP] at hh
  exact hh

/-- Uniform approximation errors are charged to square mass, rather than row length. -/
theorem weighted_statistic_error_le (a : Draft.Array) (n : ℕ) (g h : ℝ → ℝ)
    {S ε C : ℝ} (hε : 0 ≤ ε) (hb : deltaAt a n ≤ C)
    (hS : ∀ j : Fin (n + 1), |(a n).val j / (n + 1 : ℕ)| ≤ S)
    (happrox : ∀ x ∈ Set.Icc (-S) S, |g x - h x| ≤ ε) :
    dist (∑ j : Fin (n + 1), ((a n).val j / (n + 1 : ℕ))^2 * g ((a n).val j / (n + 1 : ℕ)))
      (∑ j : Fin (n + 1), ((a n).val j / (n + 1 : ℕ))^2 * h ((a n).val j / (n + 1 : ℕ))) ≤
      C * ε := by
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ j : Fin (n + 1), (((a n).val j / (n + 1 : ℕ))^2 * g ((a n).val j / (n + 1 : ℕ)) -
        ((a n).val j / (n + 1 : ℕ))^2 * h ((a n).val j / (n + 1 : ℕ)))| ≤
        ∑ j : Fin (n + 1), |((a n).val j / (n + 1 : ℕ))^2 *
          (g ((a n).val j / (n + 1 : ℕ)) - h ((a n).val j / (n + 1 : ℕ)))| := by
      simp_rw [← mul_sub]
      exact Finset.abs_sum_le_sum_abs
        (fun j : Fin (n + 1) => ((a n).val j / (n + 1 : ℕ))^2 *
          (g ((a n).val j / (n + 1 : ℕ)) - h ((a n).val j / (n + 1 : ℕ)))) Finset.univ
    _ ≤ ∑ j : Fin (n + 1), ((a n).val j / (n + 1 : ℕ))^2 * ε := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (happrox _ (abs_le.mp (hS j))) (sq_nonneg _)
    _ = deltaAt a n * ε := by rw [← Finset.sum_mul]; rfl
    _ ≤ C * ε := mul_le_mul_of_nonneg_right hb hε

/-- Positive power-sum convergence implies convergence of every square-weighted continuous test. -/
theorem weighted_continuous_statistics_converge {a : Draft.Array} (h : PowerSumsConverge a)
    (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ L : ℝ, Tendsto (fun n => ∑ j : Fin (n + 1),
      ((a n).val j / (n + 1 : ℕ))^2 * g ((a n).val j / (n + 1 : ℕ))) atTop (𝓝 L) := by
  obtain ⟨d, hd⟩ := (scalar_statistics_of_powerSumsConverge h).2
  obtain ⟨C, hC, hb⟩ := exists_pos_deltaAt_bound hd
  obtain ⟨S, hSpos, hS⟩ := exists_normalizedEntry_bound hd
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hη : 0 < ε / (4 * C) := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_uniform_approx g hg S hη
  obtain ⟨L, hL⟩ := weighted_polynomial_statistics_converge h P
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq (ε / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have herr (k : ℕ) :
      dist (∑ j : Fin (k + 1), ((a k).val j / (k + 1 : ℕ))^2 * g ((a k).val j / (k + 1 : ℕ)))
        (∑ j : Fin (k + 1), ((a k).val j / (k + 1 : ℕ))^2 * P.eval ((a k).val j / (k + 1 : ℕ))) ≤
        ε / 4 := by
    have hh := weighted_statistic_error_le a k g P.eval hη.le (hb k) (hS k)
      (fun x hx => by rw [abs_sub_comm]; exact (hP x hx).le)
    convert hh using 1
    field_simp
  have hmerr := herr m
  have hnerr := herr n
  have hmid := hN m hm n hn
  have htri := dist_triangle
    (∑ j : Fin (m + 1), ((a m).val j / (m + 1 : ℕ))^2 * g ((a m).val j / (m + 1 : ℕ)))
    (∑ j : Fin (m + 1), ((a m).val j / (m + 1 : ℕ))^2 * P.eval ((a m).val j / (m + 1 : ℕ)))
    (∑ j : Fin (n + 1), ((a n).val j / (n + 1 : ℕ))^2 * g ((a n).val j / (n + 1 : ℕ)))
  have htri2 := dist_triangle
    (∑ j : Fin (m + 1), ((a m).val j / (m + 1 : ℕ))^2 * P.eval ((a m).val j / (m + 1 : ℕ)))
    (∑ j : Fin (n + 1), ((a n).val j / (n + 1 : ℕ))^2 * P.eval ((a n).val j / (n + 1 : ℕ)))
    (∑ j : Fin (n + 1), ((a n).val j / (n + 1 : ℕ))^2 * g ((a n).val j / (n + 1 : ℕ)))
  rw [dist_comm] at hnerr
  linarith

/-- Dividing a continuous function that vanishes near zero by x² stays continuous. -/
theorem continuous_div_sq_of_zero_near_zero (f : ℝ → ℝ) (hf : Continuous f)
    {r : ℝ} (hr : 0 < r) (hzero : ∀ x, |x| < r → f x = 0) :
    Continuous (fun x => f x / x^2) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
    have hx' : |x| < r := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx
    simp only [hzero x hx', zero_div]
  · exact hf.continuousAt.div ((continuousAt_id).pow 2) (pow_ne_zero 2 hx)

/-- Source equation (14): continuous tests vanishing near zero have convergent row sums. -/
theorem continuous_test_statistics_converge {a : Draft.Array} (h : PowerSumsConverge a)
    (f : ℝ → ℝ) (hf : Continuous f) {r : ℝ} (hr : 0 < r)
    (hzero : ∀ x, |x| < r → f x = 0) :
    ∃ L : ℝ, Tendsto (fun n => ∑ j : Fin (n + 1), f ((a n).val j / (n + 1 : ℕ)))
      atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := weighted_continuous_statistics_converge h (fun x => f x / x^2)
    (continuous_div_sq_of_zero_near_zero f hf hr hzero)
  refine ⟨L, ?_⟩
  convert hL using 1
  funext n
  apply Finset.sum_congr rfl
  intro j _
  by_cases hx : (a n).val j / (n + 1 : ℕ) = 0
  · simp only [hx, zero_pow (by omega : 2 ≠ 0), hzero 0 (by simpa using hr), zero_div, zero_mul]
  · rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hx)]

/-- A continuous increasing cutoff from zero below a to one above b. -/
def rankCutoff (a b x : ℝ) : ℝ := max 0 (min 1 ((x - a) / (b - a)))

theorem continuous_rankCutoff (a b : ℝ) : Continuous (rankCutoff a b) := by
  unfold rankCutoff
  fun_prop

theorem rankCutoff_nonneg (a b x : ℝ) : 0 ≤ rankCutoff a b x := le_max_left _ _

theorem rankCutoff_le_one (a b x : ℝ) : rankCutoff a b x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem rankCutoff_eq_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    rankCutoff a b x = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_nonneg.mpr hab.le))

theorem rankCutoff_eq_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    rankCutoff a b x = 1 := by
  have hdiv : 1 ≤ (x - a) / (b - a) := (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  simp only [rankCutoff, min_eq_left hdiv, max_eq_right zero_le_one]

/-- The cutoff vanishes on a neighborhood of zero when its lower threshold is positive. -/
theorem rankCutoff_zero_near_zero {a b : ℝ} (_ha : 0 < a) (hab : a < b)
    {x : ℝ} (hx : |x| < a) : rankCutoff a b x = 0 :=
  rankCutoff_eq_zero hab ((le_abs_self x).trans hx.le)

/-- At most i summands can survive a cutoff above the i-th coordinate. -/
theorem sum_rankCutoff_le_rank (f : ℕ → ℝ) (hanti : Antitone f)
    {a b : ℝ} (hab : a < b) (N i : ℕ) (hi : f i ≤ a) :
    (∑ k ∈ Finset.range N, rankCutoff a b (f k)) ≤ (i : ℝ) := by
  have hhead (m : ℕ) : (∑ k ∈ Finset.range m, rankCutoff a b (f k)) ≤ (m : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => rankCutoff_le_one a b (f k)
      _ = (m : ℝ) := by simp
  by_cases hNi : N ≤ i
  · exact (hhead N).trans (Nat.cast_le.mpr hNi)
  · have hiN : i ≤ N := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hiN]
    have htail : ∑ k ∈ Finset.Ico i N, rankCutoff a b (f k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      exact rankCutoff_eq_zero hab ((hanti (Finset.mem_Ico.mp hk).1).trans hi)
    rw [htail, add_zero]
    exact hhead i

/-- At least i+1 summands equal one when the i-th coordinate is above the upper cutoff. -/
theorem rank_le_sum_rankCutoff (f : ℕ → ℝ) (hanti : Antitone f)
    {a b : ℝ} (hab : a < b) {N i : ℕ} (hiN : i < N) (hi : b ≤ f i) :
    ((i + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range N, rankCutoff a b (f k) := by
  have hhead : ∑ k ∈ Finset.range (i + 1), rankCutoff a b (f k) = ((i + 1 : ℕ) : ℝ) := by
    calc
      _ = ∑ _k ∈ Finset.range (i + 1), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact rankCutoff_eq_one hab (hi.trans (hanti (by simpa using Finset.mem_range.mp hk)))
      _ = ((i + 1 : ℕ) : ℝ) := by simp
  rw [← hhead]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_of_lt hiN)) (fun k _ _ => rankCutoff_nonneg a b (f k))

/-- Convergent cutoff sums prevent upcrossings of every rank. -/
theorem ranked_coordinate_converges_of_cutoffs {f : ℕ → ℕ → ℝ}
    (hf : ∀ n k, 0 ≤ f n k) (hanti : ∀ n, Antitone (f n))
    (hzero : ∀ n k, n + 1 ≤ k → f n k = 0)
    (hbound : ∃ S : ℝ, ∀ n k, f n k ≤ S)
    (htest : ∀ a b : ℝ, 0 < a → a < b → ∃ L : ℝ,
      Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), rankCutoff a b (f n k)) atTop (𝓝 L))
    (i : ℕ) : ∃ α : ℝ, Tendsto (fun n => f n i) atTop (𝓝 α) := by
  obtain ⟨S, hS⟩ := hbound
  have hbup : atTop.IsBoundedUnder (· ≤ ·) (fun n => f n i) :=
    isBoundedUnder_of ⟨S, fun n => hS n i⟩
  have hblo : atTop.IsBoundedUnder (· ≥ ·) (fun n => f n i) :=
    isBoundedUnder_of ⟨0, fun n => hf n i⟩
  apply tendsto_of_no_upcrossings (s := Set.univ) dense_univ ?_ hbup hblo
  intro a _ b _ hab
  rintro ⟨hlo, hhi⟩
  obtain ⟨n, hn⟩ := hlo.exists
  have ha : 0 < a := lt_of_le_of_lt (hf n i) hn
  obtain ⟨L, hL⟩ := htest a b ha hab
  have hLlo : L ≤ (i : ℝ) := le_of_tendsto_of_frequently hL (hlo.mono fun n hn =>
    sum_rankCutoff_le_rank (f n) (hanti n) hab (n + 1) i hn.le)
  have hLhi : ((i + 1 : ℕ) : ℝ) ≤ L := by
    apply ge_of_tendsto_of_frequently hL
    apply hhi.mono
    intro n hn
    have hiN : i < n + 1 := by
      by_contra hni
      rw [hzero n i (Nat.le_of_not_gt hni)] at hn
      linarith
    exact rank_le_sum_rankCutoff (f n) (hanti n) hab hiN hn.le
  norm_num at hLhi
  linarith

/-- Tests supported in the positive half-line can be evaluated on padded positive coordinates. -/
theorem sum_test_eq_alphaPlusAt (a : Draft.Array) (n : ℕ) (f : ℝ → ℝ)
    (hzero : ∀ x, x ≤ 0 → f x = 0) :
    (∑ j : Fin (n + 1), f ((a n).val j / (n + 1 : ℕ))) =
      ∑ k ∈ Finset.range (n + 1), f (alphaPlusAt a n k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => f (alphaPlusAt a n k))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [alphaPlusAt, dite_eq_left j.is_lt]
  by_cases hx : 0 ≤ (a n).val j
  · rw [max_eq_left hx]
  · have hnorm : (a n).val j / (n + 1 : ℕ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) (Nat.cast_nonneg _)
    simp only [hzero _ hnorm, max_eq_right (le_of_not_ge hx), zero_div, hzero 0 le_rfl]

/-- Negative-half-line tests correspond to the reversed padded negative coordinates. -/
theorem sum_test_eq_alphaMinusAt (a : Draft.Array) (n : ℕ) (f : ℝ → ℝ)
    (hzero : ∀ x, x ≤ 0 → f x = 0) :
    (∑ j : Fin (n + 1), f (-((a n).val j / (n + 1 : ℕ)))) =
      ∑ k ∈ Finset.range (n + 1), f (alphaMinusAt a n k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => f (alphaMinusAt a n k))]
  have hm : (∑ k : Fin (n + 1), f (alphaMinusAt a n k)) =
      ∑ k : Fin (n + 1), f (max (-(a n).val k) 0 / (n + 1 : ℕ)) := by
    simpa only [alphaMinusAt, dite_eq_left (Fin.is_lt _), Fin.revPerm_apply, Fin.rev,
      Nat.add_sub_add_right] using
      (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n + 1)))
        (fun k => f (max (-(a n).val k) 0 / (n + 1 : ℕ))))
  rw [hm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← neg_div]
  by_cases hx : 0 ≤ -(a n).val j
  · rw [max_eq_left hx]
  · have hnorm : -(a n).val j / (n + 1 : ℕ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) (Nat.cast_nonneg _)
    simp only [hzero _ hnorm, max_eq_right (le_of_not_ge hx), zero_div, hzero 0 le_rfl]

/-- Both padded alpha families are uniformly bounded by the convergent square mass. -/
theorem exists_alphaAt_bound {a : Draft.Array} {d : ℝ}
    (hd : Tendsto (deltaAt a) atTop (𝓝 d)) :
    ∃ S : ℝ, (∀ n k, alphaPlusAt a n k ≤ S) ∧ ∀ n k, alphaMinusAt a n k ≤ S := by
  obtain ⟨C, hC, hb⟩ := exists_pos_deltaAt_bound hd
  refine ⟨C + 1, ?_, ?_⟩
  · intro n k
    have hs := (alphaPlusAt_sq_le_deltaAt a n k).trans (hb n)
    have hn := alphaPlusAt_nonneg a n k
    nlinarith [sq_nonneg C]
  · intro n k
    have hs := (alphaMinusAt_sq_le_deltaAt a n k).trans (hb n)
    have hn := alphaMinusAt_nonneg a n k
    nlinarith [sq_nonneg C]

/-- Every positive-side cutoff statistic converges from the power-sum hypothesis. -/
theorem plus_rankCutoff_statistics_converge {a : Draft.Array} (h : PowerSumsConverge a)
    {c d : ℝ} (hc : 0 < c) (hcd : c < d) :
    ∃ L : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range (n + 1),
      rankCutoff c d (alphaPlusAt a n k)) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := continuous_test_statistics_converge h (rankCutoff c d)
    (continuous_rankCutoff c d) hc (fun _ hx => rankCutoff_zero_near_zero hc hcd hx)
  refine ⟨L, ?_⟩
  simpa only [sum_test_eq_alphaPlusAt a _ _
    (fun x hx => rankCutoff_eq_zero hcd (hx.trans hc.le))] using hL

/-- Every negative-side cutoff statistic converges from the same signed power sums. -/
theorem minus_rankCutoff_statistics_converge {a : Draft.Array} (h : PowerSumsConverge a)
    {c d : ℝ} (hc : 0 < c) (hcd : c < d) :
    ∃ L : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range (n + 1),
      rankCutoff c d (alphaMinusAt a n k)) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := continuous_test_statistics_converge h (fun x => rankCutoff c d (-x))
    ((continuous_rankCutoff c d).comp continuous_neg) hc
    (fun x hx => rankCutoff_zero_near_zero hc hcd (by simpa only [abs_neg] using hx))
  refine ⟨L, ?_⟩
  simpa only [sum_test_eq_alphaMinusAt a _ _
    (fun x hx => rankCutoff_eq_zero hcd (hx.trans hc.le))] using hL

/-- All positive alpha coordinates converge when all positive normalized power sums converge. -/
theorem alphaPlusAt_converges_of_powerSumsConverge {a : Draft.Array} (h : PowerSumsConverge a)
    (k : ℕ) : ∃ α : ℝ, Tendsto (fun n => alphaPlusAt a n k) atTop (𝓝 α) := by
  obtain ⟨d, hd⟩ := (scalar_statistics_of_powerSumsConverge h).2
  obtain ⟨S, hp, hm⟩ := exists_alphaAt_bound hd
  apply ranked_coordinate_converges_of_cutoffs (alphaPlusAt_nonneg a) (alphaPlusAt_antitone a)
    (fun n i hi => by simp [alphaPlusAt, not_lt.mpr hi]) ⟨S, hp⟩
    (fun c d hc hcd => plus_rankCutoff_statistics_converge h hc hcd) k

/-- All negative alpha coordinates converge as well; no strict chamber order is used. -/
theorem alphaMinusAt_converges_of_powerSumsConverge {a : Draft.Array} (h : PowerSumsConverge a)
    (k : ℕ) : ∃ α : ℝ, Tendsto (fun n => alphaMinusAt a n k) atTop (𝓝 α) := by
  obtain ⟨d, hd⟩ := (scalar_statistics_of_powerSumsConverge h).2
  obtain ⟨S, hp, hm⟩ := exists_alphaAt_bound hd
  apply ranked_coordinate_converges_of_cutoffs (alphaMinusAt_nonneg a) (alphaMinusAt_antitone a)
    (fun n i hi => by simp [alphaMinusAt, not_lt.mpr hi]) ⟨S, hm⟩
    (fun c d hc hcd => minus_rankCutoff_statistics_converge h hc hcd) k

/-- Proposition 2.3, reverse implication, without an interlacing assumption. -/
theorem hasOVLimit_of_powerSumsConverge {a : Draft.Array} (h : PowerSumsConverge a) :
    HasOVLimit a := by
  apply (hasOVLimit_iff_scalarLimits a).mpr
  exact ⟨alphaPlusAt_converges_of_powerSumsConverge h,
    alphaMinusAt_converges_of_powerSumsConverge h, scalar_statistics_of_powerSumsConverge h⟩

/-- Exact source-facing reverse statement with the full hypothesis displayed. -/
theorem hasOVLimit_of_normalizedPowerSums_converge (a : Draft.Array)
    (h : ∀ p : ℕ, 0 < p → ∃ L : ℝ,
      Tendsto (fun n => normalizedPowerSum a n p) atTop (𝓝 L)) :
    HasOVLimit a :=
  hasOVLimit_of_powerSumsConverge h

/-- Proposition 2.3 in both directions, for arbitrary weakly ordered rows. -/
theorem hasOVLimit_iff_powerSumsConverge (a : Draft.Array) :
    HasOVLimit a ↔ PowerSumsConverge a := by
  constructor
  · rintro ⟨ω, hω⟩ p hp
    exact ⟨boundaryPowerSum ω p, tendsto_normalizedPowerSum_of_ovLimit hω hp⟩
  · exact hasOVLimit_of_powerSumsConverge

end OrbitalBeta.Foundations
