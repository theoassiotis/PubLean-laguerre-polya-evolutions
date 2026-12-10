module

public import OrbitalBeta.Foundations.WeightedTrace
public import OrbitalBeta.Foundations.InterlacingSquareGap
public import OrbitalBeta.Foundations.TraceMoments
public import LaguerreGeneral.Internal.ResidueElementary
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! The second trace identity of actual weighted deletion roots, including
signed weak rows and all multiplicities. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

lemma two_mul_coeff_rowPolynomial_sub_two {N : ℕ} (hN : 2 ≤ N) (a : Row N) :
    2 * (rowPolynomial a).coeff (N-2) = (rowSum a)^2 - ∑ i, a.val i ^ 2 := by
  have hp := congrArg (MvPolynomial.eval a.val)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℝ 2 (by decide))
  have had : Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} := by decide
  norm_num [had, Finset.sum_filter, MvPolynomial.esymm_one,
    MvPolynomial.psum, MvPolynomial.eval_sum, MvPolynomial.eval_pow, MvPolynomial.eval_X] at hp
  have hc := LaguerreGeneral.Internal.nodal_coeff_card_sub Finset.univ a.val 2
    (by simpa using hN)
  simp only [Finset.card_univ, Fintype.card_fin, neg_one_sq, one_mul] at hc
  change (rowPolynomial a).coeff (N-2) = _ at hc
  rw [hc]
  rw [← LaguerreGeneral.Internal.eval_esymm_eq_sum] 
  change 2 * MvPolynomial.eval a.val (MvPolynomial.esymm (Fin N) ℝ 2) = _
  change _ = (∑ i, a.val i)^2 - ∑ i, a.val i ^ 2
  nlinarith

/-- The lost square trace is determined by the actual first two deletion
coefficients; weights need only sum to one for this algebraic identity. -/
theorem rowSquareSum_sub_eq_weighted {N : ℕ} (b : Row (N+1)) (a : Row N)
    (w : Fin (N+1) → ℝ) (hsum : ∑ j, w j = 1)
    (hc : rowCoefficients a = deletionCoefficients b w) :
    (∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2 =
      2 * (∑ j, w j * b.val j ^ 2) - (∑ j, w j * b.val j)^2 := by
  classical
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst N
    have hw : w 0 = 1 := by simpa using hsum
    simp [hw]
    ring
  by_cases hN1 : N = 1
  · subst N
    have ht := rowSum_sub_eq_weighted_trace b a w hsum hc
    simp [rowSum, Fin.sum_univ_succ] at ht hsum ⊢
    have ha : a.val 0 = b.val 0 + b.val 1 - (w 0 * b.val 0 + w 1 * b.val 1) := by linarith
    have hw : w 1 = 1 - w 0 := by linarith
    rw [ha, hw]
    ring
  have hN2 : 2 ≤ N := by omega
  have ha := two_mul_coeff_rowPolynomial_sub_two hN2 a
  have hb := two_mul_coeff_rowPolynomial_sub_two (by omega : 2 ≤ N+1) b
  have hp (j : Fin (N+1)) :
      (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b.val k))).coeff (N-2) =
        (rowPolynomial b).coeff (N-1) - rowSum b * b.val j + b.val j ^ 2 := by
    let Q := ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b.val k))
    have hprod : rowPolynomial b = (Polynomial.X - Polynomial.C (b.val j)) * Q := by
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hcard : (Finset.univ.erase j : Finset (Fin (N+1))).card = N := by simp
    have hq : Q.coeff (N-1) = -(rowSum b - b.val j) := by
      have h := Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ.erase j) b.val
        (by simpa only [hcard] using hN)
      rw [hcard, Finset.sum_erase_eq_sub (f := b.val) (Finset.mem_univ j)] at h
      exact h
    have he := congrArg (fun P : Polynomial ℝ => P.coeff (N-1)) hprod
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at he
    have hidx : N-1 = (N-2)+1 := by omega
    rw [hidx, Polynomial.coeff_X_mul] at he
    rw [← hidx, hq] at he
    change Q.coeff (N-2) = _
    linarith
  have hcoef := congrFun hc (N-2)
  change (rowPolynomial a).coeff (N-2) = (deletionPolynomial b w).coeff (N-2) at hcoef
  simp only [deletionPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, hp] at hcoef
  have hexp : (∑ j, w j * ((rowPolynomial b).coeff (N-1) - rowSum b * b.val j + b.val j ^ 2)) =
      (rowPolynomial b).coeff (N-1) - rowSum b * (∑ j, w j * b.val j) + ∑ j, w j * b.val j ^ 2 := by
    simp_rw [mul_add, mul_sub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    congr 1
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexp] at hcoef
  have ht := rowSum_sub_eq_weighted_trace b a w hsum hc
  have hidx : N+1-2 = N-1 := by omega
  rw [hidx] at hb
  have hsa : rowSum a = rowSum b - ∑ j, w j * b.val j := by linarith
  rw [hsa] at ha
  nlinarith

theorem weightedRoot_square_trace (N : ℕ) (hex : WeightedRootExistence N)
    (p : Row (N+1) × positiveWeightSimplex (N+1)) :
    (∑ i, p.1.val i ^ 2) - ∑ i, (weightedRoot N hex p).val i ^ 2 =
      2 * (∑ j, p.2.val j * p.1.val j ^ 2) - (∑ j, p.2.val j * p.1.val j)^2 :=
  rowSquareSum_sub_eq_weighted p.1 (weightedRoot N hex p) p.2.val p.2.property.2
    (weightedRoot_coefficients N hex p)

theorem weightedRoot_square_gap_nonneg (N : ℕ) (hex : WeightedRootExistence N)
    (p : Row (N+1) × positiveWeightSimplex (N+1)) :
    0 ≤ (∑ i, p.1.val i ^ 2) - ∑ i, (weightedRoot N hex p).val i ^ 2 :=
  sub_nonneg.mpr (interlaces_square_sum_le (weightedRoot_interlaces N hex p))

theorem weightedRoot_square_gap_le (N : ℕ) (hex : WeightedRootExistence N)
    (p : Row (N+1) × positiveWeightSimplex (N+1)) :
    (∑ i, p.1.val i ^ 2) - ∑ i, (weightedRoot N hex p).val i ^ 2 ≤
      2 * ∑ j, p.2.val j * p.1.val j ^ 2 := by
  rw [weightedRoot_square_trace]
  exact sub_le_self _ (sq_nonneg _)

theorem weightedRoot_zeroPaddedRow_sq_distance_le (N : ℕ) (hex : WeightedRootExistence N)
    (p : Row (N+1) × positiveWeightSimplex (N+1)) :
    (∑ i, (p.1.val i - (zeroPaddedRow (weightedRoot N hex p)).val i)^2) ≤
      2 * ∑ j, p.2.val j * p.1.val j ^ 2 :=
  (interlaces_zeroPaddedRow_sq_distance_le (weightedRoot_interlaces N hex p)).trans
    (weightedRoot_square_gap_le N hex p)

lemma measurable_rowSquareSum (N : ℕ) : Measurable (fun a : Row N => ∑ i, a.val i ^ 2) :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_subtype_coe).pow_const 2

lemma measurable_weightedSquareGap {N : ℕ} (b : Fin N → ℝ) :
    Measurable (fun w : Fin N → ℝ =>
      2 * weightedTrace (fun j => b j ^ 2) w - (weightedTrace b w)^2) := by
  unfold weightedTrace
  fun_prop

/-- Exact distribution of the square-mass loss under the actual root kernel. -/
theorem weightedRootKernel_map_squareGap (N : ℕ) (hex : WeightedRootExistence N)
    (θ : Theta) (b : Row (N+1)) :
    Measure.map (fun a : Row N => (∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2)
      (weightedRootKernel N hex θ b) =
      Measure.map (fun w : Fin (N+1) → ℝ =>
        2 * weightedTrace (fun j => b.val j ^ 2) w - (weightedTrace b.val w)^2)
        (weightLaw (N+1) θ) := by
  have hm : Measurable (fun a : Row N => (∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2) :=
    measurable_const.sub (measurable_rowSquareSum N)
  rw [weightedRootKernel, samplingKernel_map _ _ _ _ hm]
  have he : (fun w : positiveWeightSimplex (N+1) =>
      (∑ i, b.val i ^ 2) - ∑ i, (weightedRoot N hex (b,w)).val i ^ 2) =
      (fun w : positiveWeightSimplex (N+1) =>
        2 * weightedTrace (fun j => b.val j ^ 2) w.val - (weightedTrace b.val w.val)^2) :=
    funext fun w => weightedRoot_square_trace N hex (b,w)
  rw [he, ← weightSimplexLaw_map (Nat.succ_pos N) θ,
    Measure.map_map (measurable_weightedSquareGap b.val) measurable_subtype_coe]
  rfl

/-- Actual gap integrability is supplied by the established finite Dirichlet
first and second moments and the exact pushforward identity. -/
theorem integrable_squareGap_weightedRootKernel (N : ℕ) (hex : WeightedRootExistence N)
    (t : PositiveTheta) (b : Row (N+1)) :
    Integrable (fun a : Row N => (∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2)
      (weightedRootKernel N hex (.finite t) b) := by
  have hg := ((integrable_weightedTrace (Nat.succ_pos N) t
    (fun j => b.val j ^ 2)).const_mul 2).sub
      (integrable_weightedTrace_sq (Nat.succ_pos N) t b.val)
  have hi : Integrable (fun x : ℝ => x)
      (Measure.map (fun w : Fin (N+1) → ℝ =>
        2 * weightedTrace (fun j => b.val j ^ 2) w - (weightedTrace b.val w)^2)
        (weightLaw (N+1) (.finite t))) :=
    (integrable_map_measure (by fun_prop)
      (measurable_weightedSquareGap b.val).aemeasurable).mpr hg
  rw [← weightedRootKernel_map_squareGap N hex (.finite t) b] at hi
  exact (integrable_map_measure (by fun_prop)
    (measurable_const.sub (measurable_rowSquareSum N)).aemeasurable).mp hi

theorem integrable_rowSquareSum_weightedRootKernel (N : ℕ) (hex : WeightedRootExistence N)
    (t : PositiveTheta) (b : Row (N+1)) :
    Integrable (fun a : Row N => ∑ i, a.val i ^ 2)
      (weightedRootKernel N hex (.finite t) b) := by
  have h := (integrable_const (∑ i, b.val i ^ 2)).sub
    (integrable_squareGap_weightedRootKernel N hex t b)
  exact h.congr (Filter.Eventually.of_forall fun a => by
    change (∑ i, b.val i ^ 2) - ((∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2) = _
    ring)

theorem integral_squareGap_weightedRootKernel_nonneg (N : ℕ) (hex : WeightedRootExistence N)
    (t : PositiveTheta) (b : Row (N+1)) :
    0 ≤ ∫ a : Row N, ((∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2)
      ∂weightedRootKernel N hex (.finite t) b := by
  apply integral_nonneg_of_ae
  filter_upwards [weightedRootKernel_ae_interlaces N hex (.finite t) b] with a ha
  exact sub_nonneg.mpr (interlaces_square_sum_le ha)

/-- Exact expected square-mass loss; every signed weak upper row and N=0 are
included. There is no integrability premise in this statement. -/
theorem integral_squareGap_weightedRootKernel (N : ℕ) (hex : WeightedRootExistence N)
    (t : PositiveTheta) (b : Row (N+1)) :
    (∫ a : Row N, ((∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2)
      ∂weightedRootKernel N hex (.finite t) b) =
      2 * (∑ i, b.val i ^ 2) / (N+1 : ℕ) -
        (t.val * (rowSum b)^2 + ∑ i, b.val i ^ 2) /
          ((N+1 : ℕ) * ((N+1 : ℕ) * t.val + 1)) := by
  have he : (∫ a : Row N, ((∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2)
      ∂weightedRootKernel N hex (.finite t) b) =
      ∫ w : Fin (N+1) → ℝ,
        (2 * weightedTrace (fun j => b.val j ^ 2) w - (weightedTrace b.val w)^2)
          ∂dirichletWeights (N+1) t := by
    have hm : Measurable (fun a : Row N => (∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2) :=
      measurable_const.sub (measurable_rowSquareSum N)
    have hi := congrArg (fun μ : Measure ℝ => ∫ x, x ∂μ)
      (weightedRootKernel_map_squareGap N hex (.finite t) b)
    rw [integral_map hm.aemeasurable (by fun_prop),
      integral_map (measurable_weightedSquareGap b.val).aemeasurable (by fun_prop)] at hi
    exact hi
  rw [he, integral_sub
    ((integrable_weightedTrace (Nat.succ_pos N) t (fun j => b.val j ^ 2)).const_mul 2)
    (integrable_weightedTrace_sq (Nat.succ_pos N) t b.val), integral_const_mul,
    integral_weightedTrace (Nat.succ_pos N) t,
    integral_weightedTrace_sq (Nat.succ_pos N) t]
  simp only [rowSum, Nat.succ_eq_add_one]
  ring

theorem integral_squareGap_weightedRootKernel_le (N : ℕ) (hex : WeightedRootExistence N)
    (t : PositiveTheta) (b : Row (N+1)) :
    (∫ a : Row N, ((∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2)
      ∂weightedRootKernel N hex (.finite t) b) ≤
      2 * (∑ i, b.val i ^ 2) / (N+1 : ℕ) := by
  rw [integral_squareGap_weightedRootKernel]
  apply sub_le_self
  apply div_nonneg
  · exact add_nonneg (mul_nonneg t.property.le (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) t.property.le) zero_le_one)

theorem integral_squareGap_dixonAnderson_le (t : PositiveTheta) (n : ℕ) (b : Row (n+2)) :
    (∫ a : Row (n+1), ((∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2)
      ∂OrbitalBeta.dixonAnderson (.finite t) n b) ≤
      2 * (∑ i, b.val i ^ 2) / (n+2 : ℕ) :=
  integral_squareGap_weightedRootKernel_le (n+1) (OrbitalBeta.weightedRootExistence (n+1)) t b

theorem integrable_squareGap_dixonAnderson (t : PositiveTheta) (n : ℕ) (b : Row (n+2)) :
    Integrable (fun a : Row (n+1) => (∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2)
      (OrbitalBeta.dixonAnderson (.finite t) n b) :=
  integrable_squareGap_weightedRootKernel (n+1) (OrbitalBeta.weightedRootExistence (n+1)) t b

end OrbitalBeta.Foundations
