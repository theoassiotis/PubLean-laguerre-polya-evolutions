module

public import OrbitalBeta.Foundations.WeightedRootSquareTrace
public import OrbitalBeta.Foundations.FiniteDiagonalMoments

/-! Normalized signed-profile stability under one actual deletion step.
The lower rank is positive whenever its normalization is used. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- Squared distance of the two separately ordered signed profiles, at each
row's OWN rank normalization, padded to the upper rank. -/
def normalizedSignedPartsDistanceSq {N : ℕ} (a : Row N) (b : Row (N+1)) : ℝ :=
  (∑ i : Fin (N+1), (rowPositiveAt b i.val / (N+1 : ℕ) - rowPositiveAt a i.val / (N : ℝ))^2) +
    ∑ i : Fin (N+1), (rowNegativeAt b i.val / (N+1 : ℕ) - rowNegativeAt a i.val / (N : ℝ))^2

lemma normalizedSignedPartsDistanceSq_nonneg {N : ℕ} (a : Row N) (b : Row (N+1)) :
    0 ≤ normalizedSignedPartsDistanceSq a b :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma normalized_coordinate_sq_le {N : ℕ} (hN : 0 < N) (x y : ℝ) :
    (x / (N+1 : ℕ) - y / (N : ℝ))^2 ≤
      2 * (x-y)^2 / (N+1 : ℕ)^2 + 2 * y^2 / ((N : ℝ)^2 * (N+1 : ℕ)^2) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm : ((N+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have he : x / (N+1 : ℕ) - y / (N : ℝ) =
      (x-y) / (N+1 : ℕ) - y / ((N : ℝ) * (N+1 : ℕ)) := by
    push_cast
    field_simp
    ring
  rw [he]
  calc
    _ ≤ 2 * ((x-y)/(N+1 : ℕ))^2 + 2 * (y/((N : ℝ)*(N+1 : ℕ)))^2 := by
      nlinarith [sq_nonneg ((x-y)/(N+1 : ℕ) + y/((N : ℝ)*(N+1 : ℕ)))]
    _ = _ := by
      simp only [div_pow, mul_pow]
      ring

/-- Deterministic normalized profile error, charged to the actual square gap
and the normalization change. -/
theorem normalizedSignedPartsDistanceSq_le {N : ℕ} (hN : 0 < N)
    {a : Row N} {b : Row (N+1)} (h : Interlaces a b) :
    normalizedSignedPartsDistanceSq a b ≤
      2 * ((∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2) / (N+1 : ℕ)^2 +
        2 * (∑ i, a.val i ^ 2) / ((N : ℝ)^2 * (N+1 : ℕ)^2) := by
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (N+1)) _ =>
    normalized_coordinate_sq_le hN (rowPositiveAt b i.val) (rowPositiveAt a i.val))
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (N+1)) _ =>
    normalized_coordinate_sq_le hN (rowNegativeAt b i.val) (rowNegativeAt a i.val))
  have he : normalizedSignedPartsDistanceSq a b ≤
      2 * ((∑ i : Fin (N+1), (rowPositiveAt b i.val-rowPositiveAt a i.val)^2) +
        ∑ i : Fin (N+1), (rowNegativeAt b i.val-rowNegativeAt a i.val)^2) / (N+1 : ℕ)^2 +
      2 * ((∑ i : Fin (N+1), rowPositiveAt a i.val ^ 2) +
        ∑ i : Fin (N+1), rowNegativeAt a i.val ^ 2) / ((N : ℝ)^2 * (N+1 : ℕ)^2) := by
    unfold normalizedSignedPartsDistanceSq
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hp hn
    convert add_le_add hp hn using 1
    ring
  rw [sum_rowParts_sq_padded] at he
  exact he.trans (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (interlaces_signedParts_sq_distance_le h) (by norm_num : (0:ℝ) ≤ 2))
        (sq_nonneg (((N+1 : ℕ) : ℝ)))) le_rfl)

theorem normalizedSignedPartsDistanceSq_le_upper {N : ℕ} (hN : 0 < N)
    {a : Row N} {b : Row (N+1)} (h : Interlaces a b) :
    normalizedSignedPartsDistanceSq a b ≤
      2 * ((∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2) / (N+1 : ℕ)^2 +
        2 * (∑ i, b.val i ^ 2) / ((N : ℝ)^2 * (N+1 : ℕ)^2) :=
  (normalizedSignedPartsDistanceSq_le hN h).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (interlaces_square_sum_le h) (by norm_num : (0:ℝ) ≤ 2))
      (mul_nonneg (sq_nonneg (N : ℝ)) (sq_nonneg (((N+1 : ℕ) : ℝ))))))

lemma measurable_rowPositiveAt (N k : ℕ) : Measurable (fun a : Row N => rowPositiveAt a k) := by
  unfold rowPositiveAt
  split_ifs
  · exact ((measurable_pi_apply _).comp measurable_subtype_coe).max measurable_const
  · exact measurable_const

lemma measurable_rowNegativeAt (N k : ℕ) : Measurable (fun a : Row N => rowNegativeAt a k) := by
  unfold rowNegativeAt
  split_ifs
  · exact (((measurable_pi_apply _).comp measurable_subtype_coe).neg).max measurable_const
  · exact measurable_const

lemma measurable_normalizedSignedPartsDistanceSq {N : ℕ} (b : Row (N+1)) :
    Measurable (fun a : Row N => normalizedSignedPartsDistanceSq a b) := by
  unfold normalizedSignedPartsDistanceSq
  apply Measurable.add
  · apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_const.sub ((measurable_rowPositiveAt N i.val).div_const _)).pow_const 2
  · apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_const.sub ((measurable_rowNegativeAt N i.val).div_const _)).pow_const 2

theorem integrable_normalizedSignedPartsDistanceSq_weightedRootKernel
    {N : ℕ} (hN : 0 < N) (hex : WeightedRootExistence N) (t : PositiveTheta) (b : Row (N+1)) :
    Integrable (fun a : Row N => normalizedSignedPartsDistanceSq a b)
      (weightedRootKernel N hex (.finite t) b) := by
  have hi := (((integrable_squareGap_weightedRootKernel N hex t b).const_mul 2).div_const
    (((N+1 : ℕ) : ℝ)^2)).add
      (integrable_const (2 * (∑ i, b.val i ^ 2) / ((N : ℝ)^2 * (N+1 : ℕ)^2)))
  apply hi.mono' (measurable_normalizedSignedPartsDistanceSq b).aestronglyMeasurable
  filter_upwards [weightedRootKernel_ae_interlaces N hex (.finite t) b] with a ha
  rw [Real.norm_eq_abs, abs_of_nonneg (normalizedSignedPartsDistanceSq_nonneg a b)]
  exact normalizedSignedPartsDistanceSq_le_upper hN ha

/-- Expected normalized profile error is at most 4q/M+2q/N^2, where
M=N+1 and q is the upper row's rank-normalized square mass. -/
theorem integral_normalizedSignedPartsDistanceSq_weightedRootKernel_le
    {N : ℕ} (hN : 0 < N) (hex : WeightedRootExistence N) (t : PositiveTheta) (b : Row (N+1)) :
    (∫ a : Row N, normalizedSignedPartsDistanceSq a b
      ∂weightedRootKernel N hex (.finite t) b) ≤
      4 * ((∑ i, b.val i ^ 2) / (N+1 : ℕ)^2) / (N+1 : ℕ) +
        2 * ((∑ i, b.val i ^ 2) / (N+1 : ℕ)^2) / (N : ℝ)^2 := by
  have hg := (((integrable_squareGap_weightedRootKernel N hex t b).const_mul 2).div_const
    (((N+1 : ℕ) : ℝ)^2))
  have hc : Integrable (fun _ : Row N =>
      2 * (∑ i, b.val i ^ 2) / ((N : ℝ)^2 * (N+1 : ℕ)^2))
      (weightedRootKernel N hex (.finite t) b) := integrable_const _
  have hmono := integral_mono_ae
    (integrable_normalizedSignedPartsDistanceSq_weightedRootKernel hN hex t b) (hg.add hc)
    (show (fun a : Row N => normalizedSignedPartsDistanceSq a b) ≤ᵐ[weightedRootKernel N hex (.finite t) b]
      (fun a => 2 * ((∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2) / (N+1 : ℕ)^2 +
        2 * (∑ i, b.val i ^ 2) / ((N : ℝ)^2 * (N+1 : ℕ)^2)) from by
      filter_upwards [weightedRootKernel_ae_interlaces N hex (.finite t) b] with a ha
      exact normalizedSignedPartsDistanceSq_le_upper hN ha)
  simp only [Pi.add_apply] at hmono
  rw [integral_add hg hc, integral_div, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono
  have hgap := integral_squareGap_weightedRootKernel_le N hex t b
  have hbound := add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgap (by norm_num : (0:ℝ) ≤ 2))
      (sq_nonneg (((N+1 : ℕ) : ℝ))))
        (le_refl (2 * (∑ i, b.val i ^ 2) / ((N : ℝ)^2 * (N+1 : ℕ)^2)))

  calc
    _ ≤ _ := hmono.trans hbound
    _ = _ := by ring

/-- The already established actual conditional second-moment identity,
reindexed by the POSITIVE lower rank. No empty-lower-row claim is made. -/
theorem integral_finiteTraceSecondMoment_weightedRootKernel {N : ℕ} (hN : 0 < N)
    (hex : WeightedRootExistence N) (t : PositiveTheta) (b : Row (N+1)) :
    (∫ a : Row N, finiteTraceSecondMoment t a
      ∂weightedRootKernel N hex (.finite t) b) = finiteTraceSecondMoment t b := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact integral_finiteTraceSecondMoment_dixonAnderson t n b

theorem integrable_finiteTraceSecondMoment_weightedRootKernel {N : ℕ} (hN : 0 < N)
    (hex : WeightedRootExistence N) (t : PositiveTheta) (b : Row (N+1)) :
    Integrable (finiteTraceSecondMoment t) (weightedRootKernel N hex (.finite t) b) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact integrable_finiteTraceSecondMoment_dixonAnderson t n b

/-- The normalized lower mean has a genuine square-integrable error. -/
theorem integrable_normalizedMeanError_sq_weightedRootKernel {N : ℕ} (hN : 0 < N)
    (hex : WeightedRootExistence N) (t : PositiveTheta) (b : Row (N+1)) :
    Integrable (fun a : Row N => (rowSum a / (N : ℝ) - rowSum b / (N+1 : ℕ))^2)
      (weightedRootKernel N hex (.finite t) b) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hi := (((memLp_two_rowSum_dixonAnderson t n b).mul_const
    (((n+1 : ℕ) : ℝ)⁻¹)).sub (memLp_const (rowSum b / (n+2 : ℕ)))).integrable_sq
  exact hi.congr (Filter.Eventually.of_forall fun a => by
    dsimp
    ring)

/-- Exact normalized mean-error variance, for a positive lower rank. -/
theorem integral_normalizedMeanError_sq_weightedRootKernel {N : ℕ} (hN : 0 < N)
    (hex : WeightedRootExistence N) (t : PositiveTheta) (b : Row (N+1)) :
    (∫ a : Row N, (rowSum a / (N : ℝ) - rowSum b / (N+1 : ℕ))^2
      ∂weightedRootKernel N hex (.finite t) b) =
      variance (weightedTrace b.val) (dirichletWeights (N+1) t) / (N : ℝ)^2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hv := variance_eq_integral (μ := OrbitalBeta.dixonAnderson (.finite t) n b)
    (measurable_lostTrace b).aemeasurable
  rw [integral_lostTrace] at hv
  have he (a : Row (n+1)) :
      (rowSum a / (n+1 : ℕ) - rowSum b / (n+2 : ℕ))^2 =
        ((rowSum b - rowSum a) - rowSum b / (n+2 : ℕ))^2 / (n+1 : ℕ)^2 := by
    have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm : ((n+2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  calc
    _ = (∫ a : Row (n+1), ((rowSum b-rowSum a) - rowSum b / (n+2 : ℕ))^2
        ∂OrbitalBeta.dixonAnderson (.finite t) n b) / (n+1 : ℕ)^2 := by
      rw [← integral_div]
      exact integral_congr_ae (Filter.Eventually.of_forall he)
    _ = variance (fun a : Row (n+1) => rowSum b-rowSum a)
        (OrbitalBeta.dixonAnderson (.finite t) n b) / (n+1 : ℕ)^2 := by rw [← hv]
    _ = _ := by
      rw [variance_lostTrace, variance_weightedTrace (by omega) t b.val]
      rfl

lemma variance_weightedTrace_le_normalizedSquareMass {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (b : Fin N → ℝ) :
    variance (weightedTrace b) (dirichletWeights N t) ≤
      ((∑ i, b i ^ 2) / (N : ℝ)^2) / t.val := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hq : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : 0 < (N : ℝ)^2 * ((N : ℝ)*t.val+1) :=
    mul_pos (sq_pos_of_pos hn)
      (add_pos_of_nonneg_of_pos (mul_nonneg hn.le t.property.le) zero_lt_one)
  have ht : 0 < (N : ℝ)^2 * t.val := mul_pos (sq_pos_of_pos hn) t.property
  rw [variance_weightedTrace hN t b]
  calc
    _ ≤ ((N : ℝ) * ∑ i, b i ^ 2) / ((N : ℝ)^2 * ((N : ℝ)*t.val+1)) :=
      div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hd.le
    _ ≤ (∑ i, b i ^ 2) / ((N : ℝ)^2 * t.val) := by
      apply (div_le_div_iff₀ hd ht).mpr
      nlinarith [mul_nonneg hq (sq_nonneg (N : ℝ))]
    _ = _ := by ring

/-- Mean-error bound q/(theta*N^2), with q=S2(b)/M^2 and M=N+1. -/
theorem integral_normalizedMeanError_sq_weightedRootKernel_le {N : ℕ} (hN : 0 < N)
    (hex : WeightedRootExistence N) (t : PositiveTheta) (b : Row (N+1)) :
    (∫ a : Row N, (rowSum a / (N : ℝ) - rowSum b / (N+1 : ℕ))^2
      ∂weightedRootKernel N hex (.finite t) b) ≤
      ((∑ i, b.val i ^ 2) / (N+1 : ℕ)^2) / (t.val * (N : ℝ)^2) := by
  rw [integral_normalizedMeanError_sq_weightedRootKernel hN hex t b]
  calc
    _ ≤ (((∑ i, b.val i ^ 2) / (N+1 : ℕ)^2) / t.val) / (N : ℝ)^2 :=
      div_le_div_of_nonneg_right
        (variance_weightedTrace_le_normalizedSquareMass (Nat.succ_pos N) t b.val) (sq_nonneg _)
    _ = _ := by ring

end OrbitalBeta.Foundations
