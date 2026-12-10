module

public import OrbitalBeta.Foundations.GammaSignedRowCharacteristic
public import OrbitalBeta.Foundations.WeightedRootNormalizedGap

/-! Quantitative stability of the actual Dirichlet trace characteristic
function under one actual Dixon--Anderson deletion. Both signed profiles and
all measurability/integrability inputs are supplied. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- The actual finite Dirichlet trace characteristic function. -/
def finiteTraceCharacteristic (t : PositiveTheta) {N : ℕ} (b : Row N) (s : ℝ) : ℂ :=
  charFun ((dirichletWeights N t).map (weightedTrace b.val)) s

theorem measurable_finiteTraceCharacteristic (t : PositiveTheta) (N : ℕ) (s : ℝ) :
    Measurable (fun b : Row N => finiteTraceCharacteristic t b s) := by
  have hm : Measurable (fun p : Row N × (Fin N → ℝ) =>
      Complex.exp ((s : ℂ) * (weightedTrace p.1.val p.2 : ℂ) * Complex.I)) := by
    have hw : Measurable (fun p : Row N × (Fin N → ℝ) => weightedTrace p.1.val p.2) :=
      Finset.measurable_fun_sum _ (fun j _ =>
        ((measurable_pi_apply j).comp measurable_snd).mul
          ((measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_fst)))
    exact Complex.measurable_exp.comp
      ((measurable_const.mul (Complex.measurable_ofReal.comp hw)).mul measurable_const)
  have h := hm.stronglyMeasurable.integral_prod_right' (ν := dirichletWeights N t)
  have heq : (fun b : Row N => finiteTraceCharacteristic t b s) =
      fun b => ∫ w, Complex.exp ((s : ℂ) * (weightedTrace b.val w : ℂ) * Complex.I)
        ∂dirichletWeights N t := by
    funext b
    rw [finiteTraceCharacteristic, charFun_apply_real,
      integral_map (measurable_weightedTrace b.val).aemeasurable (by fun_prop)]
  rw [heq]
  exact h.measurable

theorem norm_finiteTraceCharacteristic_le_one (t : PositiveTheta) {N : ℕ}
    (b : Row N) (s : ℝ) : ‖finiteTraceCharacteristic t b s‖ ≤ 1 :=
  norm_charFun_le_one s

theorem integrable_finiteTraceCharacteristic (t : PositiveTheta) (N : ℕ) (s : ℝ)
    (P : Measure (Row N)) [IsFiniteMeasure P] :
    Integrable (fun b : Row N => finiteTraceCharacteristic t b s) P := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_finiteTraceCharacteristic t N s).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun b => norm_finiteTraceCharacteristic_le_one t b s

theorem finiteTraceSecondMoment_nonneg (t : PositiveTheta) {N : ℕ} (b : Row N) :
    0 ≤ finiteTraceSecondMoment t b := by
  unfold finiteTraceSecondMoment
  exact div_nonneg
    (add_nonneg (mul_nonneg t.property.le (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (by have ht := t.property; positivity))

/-- Square-root L2 membership from an actual nonnegative integrable function. -/
theorem memLp_two_sqrt_of_integrable_nonneg {S : Type*} [MeasurableSpace S]
    {P : Measure S} {F : S → ℝ} (hF : Integrable F P) (hn : ∀ x, 0 ≤ F x) :
    MemLp (fun x => Real.sqrt (F x)) 2 P := by
  apply (memLp_two_iff_integrable_sq hF.aemeasurable.sqrt.aestronglyMeasurable).mpr
  exact hF.congr (Filter.Eventually.of_forall fun x => (Real.sq_sqrt (hn x)).symm)

/-- Genuine probability-space Cauchy--Schwarz for a square root. -/
theorem integral_sqrt_le_sqrt_integral {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {F : S → ℝ}
    (hF : Integrable F P) (hn : ∀ x, 0 ≤ F x) :
    (∫ x, Real.sqrt (F x) ∂P) ≤ Real.sqrt (∫ x, F x ∂P) := by
  have hLp := memLp_two_sqrt_of_integrable_nonneg hF hn
  have h := integral_abs_mul_le_sqrt_sq_moments hLp
    (memLp_const (1 : ℝ) : MemLp (fun _ : S => (1 : ℝ)) 2 P)
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul] at h
  have ha : (fun x => |Real.sqrt (F x)|) = fun x => Real.sqrt (F x) :=
    funext fun x => abs_of_nonneg (Real.sqrt_nonneg _)
  have hs : (fun x => (Real.sqrt (F x))^2) = F := funext fun x => Real.sq_sqrt (hn x)
  rwa [ha, hs] at h

theorem sum_signedRowGammaCoefficients_sub {N : ℕ} (a : Row N) (b : Row (N+1)) :
    (∑ v : Bool × Fin (N+1), (signedRowGammaCoefficients a (N+1) v -
      signedRowGammaCoefficients b (N+1) v)) = rowSum a / (N : ℝ) - rowSum b / (N+1 : ℕ) := by
  rw [Finset.sum_sub_distrib, sum_signedRowGammaCoefficients a (Nat.le_succ N),
    sum_signedRowGammaCoefficients b le_rfl]

theorem sum_sq_signedRowGammaCoefficients_sub {N : ℕ} (a : Row N) (b : Row (N+1)) :
    (∑ v : Bool × Fin (N+1), (signedRowGammaCoefficients a (N+1) v -
      signedRowGammaCoefficients b (N+1) v)^2) = normalizedSignedPartsDistanceSq a b := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ i : Fin (N+1), (rowPositiveAt a i.val / (N : ℝ) - rowPositiveAt b i.val / (N+1 : ℕ))^2) +
    (∑ i : Fin (N+1), (-rowNegativeAt a i.val / (N : ℝ) - -rowNegativeAt b i.val / (N+1 : ℕ))^2) = _
  unfold normalizedSignedPartsDistanceSq
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i hi
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    ring

/-- Actual common-Gamma coupling applied to the TWO signed profiles. -/
theorem norm_charFun_unnormalizedGammaTrace_sub_le_signedDistance
    (t : PositiveTheta) {N : ℕ} (a : Row N) (b : Row (N+1)) (s : ℝ) :
    ‖charFun ((gammaTraceNoise t).map (unnormalizedGammaTrace t a)) s -
      charFun ((gammaTraceNoise t).map (unnormalizedGammaTrace t b)) s‖ ≤
        |s| * Real.sqrt ((rowSum a / (N : ℝ) - rowSum b / (N+1 : ℕ))^2 +
          normalizedSignedPartsDistanceSq a b / t.val) := by
  have h := norm_charFun_gammaCoefficientTrace_sub_le t
    (signedRowGammaCoefficients a (N+1)) (signedRowGammaCoefficients b (N+1)) s
  rw [charFun_signedRowGammaCoefficients t a (Nat.le_succ N),
    charFun_signedRowGammaCoefficients t b le_rfl,
    sum_signedRowGammaCoefficients_sub, sum_sq_signedRowGammaCoefficients_sub] at h
  exact h

/-- Pointwise three-term actual trace characteristic error. -/
theorem norm_finiteTraceCharacteristic_sub_le (t : PositiveTheta) {N : ℕ}
    (hN : 0 < N) (a : Row N) (b : Row (N+1)) (s : ℝ) :
    ‖finiteTraceCharacteristic t a s - finiteTraceCharacteristic t b s‖ ≤
      |s| * (Real.sqrt (finiteTraceSecondMoment t a / ((N : ℝ) * t.val)) +
        Real.sqrt ((rowSum a / (N : ℝ) - rowSum b / (N+1 : ℕ))^2 +
          normalizedSignedPartsDistanceSq a b / t.val) +
        Real.sqrt (finiteTraceSecondMoment t b / ((N+1 : ℕ) * t.val))) := by
  have ha := norm_charFun_dirichlet_sub_gammaTrace_le t hN a s
  have hb := norm_charFun_dirichlet_sub_gammaTrace_le t (Nat.succ_pos N) b s
  rw [integral_weightedTrace_sq_eq t hN a] at ha
  rw [integral_weightedTrace_sq_eq t (Nat.succ_pos N) b] at hb
  have hg := norm_charFun_unnormalizedGammaTrace_sub_le_signedDistance t a b s
  let A := finiteTraceCharacteristic t a s
  let B := finiteTraceCharacteristic t b s
  let G := charFun ((gammaTraceNoise t).map (unnormalizedGammaTrace t a)) s
  let H := charFun ((gammaTraceNoise t).map (unnormalizedGammaTrace t b)) s
  have he : A-B = (A-G)+(G-H)+(H-B) := by ring
  change ‖A-B‖ ≤ _
  rw [he]
  calc
    _ ≤ (‖A-G‖ + ‖G-H‖) + ‖H-B‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = (‖A-G‖ + ‖G-H‖) + ‖B-H‖ := by rw [norm_sub_rev H B]
    _ ≤ _ := (add_le_add (add_le_add ha hg) hb).trans_eq (by ring)

/-- The explicit three-square-root stability scale. Here M=N+1 and the
upper normalized square mass is q=S2(b)/M². -/
def finiteTraceStabilityScale (t : PositiveTheta) {N : ℕ} (b : Row (N+1)) : ℝ :=
  Real.sqrt (finiteTraceSecondMoment t b / ((N : ℝ) * t.val)) +
    Real.sqrt ((4 * ((∑ i, b.val i ^ 2) / (N+1 : ℕ)^2) / (N+1 : ℕ) +
      3 * ((∑ i, b.val i ^ 2) / (N+1 : ℕ)^2) / (N : ℝ)^2) / t.val) +
    Real.sqrt (finiteTraceSecondMoment t b / ((N+1 : ℕ) * t.val))

/-- Expected characteristic stability under the ACTUAL one-step kernel,
with all lower-row moments and signed-profile errors supplied internally. -/
theorem integral_norm_finiteTraceCharacteristic_sub_le (t : PositiveTheta) {N : ℕ}
    (hN : 0 < N) (b : Row (N+1)) (s : ℝ) :
    (∫ a : Row N, ‖finiteTraceCharacteristic t a s - finiteTraceCharacteristic t b s‖
      ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) ≤
        |s| * finiteTraceStabilityScale t b := by
  let P := weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let F : Row N → ℝ := fun a => finiteTraceSecondMoment t a / ((N : ℝ) * t.val)
  let H : Row N → ℝ := fun a =>
    (rowSum a / (N : ℝ) - rowSum b / (N+1 : ℕ))^2 + normalizedSignedPartsDistanceSq a b / t.val
  let C := Real.sqrt (finiteTraceSecondMoment t b / ((N+1 : ℕ) * t.val))
  let q := (∑ i, b.val i ^ 2) / (N+1 : ℕ)^2
  have hM := integrable_finiteTraceSecondMoment_weightedRootKernel hN
    (OrbitalBeta.weightedRootExistence N) t b
  have hD := integrable_normalizedSignedPartsDistanceSq_weightedRootKernel hN
    (OrbitalBeta.weightedRootExistence N) t b
  have hE := integrable_normalizedMeanError_sq_weightedRootKernel hN
    (OrbitalBeta.weightedRootExistence N) t b
  have hF : Integrable F P := hM.div_const _
  have hH : Integrable H P := hE.add (hD.div_const _)
  have hFn (a : Row N) : 0 ≤ F a :=
    div_nonneg (finiteTraceSecondMoment_nonneg t a) (mul_nonneg (Nat.cast_nonneg _) t.property.le)
  have hHn (a : Row N) : 0 ≤ H a :=
    add_nonneg (sq_nonneg _) (div_nonneg (normalizedSignedPartsDistanceSq_nonneg a b) t.property.le)
  have hSF : Integrable (fun a => Real.sqrt (F a)) P :=
    (memLp_two_sqrt_of_integrable_nonneg hF hFn).integrable (by norm_num)
  have hSH : Integrable (fun a => Real.sqrt (H a)) P :=
    (memLp_two_sqrt_of_integrable_nonneg hH hHn).integrable (by norm_num)
  have hEF : (∫ a, F a ∂P) = finiteTraceSecondMoment t b / ((N : ℝ) * t.val) := by
    change (∫ a : Row N, finiteTraceSecondMoment t a / ((N : ℝ) * t.val)
      ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) = _
    rw [integral_div, integral_finiteTraceSecondMoment_weightedRootKernel hN
      (OrbitalBeta.weightedRootExistence N) t b]
  have hEH : (∫ a, H a ∂P) ≤ (4*q/(N+1 : ℕ) + 3*q/(N : ℝ)^2) / t.val := by
    change (∫ a : Row N,
      (rowSum a / (N : ℝ) - rowSum b / (N+1 : ℕ))^2 + normalizedSignedPartsDistanceSq a b / t.val
      ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) ≤ _
    rw [integral_add hE (hD.div_const _), integral_div]
    have hm := integral_normalizedMeanError_sq_weightedRootKernel_le hN
      (OrbitalBeta.weightedRootExistence N) t b
    have hd := integral_normalizedSignedPartsDistanceSq_weightedRootKernel_le hN
      (OrbitalBeta.weightedRootExistence N) t b
    exact (add_le_add hm (div_le_div_of_nonneg_right hd t.property.le)).trans_eq (by dsimp [q]; ring)
  have hJF := integral_sqrt_le_sqrt_integral hF hFn
  rw [hEF] at hJF
  have hJH := (integral_sqrt_le_sqrt_integral hH hHn).trans (Real.sqrt_le_sqrt hEH)
  have hi : Integrable (fun a : Row N =>
      ‖finiteTraceCharacteristic t a s - finiteTraceCharacteristic t b s‖) P := by
    simpa only [Pi.sub_apply] using
      ((integrable_finiteTraceCharacteristic t N s P).sub
        (integrable_const (finiteTraceCharacteristic t b s))).norm
  have hr : Integrable (fun a : Row N =>
      |s| * (Real.sqrt (F a) + Real.sqrt (H a) + C)) P :=
    ((hSF.add hSH).add (integrable_const C)).const_mul _
  have hmono := integral_mono_ae hi hr
    (Filter.Eventually.of_forall fun a => norm_finiteTraceCharacteristic_sub_le t hN a b s)
  have hsum : (∫ a, |s| * (Real.sqrt (F a) + Real.sqrt (H a) + C) ∂P) =
      |s| * ((∫ a, Real.sqrt (F a) ∂P) + (∫ a, Real.sqrt (H a) ∂P) + C) := by
    have hsplit := integral_add (hSF.add hSH) (integrable_const C)
    have hsplit2 := integral_add hSF hSH
    simp only [Pi.add_apply] at hsplit hsplit2
    rw [integral_const_mul, hsplit, hsplit2, integral_const, probReal_univ, one_smul]
  have hfinal := (hmono.trans_eq hsum).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hJF hJH) le_rfl) (abs_nonneg s))
  exact hfinal

/-- Exact source-facing actual DA specialization, with positive lower rank. -/
theorem integral_norm_finiteTraceCharacteristic_sub_dixonAnderson_le
    (t : PositiveTheta) (n : ℕ) (b : Row (n+2)) (s : ℝ) :
    (∫ a : Row (n+1), ‖finiteTraceCharacteristic t a s - finiteTraceCharacteristic t b s‖
      ∂OrbitalBeta.dixonAnderson (.finite t) n b) ≤ |s| * finiteTraceStabilityScale t b :=
  integral_norm_finiteTraceCharacteristic_sub_le t (Nat.succ_pos n) b s

end OrbitalBeta.Foundations
