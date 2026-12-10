module

public import OrbitalBeta.Foundations.GammaCoefficientCoupling
public import OrbitalBeta.Foundations.InterlacingSquareGap

/-! Actual characteristic functions of arbitrary finite Gamma coefficient
traces and of their TWO zero-padded signed row profiles. The positive and
negative coordinates retain their separate decreasing order. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- Any injectively indexed finite family uses the actual common independent
Gamma noise, with its actual normalized coordinate laws supplied. -/
theorem charFun_gammaIndexedTrace_eq_prod {ι : Type*} [Fintype ι]
    (t : PositiveTheta) (c : ι → ℝ) (index : ι → ℕ) (hindex : Function.Injective index)
    (s : ℝ) :
    charFun ((gammaTraceNoise t).map (fun g => ∑ i, c i * (g (index i)/t.val))) s =
      ∏ i, (Complex.exp (Complex.I * (c i : ℂ) * (s : ℂ)) * gammaFactor (c i) t.val s) := by
  have hi := (gammaTraceNoise_iIndepFun t).precomp hindex
  have hit := hi.comp (fun i y => c i * (y/t.val)) (fun _ => by fun_prop)
  have hterm (i : ι) :
      (gammaTraceNoise t).map (fun g => c i * (g (index i)/t.val)) =
        (gammaMeasure t.val t.val).map (fun y : ℝ => c i * y) := by
    change (gammaTraceNoise t).map
      ((fun y : ℝ => c i * y) ∘ (fun g : ℕ → ℝ => g (index i)/t.val)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), gammaTraceNoise_map_normalized_eval]
  have hcf := congrFun (hit.charFun_map_fun_sum_eq_prod
    (fun i => (show Measurable (fun g : ℕ → ℝ => c i * (g (index i)/t.val)) from
      measurable_const.mul ((measurable_pi_apply _).div_const _)).aemeasurable)) s
  simpa only [Finset.prod_apply, hterm, charFun_uncentered_normalizedGamma] using hcf

theorem charFun_gammaIndexedTrace {ι : Type*} [Fintype ι]
    (t : PositiveTheta) (c : ι → ℝ) (index : ι → ℕ) (hindex : Function.Injective index)
    (s : ℝ) :
    charFun ((gammaTraceNoise t).map (fun g => ∑ i, c i * (g (index i)/t.val))) s =
      Complex.exp (Complex.I * ((∑ i, c i : ℝ) : ℂ) * (s : ℂ)) *
        ∏ i, gammaFactor (c i) t.val s := by
  rw [charFun_gammaIndexedTrace_eq_prod t c index hindex s,
    Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 2
  simp only [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]

/-- Closed product formula for the actual enum-indexed common Gamma trace. -/
theorem charFun_gammaCoefficientTrace {ι : Type*} [Fintype ι]
    (t : PositiveTheta) (c : ι → ℝ) (s : ℝ) :
    charFun ((gammaTraceNoise t).map (gammaCoefficientTrace t c)) s =
      Complex.exp (Complex.I * ((∑ i, c i : ℝ) : ℂ) * (s : ℂ)) *
        ∏ i, gammaFactor (c i) t.val s :=
  charFun_gammaIndexedTrace t c gammaCoordinateIndex gammaCoordinateIndex_injective s

/-- The SAME closed product for the existing actual row Gamma trace. This
does not identify its coordinate enumeration pointwise with the generic one. -/
theorem charFun_unnormalizedGammaTrace_row (t : PositiveTheta) {M : ℕ}
    (b : Row M) (s : ℝ) :
    charFun ((gammaTraceNoise t).map (unnormalizedGammaTrace t b)) s =
      Complex.exp (Complex.I * ((rowSum b / (M : ℝ) : ℝ) : ℂ) * (s : ℂ)) *
        ∏ i : Fin M, gammaFactor (b.val i / (M : ℝ)) t.val s := by
  change charFun ((gammaTraceNoise t).map (fun g : ℕ → ℝ =>
    ∑ i : Fin M, (b.val i / (M : ℝ)) * (g i.val / t.val))) s = _
  simpa only [rowSum, Finset.sum_div] using
    charFun_gammaIndexedTrace t (fun i : Fin M => b.val i / (M : ℝ))
      (fun i => i.val) Fin.val_injective s

/-- The two genuine signed profiles, padded to a COMMON length K. True is the
positive profile and false is minus the absolute negative profile. -/
def signedRowGammaCoefficients {M : ℕ} (b : Row M) (K : ℕ) : Bool × Fin K → ℝ :=
  fun v => if v.1 then rowPositiveAt b v.2.val / (M : ℝ)
    else -rowNegativeAt b v.2.val / (M : ℝ)

/-- Finite summation of a genuinely zero-padded sequence. -/
theorem sum_fin_zero_padded {M K : ℕ} (hMK : M ≤ K) (f : ℕ → ℝ)
    (hf : ∀ i, M ≤ i → f i = 0) :
    (∑ i : Fin K, f i.val) = ∑ i : Fin M, f i.val := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset (Finset.range_mono hMK)
  intro i hiK hiM
  exact hf i (Nat.le_of_not_lt (by simpa only [Finset.mem_range] using hiM))

/-- The signed coordinate profiles recover the exact row sum. -/
theorem sum_rowPositiveAt_sub_rowNegativeAt {M : ℕ} (b : Row M) :
    (∑ i : Fin M, rowPositiveAt b i.val) - (∑ i : Fin M, rowNegativeAt b i.val) = rowSum b := by
  have hn : (∑ i : Fin M, rowNegativeAt b i.val) =
      ∑ i : Fin M, max (-b.val i) 0 := by
    simpa only [rowNegativeAt, dite_eq_left (Fin.is_lt _), Fin.revPerm_apply] using
      Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin M)) (fun i => max (-b.val i) 0)
  rw [hn, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [rowPositiveAt, dite_eq_left i.is_lt]
  by_cases h : 0 ≤ b.val i
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]

/-- A common profile length does not change the signed mean coefficient. -/
theorem sum_signedRowGammaCoefficients {M K : ℕ} (b : Row M) (hMK : M ≤ K) :
    (∑ v : Bool × Fin K, signedRowGammaCoefficients b K v) = rowSum b / (M : ℝ) := by
  have hp := sum_fin_zero_padded hMK (rowPositiveAt b)
    (fun i hi => by simp [rowPositiveAt, not_lt.mpr hi])
  have hn := sum_fin_zero_padded hMK (rowNegativeAt b)
    (fun i hi => by simp [rowNegativeAt, not_lt.mpr hi])
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ i : Fin K, rowPositiveAt b i.val / (M : ℝ)) +
    (∑ i : Fin K, -rowNegativeAt b i.val / (M : ℝ)) = _
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_neg_distrib, hp, hn]
  calc
    _ = ((∑ i : Fin M, rowPositiveAt b i.val) -
        (∑ i : Fin M, rowNegativeAt b i.val)) / (M : ℝ) := by ring
    _ = _ := by rw [sum_rowPositiveAt_sub_rowNegativeAt]

/-- Finite product of a genuinely one-padded sequence. -/
theorem prod_fin_one_padded {M K : ℕ} {R : Type*} [CommMonoid R]
    (hMK : M ≤ K) (f : ℕ → R) (hf : ∀ i, M ≤ i → f i = 1) :
    (∏ i : Fin K, f i.val) = ∏ i : Fin M, f i.val := by
  rw [Fin.prod_univ_eq_prod_range, Fin.prod_univ_eq_prod_range]
  symm
  apply Finset.prod_subset (Finset.range_mono hMK)
  intro i hiK hiM
  exact hf i (Nat.le_of_not_lt (by simpa only [Finset.mem_range] using hiM))

/-- Both padded signed profiles give exactly the original row's centered
Gamma-factor product; this retains the separately ordered negative profile. -/
theorem prod_gammaFactor_signedRowGammaCoefficients {M K : ℕ}
    (b : Row M) (hMK : M ≤ K) (θ s : ℝ) :
    (∏ v : Bool × Fin K, gammaFactor (signedRowGammaCoefficients b K v) θ s) =
      ∏ i : Fin M, gammaFactor (b.val i / (M : ℝ)) θ s := by
  have hp := prod_fin_one_padded hMK (fun k => gammaFactor (rowPositiveAt b k / (M : ℝ)) θ s)
    (fun i hi => by simp [rowPositiveAt, not_lt.mpr hi, gammaFactor])
  have hn := prod_fin_one_padded hMK (fun k => gammaFactor (-rowNegativeAt b k / (M : ℝ)) θ s)
    (fun i hi => by simp [rowNegativeAt, not_lt.mpr hi, gammaFactor])
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  change (∏ i : Fin K, gammaFactor (rowPositiveAt b i.val / (M : ℝ)) θ s) *
    (∏ i : Fin K, gammaFactor (-rowNegativeAt b i.val / (M : ℝ)) θ s) = _
  rw [hp, hn]
  have hneg : (∏ i : Fin M, gammaFactor (-rowNegativeAt b i.val / (M : ℝ)) θ s) =
      ∏ i : Fin M, gammaFactor (-(max (-b.val i) 0 / (M : ℝ))) θ s := by
    simpa only [rowNegativeAt, dite_eq_left (Fin.is_lt _), Fin.revPerm_apply, neg_div] using
      Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin M))
        (fun i => gammaFactor (-(max (-b.val i) 0 / (M : ℝ))) θ s)
  rw [hneg, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [rowPositiveAt, dite_eq_left i.is_lt]
  rw [← max_div_div_right (Nat.cast_nonneg M), zero_div,
    ← max_div_div_right (Nat.cast_nonneg M), zero_div, neg_div]
  exact gammaFactor_split_max (b.val i / (M : ℝ)) θ s

/-- Actual enum-indexed Gamma trace of the TWO signed profiles has exactly
the old row Gamma trace characteristic function. All zero padding is proved. -/
theorem charFun_signedRowGammaCoefficients {M K : ℕ}
    (t : PositiveTheta) (b : Row M) (hMK : M ≤ K) (s : ℝ) :
    charFun ((gammaTraceNoise t).map (gammaCoefficientTrace t (signedRowGammaCoefficients b K))) s =
      charFun ((gammaTraceNoise t).map (unnormalizedGammaTrace t b)) s := by
  rw [charFun_gammaCoefficientTrace, sum_signedRowGammaCoefficients b hMK,
    prod_gammaFactor_signedRowGammaCoefficients b hMK, charFun_unnormalizedGammaTrace_row]

/-- Equality of the actual laws, established by ordinary scalar Fourier
uniqueness. No pointwise equality of the two Gamma enumerations is asserted. -/
theorem gammaCoefficientTrace_signedRow_law {M K : ℕ}
    (t : PositiveTheta) (b : Row M) (hMK : M ≤ K) :
    (gammaTraceNoise t).map (gammaCoefficientTrace t (signedRowGammaCoefficients b K)) =
      (gammaTraceNoise t).map (unnormalizedGammaTrace t b) := by
  apply Measure.ext_of_charFun
  funext s
  exact charFun_signedRowGammaCoefficients t b hMK s

end OrbitalBeta.Foundations
