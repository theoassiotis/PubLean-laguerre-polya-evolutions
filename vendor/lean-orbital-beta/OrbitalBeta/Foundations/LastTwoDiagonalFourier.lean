module

public import OrbitalBeta.Foundations.OrbitalBesselRealRepresentation
public import OrbitalBeta.Foundations.FiniteTraceCharacteristicStability
public import Mathlib.MeasureTheory.Integral.Prod

/-! Exact backward recursion and decoupling of the actual LAST two finite
orbital diagonals. No exchangeability or asymptotic input is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft


/-- Actual last-two-diagonal characteristic integrand, previous frequency s
and last frequency u. The upper rank is n+2, so both coordinates exist. -/
def lastTwoDiagonalIntegrand (n : ℕ) (s u : ℝ) (p : OrbitalPrefix (n+2)) : ℂ :=
  Complex.exp ((s : ℂ) * (prefixDiagonal (n+1) (Fin.last n).castSucc p : ℂ) * Complex.I +
    (u : ℂ) * (prefixDiagonal (n+1) (Fin.last (n+1)) p : ℂ) * Complex.I)

def lastTwoDiagonalFourier (t : PositiveTheta) (n : ℕ) (b : Row (n+2)) (s u : ℝ) : ℂ :=
  ∫ p, lastTwoDiagonalIntegrand n s u p ∂orbitalBetaPrefix (.finite t) (n+1) b

lemma measurable_lastTwoDiagonalIntegrand (n : ℕ) (s u : ℝ) :
    Measurable (lastTwoDiagonalIntegrand n s u) := by
  unfold lastTwoDiagonalIntegrand
  exact Complex.continuous_exp.measurable.comp
    (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_prefixDiagonal (n+1) (Fin.last n).castSucc))).mul measurable_const).add
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (measurable_prefixDiagonal (n+1) (Fin.last (n+1))))).mul measurable_const))

lemma norm_lastTwoDiagonalIntegrand (n : ℕ) (s u : ℝ) (p : OrbitalPrefix (n+2)) :
    ‖lastTwoDiagonalIntegrand n s u p‖ = 1 := by
  simp [lastTwoDiagonalIntegrand, Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.mul_im]

theorem integrable_lastTwoDiagonalIntegrand (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) (s u : ℝ) :
    Integrable (lastTwoDiagonalIntegrand n s u) (orbitalBetaPrefix (.finite t) (n+1) b) := by
  have : IsProbabilityMeasure (orbitalBetaPrefix (.finite t) (n+1) b) :=
    (orbitalBetaPrefix_isMarkov (.finite t) (n+1)).isProbabilityMeasure b
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_lastTwoDiagonalIntegrand n s u).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p => le_of_eq (norm_lastTwoDiagonalIntegrand n s u p)

private theorem integral_prefixDiagonal_characteristic (t : PositiveTheta) (n : ℕ)
    (b : Row (n+1)) (i : Fin (n+1)) (s : ℝ) :
    (∫ p, Complex.exp ((s : ℂ) * (prefixDiagonal n i p : ℂ) * Complex.I)
      ∂orbitalBetaPrefix (.finite t) n b) = finiteTraceCharacteristic t b s := by
  calc
    _ = charFun ((orbitalBetaPrefix (.finite t) n b).map (prefixDiagonal n i)) s := by
      rw [charFun_apply_real, integral_map (measurable_prefixDiagonal n i).aemeasurable (by fun_prop)]
    _ = _ := congrArg (fun μ : Measure ℝ => charFun μ s)
      (map_prefixDiagonal_orbitalBetaPrefix t n b i)

/-- Exact conditional characteristic recursion for the last two ACTUAL
finite-prefix diagonals, on every signed weak/tied upper row. -/
theorem lastTwoDiagonalFourier_eq_integral (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) (s u : ℝ) :
    lastTwoDiagonalFourier t n b s u =
      ∫ a : Row (n+1), Complex.exp ((u : ℂ) * ((rowSum b-rowSum a : ℝ) : ℂ) * Complex.I) *
        finiteTraceCharacteristic t a s ∂OrbitalBeta.dixonAnderson (.finite t) n b := by
  unfold lastTwoDiagonalFourier
  rw [integral_complex_orbitalBetaPrefix_succ t n b _
    (measurable_lastTwoDiagonalIntegrand n s u) (integrable_lastTwoDiagonalIntegrand t n b s u)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun a => by
    calc
      _ = ∫ p : OrbitalPrefix (n+1),
          Complex.exp ((u : ℂ) * ((rowSum b-rowSum a : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((s : ℂ) * (prefixDiagonal n (Fin.last n) p : ℂ) * Complex.I)
              ∂orbitalBetaPrefix (.finite t) n a := by
        apply integral_congr_ae
        filter_upwards [finiteOrbital_top_ae (OrbitalBeta.dixonAnderson (.finite t)) n a] with p hp
        simp only [lastTwoDiagonalIntegrand, prefixDiagonal_castSucc, prefixDiagonal_last, hp]
        rw [← Complex.exp_add]
        congr 1
        ring
      _ = _ := by rw [integral_const_mul, integral_prefixDiagonal_characteristic]

lemma norm_lostTraceCharacteristicExponential {N : ℕ} (b : Row (N+1)) (a : Row N) (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * ((rowSum b-rowSum a : ℝ) : ℂ) * Complex.I)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma measurable_lostTraceCharacteristicExponential {N : ℕ} (b : Row (N+1)) (u : ℝ) :
    Measurable (fun a : Row N =>
      Complex.exp ((u : ℂ) * ((rowSum b-rowSum a : ℝ) : ℂ) * Complex.I)) :=
  Complex.measurable_exp.comp ((measurable_const.mul
    (Complex.measurable_ofReal.comp (measurable_lostTrace b))).mul measurable_const)

theorem integrable_lostTraceCharacteristicExponential (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) (u : ℝ) :
    Integrable (fun a : Row (n+1) =>
      Complex.exp ((u : ℂ) * ((rowSum b-rowSum a : ℝ) : ℂ) * Complex.I))
      (OrbitalBeta.dixonAnderson (.finite t) n b) := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_lostTraceCharacteristicExponential b u).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun a => le_of_eq (norm_lostTraceCharacteristicExponential b a u)

/-- The actual lost trace has the actual upper Dirichlet trace CF. -/
theorem integral_lostTraceCharacteristicExponential (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) (u : ℝ) :
    (∫ a : Row (n+1), Complex.exp ((u : ℂ) * ((rowSum b-rowSum a : ℝ) : ℂ) * Complex.I)
      ∂OrbitalBeta.dixonAnderson (.finite t) n b) = finiteTraceCharacteristic t b u := by
  calc
    _ = charFun ((OrbitalBeta.dixonAnderson (.finite t) n b).map
        (fun a => rowSum b-rowSum a)) u := by
      rw [charFun_apply_real, integral_map (measurable_lostTrace b).aemeasurable (by fun_prop)]
    _ = _ := by rw [dixonAnderson_map_trace]; rfl

theorem integrable_lastTwo_conditionalCharacteristic (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) (s u : ℝ) :
    Integrable (fun a : Row (n+1) =>
      Complex.exp ((u : ℂ) * ((rowSum b-rowSum a : ℝ) : ℂ) * Complex.I) *
        finiteTraceCharacteristic t a s) (OrbitalBeta.dixonAnderson (.finite t) n b) := by
  apply (integrable_const (1 : ℝ)).mono'
    ((measurable_lostTraceCharacteristicExponential b u).mul
      (measurable_finiteTraceCharacteristic t (n+1) s)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun a => by
    dsimp only [Pi.mul_apply]
    rw [norm_mul, norm_lostTraceCharacteristicExponential, one_mul]
    exact norm_finiteTraceCharacteristic_le_one t a s

theorem integrable_finiteTraceCharacteristic_error (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) (s : ℝ) :
    Integrable (fun a : Row (n+1) =>
      ‖finiteTraceCharacteristic t a s - finiteTraceCharacteristic t b s‖)
      (OrbitalBeta.dixonAnderson (.finite t) n b) :=
  ((integrable_finiteTraceCharacteristic t (n+1) s _).sub (integrable_const _)).norm

/-- Actual last-two characteristic decoupling: the only remaining error is
stability of the actual scalar conditional CF under one deletion step. -/
theorem norm_lastTwoDiagonalFourier_sub_product_le (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) (s u : ℝ) :
    ‖lastTwoDiagonalFourier t n b s u -
      finiteTraceCharacteristic t b s * finiteTraceCharacteristic t b u‖ ≤
      ∫ a : Row (n+1), ‖finiteTraceCharacteristic t a s - finiteTraceCharacteristic t b s‖
        ∂OrbitalBeta.dixonAnderson (.finite t) n b := by
  have hp := integrable_lostTraceCharacteristicExponential t n b u
  have hprod := integrable_lastTwo_conditionalCharacteristic t n b s u
  have hc := hp.mul_const (finiteTraceCharacteristic t b s)
  have he : finiteTraceCharacteristic t b s * finiteTraceCharacteristic t b u =
      ∫ a : Row (n+1),
        Complex.exp ((u : ℂ) * ((rowSum b-rowSum a : ℝ) : ℂ) * Complex.I) *
          finiteTraceCharacteristic t b s ∂OrbitalBeta.dixonAnderson (.finite t) n b := by
    rw [integral_mul_const, integral_lostTraceCharacteristicExponential]
    ring
  calc
    _ = ‖∫ a : Row (n+1),
        Complex.exp ((u : ℂ) * ((rowSum b-rowSum a : ℝ) : ℂ) * Complex.I) *
          (finiteTraceCharacteristic t a s-finiteTraceCharacteristic t b s)
            ∂OrbitalBeta.dixonAnderson (.finite t) n b‖ := by
      rw [lastTwoDiagonalFourier_eq_integral, he, ← integral_sub hprod hc]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun a => by ring)
    _ ≤ ∫ a : Row (n+1),
        ‖Complex.exp ((u : ℂ) * ((rowSum b-rowSum a : ℝ) : ℂ) * Complex.I) *
          (finiteTraceCharacteristic t a s-finiteTraceCharacteristic t b s)‖
            ∂OrbitalBeta.dixonAnderson (.finite t) n b := norm_integral_le_integral_norm _
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun a => by
        dsimp only
        rw [norm_mul, norm_lostTraceCharacteristicExponential, one_mul]

end OrbitalBeta.Foundations
