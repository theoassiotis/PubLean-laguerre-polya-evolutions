module

public import OrbitalBeta.Foundations.AnalyticPolynomialExpansion
public import OrbitalBeta.Foundations.DunklComplexPolynomialEvaluation
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Exact coordinate differentiation of the polynomial diagonals of arbitrary
formal multilinear series. The formal identity needs no convergence or
analyticity hypothesis and permits nonsymmetric multilinear coefficients. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ]

/-- The full directional formula for a formal derivative coefficient on a
constant tuple: each original slot is replaced once, with no factorial. -/
theorem derivSeries_apply_const_eq_sum_update
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (n : ℕ) (z v : σ → ℂ) :
    p.derivSeries n (fun _ => z) v =
      ∑ k : Fin (1+n), p (1+n) (Function.update (fun _ => z) k v) := by
  classical
  simp only [FormalMultilinearSeries.derivSeries,
    ContinuousLinearMap.compFormalMultilinearSeries_apply,
    FormalMultilinearSeries.changeOriginSeries,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_coe,
    Function.comp_apply, map_sum, sum_apply, continuousMultilinearCurryFin1_apply,
    Fin.snoc_zero]
  simp_rw [FormalMultilinearSeries.changeOriginSeriesTerm_apply]
  let e : Fin (1+n) → {s : Finset (Fin (1+n)) // s.card = n} := fun k =>
    ⟨{k}ᶜ, by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
      omega⟩
  have he : Function.Bijective e := by
    constructor
    · intro k l h
      exact Finset.singleton_injective (compl_injective (Subtype.ext_iff.mp h))
    · intro s
      have hc : s.valᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, s.property]
        omega
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
      exact ⟨k, Subtype.ext (compl_eq_comm.mp hk)⟩
  refine (Fintype.sum_bijective e he _ _ fun k => ?_).symm
  change p (1+n) (Function.update (fun _ => z) k v) =
    p (1+n) (({k}ᶜ : Finset (Fin (1+n))).piecewise (fun _ => z) (fun _ => v))
  congr 1
  ext j
  by_cases hj : j = k
  · subst j
    simp
  · simp [hj]

/-- The arbitrary-direction formal derivative coefficient is the actual
linear derivative of the next multilinear diagonal. -/
theorem derivSeries_apply_const_eq_linearDeriv
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (n : ℕ) (z v : σ → ℂ) :
    p.derivSeries n (fun _ => z) v =
      (p (n+1)).linearDeriv (fun _ => z) (fun _ => v) := by
  have h := derivSeries_apply_const_eq_sum_update p n z v
  rw [Nat.add_comm 1 n] at h
  simpa only [ContinuousMultilinearMap.linearDeriv_apply] using h

/-- The full formal derivative coefficient on a diagonal is exactly the
actual complex Fréchet derivative of its next polynomial diagonal. This is
an equality of continuous linear maps, valid for arbitrary formal series. -/
theorem derivSeries_apply_const_eq_fderiv
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (n : ℕ) (z : σ → ℂ) :
    p.derivSeries n (fun _ => z) =
      fderiv ℂ (fun w : σ → ℂ => eval w (analyticPolynomialCoefficients p (n+1))) z := by
  let D : (σ → ℂ) →L[ℂ] (Fin (n+1) → σ → ℂ) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ (σ → ℂ))
  have hdiag : HasFDerivAt (fun w : σ → ℂ => p (n+1) (fun _ => w))
      (((p (n+1)).linearDeriv (fun _ => z)).comp D) z :=
    ((p (n+1)).hasFDerivAt (fun _ => z)).comp z D.hasFDerivAt
  have hfun : (fun w : σ → ℂ => eval w (analyticPolynomialCoefficients p (n+1))) =
      fun w => p (n+1) (fun _ => w) :=
    funext (eval_analyticPolynomialCoefficients p (n+1))
  rw [← hfun] at hdiag
  ext v
  rw [derivSeries_apply_const_eq_linearDeriv]
  exact (congrArg (fun L : (σ → ℂ) →L[ℂ] ℂ => L v) hdiag.fderiv).symm

variable [DecidableEq σ]

/-- The actual ordinary complex coordinate derivative of a complex polynomial.
The previously checked polynomial/global-operator agreement at coupling zero
supplies this identity without an analytic growth hypothesis. -/
theorem fderiv_eval_complexPolynomial_single (q : MvPolynomial σ ℂ) (z : σ → ℂ) (i : σ) :
    fderiv ℂ (fun w : σ → ℂ => eval w q) z (Pi.single i 1) = eval z (pderiv i q) := by
  simpa [dunklAnalytic, dunklPolynomial_apply] using
    dunklAnalytic_eval_complexPolynomial 0 i q z

/-- Evaluated formal derivative jets are the evaluated ordinary polynomial
partials of the extracted next homogeneous coefficient. No convergence,
normalization factorial, or symmetry of p_(n+1) is required. -/
theorem derivSeries_apply_const_single_eq_eval_pderiv
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (n : ℕ) (i : σ) (z : σ → ℂ) :
    p.derivSeries n (fun _ => z) (Pi.single i 1) =
      eval z (pderiv i (analyticPolynomialCoefficients p (n+1))) := by
  rw [derivSeries_apply_const_eq_fderiv]
  exact fderiv_eval_complexPolynomial_single _ z i

/-- The actual coordinate projection of Mathlib's formal derivative series. -/
def analyticCoordinateDerivativeSeries
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (i : σ) :
    FormalMultilinearSeries ℂ (σ → ℂ) ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).compFormalMultilinearSeries p.derivSeries

@[simp] theorem analyticCoordinateDerivativeSeries_apply
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (i : σ) (n : ℕ)
    (v : Fin n → σ → ℂ) :
    analyticCoordinateDerivativeSeries p i n v = p.derivSeries n v (Pi.single i 1) := rfl

/-- Exact polynomial coordinate derivative compatibility for every formal
series. This is a formal identity with no power-series convergence premise. -/
theorem analyticPolynomialCoefficients_coordinateDerivativeSeries
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (i : σ) (n : ℕ) :
    analyticPolynomialCoefficients (analyticCoordinateDerivativeSeries p i) n =
      pderiv i (analyticPolynomialCoefficients p (n+1)) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_analyticPolynomialCoefficients, analyticCoordinateDerivativeSeries_apply]
  exact derivSeries_apply_const_single_eq_eval_pderiv p n i z

end OrbitalBeta.Foundations
