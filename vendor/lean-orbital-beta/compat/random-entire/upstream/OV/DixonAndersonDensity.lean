module

public import OV.DixonAndersonResidueDensity
public import OV.ResidueProduct

/-! # AN Proposition 1.2: the density of the actual Dixon–Anderson kernel

The starting kernel is the normalized-independent-Gamma weighted-root law.
No density formula is supplied as an input. The proof includes the exact
Gamma constant, Vandermonde exponents, and null gap boundaries.
-/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

def ClosedGapCoordinates {N : ℕ} (y : Tuple (N + 1)) : Set (Fin N → ℝ) :=
  {x | ∀ i, x i ≤ y.x i.castSucc ∧ y.x i.succ ≤ x i}

theorem antitone_of_closedGapCoordinates {N : ℕ} (y : Tuple (N + 1))
    (x : Fin N → ℝ) (hx : x ∈ ClosedGapCoordinates y) : Antitone x := by
  intro i j hij
  rcases eq_or_lt_of_le hij with he | hlt
  · subst j; exact le_rfl
  · have hm : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
    exact ((hx j).1).trans ((y.ordered hm).trans (hx i).2)

/-- The absolute determinants in the implementation are exactly the positive
decreasing-chamber Vandermonde products used in AN equation (2). -/
theorem dixonAndersonDensityReal_eq_source {N : ℕ} (θ : ℝ) (y : Tuple (N + 1))
    (x : Fin N → ℝ) (hx : x ∈ ClosedGapCoordinates y) :
    dixonAndersonDensityReal θ y.x x =
      Real.Gamma ((N + 1 : ℝ) * θ) / Real.Gamma θ ^ (N + 1) *
        (∏ p ∈ OV.Ensembles.indexPairs (N + 1), (y.x p.1 - y.x p.2)) ^ (1 - 2 * θ) *
        (∏ p ∈ OV.Ensembles.indexPairs N, (x p.1 - x p.2)) *
        (∏ i, ∏ j, |x i - y.x j| ^ (θ - 1)) := by
  rw [dixonAndersonDensityReal, abs_det_vandermonde_of_antitone y.x y.ordered,
    abs_det_vandermonde_of_antitone x (antitone_of_closedGapCoordinates y x hx)]

theorem residueDensityReal_eq_standard_on_gaps {N : ℕ} (θ : ℝ) (y : Tuple (N + 1))
    (hy : StrictAnti y.x) (x : Fin N → ℝ) (hx : x ∈ OpenGapCoordinates y) :
    residueDensityReal θ y.x x = dixonAndersonDensityReal θ y.x x := by
  let r : Fin (N + 1) → ℝ := Fin.snoc x (1 : ℝ)
  have hr : r ∈ GammaRootDomain y := by
    constructor
    · simp [r]
    · intro i; simpa [r] using hx i
  have he := residueDensityReal_eq_standard θ y hy (gammaRootTuple y r hr)
    (gammaRootTuple_strictInterlaces y r hr)
  have hx' : (gammaRootTuple y r hr).x = x := by
    funext i
    simp [gammaRootTuple, r]
  rwa [hx'] at he

/-- The open and closed interlacing boxes differ by a Lebesgue-null boundary. -/
theorem open_closed_gap_restrict {N : ℕ} (y : Tuple (N + 1)) :
    (volume : Measure (Fin N → ℝ)).restrict (OpenGapCoordinates y) =
      (volume : Measure (Fin N → ℝ)).restrict (ClosedGapCoordinates y) := by
  apply Measure.restrict_congr_set
  have ho : OpenGapCoordinates y =
      Set.pi univ (fun i => Ioo (y.x i.succ) (y.x i.castSucc)) := by
    ext x
    simp [OpenGapCoordinates, Set.mem_pi, and_comm]
  have hc : ClosedGapCoordinates y =
      Icc (fun i : Fin N => y.x i.succ) (fun i => y.x i.castSucc) := by
    ext x
    simp [ClosedGapCoordinates, Set.mem_Icc, Pi.le_def, forall_and, and_comm]
  rw [ho, hc]
  exact Measure.univ_pi_Ioo_ae_eq_Icc

/-- **AN Proposition 1.2**, with the exact normalization and the existing
Gamma-sampling kernel. The top row is strictly decreasing as in the source;
the general kernel remains defined at collisions. -/
theorem dixonAndersonKernel_density {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    (dixonAndersonKernel N θ hθ y).map Tuple.x =
      ((volume : Measure (Fin N → ℝ)).restrict (ClosedGapCoordinates y)).withDensity
        (fun x => ENNReal.ofReal (dixonAndersonDensityReal θ y.x x)) := by
  rw [dixonAndersonKernel_density_residues θ hθ y hy, ← open_closed_gap_restrict]
  apply withDensity_congr_ae
  apply (ae_restrict_iff' (isOpen_openGapCoordinates y).measurableSet).mpr
  exact Filter.Eventually.of_forall (fun x hx => congrArg ENNReal.ofReal
    (residueDensityReal_eq_standard_on_gaps θ y hy x hx))

/-- The explicit Dixon–Anderson integral equals one, derived from the
probability kernel rather than taken as a Selberg-integral assumption. -/
theorem dixonAndersonDensity_normalized {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    ∫⁻ x in ClosedGapCoordinates y, ENNReal.ofReal (dixonAndersonDensityReal θ y.x x) = 1 := by
  have he := congrArg (fun μ : Measure (Fin N → ℝ) => μ univ) (dixonAndersonKernel_density θ hθ y hy)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at he
  exact he.symm.trans (by simp)

end OV.Orbital
