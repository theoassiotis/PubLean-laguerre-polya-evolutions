module

public import OrbitalBeta.Foundations.FiniteJointLaplaceBounds
public import OrbitalBeta.Foundations.DunklKernelTranslation

/-! The actual orbital representation in the fully colliding constant-row
case. This is an exact repeated-entry case, not a general orbital/Bessel
representation theorem. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- The deterministic finite prefix having every entry in every row equal to c. -/
def constantOrbitalPrefix : (N : ℕ) → ℝ → OrbitalPrefix N
  | 0, _ => ()
  | N+1, c => (constantOrbitalPrefix N c, constantRow (N+1) c)

/-- The actual finite orbital law at an all-equal upper row is a Dirac law.
The proof uses the actual collapsed Dixon-Anderson links, for every theta. -/
theorem orbitalBetaPrefix_constantRow (θ : Theta) : ∀ n c,
    orbitalBetaPrefix θ n (constantRow (n+1) c) =
      Measure.dirac (constantOrbitalPrefix (n+1) c) := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
      intro c
      have hlink : OrbitalBeta.dixonAnderson θ n (constantRow (n+2) c) =
          Measure.dirac (constantRow (n+1) c) :=
        OrbitalBeta.dixonAnderson_collapsed (OrbitalBeta.dixonAnderson_spec θ) n
          (constantRow (n+2) c) c (fun _ => rfl)
      change finiteOrbital (OrbitalBeta.dixonAnderson θ) (n+1) (constantRow (n+2) c) = _
      rw [finiteOrbital_succ_apply, Kernel.comp_apply, hlink,
        Measure.dirac_bind (Kernel.measurable _) (constantRow (n+1) c)]
      change Measure.map (fun p => (p,constantRow (n+2) c))
        (orbitalBetaPrefix θ n (constantRow (n+1) c)) = _
      rw [ih c]
      have hm : Measurable (fun p : OrbitalPrefix (n+1) => (p,constantRow (n+2) c)) :=
        measurable_id.prodMk measurable_const
      exact Measure.map_dirac' hm (constantOrbitalPrefix (n+1) c)

/-- Every actual trace-difference diagonal of a constant prefix is c. -/
theorem prefixDiagonal_constantOrbitalPrefix : ∀ n (i : Fin (n+1)) c,
    prefixDiagonal n i (constantOrbitalPrefix (n+1) c) = c := by
  intro n
  induction n with
  | zero => intro i c; rfl
  | succ n ih =>
      intro i c
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [prefixDiagonal_last]
        simp only [constantOrbitalPrefix, rowSum, constantRow, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      · rw [prefixDiagonal_castSucc]
        exact ih j c

/-- The actual joint Laplace transform for a constant upper row is the
exponential of c times the full sum of complex arguments. -/
theorem finiteJointDiagonalLaplace_constantRow (t : PositiveTheta) (n : ℕ) (c : ℝ)
    (z : Fin (n+1) → ℂ) :
    finiteJointDiagonalLaplace t n (n+1) (constantRow (n+1) c) le_rfl z =
      Complex.exp ((c : ℂ)*∑ i, z i) := by
  rw [finiteJointDiagonalLaplace, orbitalBetaPrefix_constantRow, integral_dirac]
  unfold finiteJointDiagonalIntegrand
  simp_rw [prefixDiagonal_constantOrbitalPrefix]
  congr 1
  rw [← Finset.sum_mul]
  exact mul_comm _ _

/-- Actual orbital representation at the fully colliding upper row. No
representation premise or strict-row approximation is used. -/
theorem finiteJointDiagonalLaplace_constantRow_eq_symmetricDunklTaylorSum
    (t : PositiveTheta) (n : ℕ) (c : ℝ) (z : Fin (n+1) → ℂ) :
    finiteJointDiagonalLaplace t n (n+1) (constantRow (n+1) c) le_rfl z =
      symmetricDunklTaylorSum t.val t.property.le (fun _ : Fin (n+1) => c) z := by
  rw [finiteJointDiagonalLaplace_constantRow, symmetricDunklTaylorSum_constant_spectrum]

end OrbitalBeta.Foundations
