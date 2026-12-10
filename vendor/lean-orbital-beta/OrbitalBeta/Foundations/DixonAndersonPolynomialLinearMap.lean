module

public import OrbitalBeta.Foundations.DixonAndersonPolynomialImage
public import LaguerreGeneral.Internal.SymmetricGenerators

/-! The canonical actual finite-positive Dixon--Anderson map on real
symmetric polynomials. Uniqueness from all weak-row evaluations is proved
before choice. The choice property contains no degree bound; the bound is
recovered afterward from the proved polynomial-image theorem. -/
@[expose] public section
noncomputable section
open MeasureTheory MvPolynomial
namespace OrbitalBeta.Foundations
open Draft

/-- Evaluation on all weak decreasing rows determines ANY real polynomial.
The pinned strict-chamber identity theorem is transported by variable reversal;
no symmetry of the polynomials or positivity of coordinates is required. -/
theorem polynomial_eq_of_eval_eq_on_rows (N : ℕ)
    (p q : MvPolynomial (Fin N) ℝ)
    (h : ∀ b : Row N, eval b.val p = eval b.val q) : p = q := by
  apply rename_injective Fin.revPerm Fin.revPerm.injective
  apply LaguerreGeneral.Internal.polynomial_eq_of_eq_on_strictChamber N
  intro x hx
  rw [eval_rename, eval_rename]
  exact h ⟨x ∘ Fin.revPerm, (hx.comp_strictAnti Fin.rev_strictAnti).antitone⟩

/-- Actual existence and uniqueness precede adoption of the image polynomial.
The specification consists only of symmetry and ALL weak-row integral values. -/
theorem existsUnique_dixonAndersonPolynomialImage (t : PositiveTheta) (N : ℕ)
    (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric) :
    ∃! q : MvPolynomial (Fin (N+1)) ℝ, q.IsSymmetric ∧
      ∀ b : Row (N+1), (∫ a : Row N, eval a.val p
        ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) = eval b.val q := by
  obtain ⟨q, hq, _, hvalues⟩ := symmetricPolynomial_image_actualWeightedRootKernel t N p hp
  refine ⟨q, ⟨hq, hvalues⟩, ?_⟩
  intro r hr
  apply polynomial_eq_of_eval_eq_on_rows (N+1)
  intro b
  exact (hr.2 b).symm.trans (hvalues b)

/-- The unique actual image; the existence/uniqueness proof above is supplied
before this property-specified choice. -/
def dixonAndersonPolynomialImage (t : PositiveTheta) (N : ℕ)
    (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric) : MvPolynomial (Fin (N+1)) ℝ :=
  Classical.choose (existsUnique_dixonAndersonPolynomialImage t N p hp)

theorem dixonAndersonPolynomialImage_spec (t : PositiveTheta) (N : ℕ)
    (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric) :
    (dixonAndersonPolynomialImage t N p hp).IsSymmetric ∧
      ∀ b : Row (N+1), (∫ a : Row N, eval a.val p
        ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) =
          eval b.val (dixonAndersonPolynomialImage t N p hp) :=
  (Classical.choose_spec (existsUnique_dixonAndersonPolynomialImage t N p hp)).1

/-- Even a polynomial not initially known symmetric is identified by its
actual all-row integral values. -/
theorem dixonAndersonPolynomialImage_unique (t : PositiveTheta) (N : ℕ)
    (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric)
    (q : MvPolynomial (Fin (N+1)) ℝ)
    (hq : ∀ b : Row (N+1), (∫ a : Row N, eval a.val p
      ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) = eval b.val q) :
    q = dixonAndersonPolynomialImage t N p hp := by
  apply polynomial_eq_of_eval_eq_on_rows (N+1)
  intro b
  exact (hq b).symm.trans ((dixonAndersonPolynomialImage_spec t N p hp).2 b)

/-- Degree preservation follows from image uniqueness, and is not built into
the selected representative's defining property. -/
theorem totalDegree_dixonAndersonPolynomialImage_le (t : PositiveTheta) (N : ℕ)
    (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric) :
    (dixonAndersonPolynomialImage t N p hp).totalDegree ≤ p.totalDegree := by
  obtain ⟨q, _, hdegree, hvalues⟩ := symmetricPolynomial_image_actualWeightedRootKernel t N p hp
  rw [← dixonAndersonPolynomialImage_unique t N p hp q hvalues]
  exact hdegree

theorem dixonAndersonPolynomialImage_add (t : PositiveTheta) (N : ℕ)
    (p q : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric) (hq : q.IsSymmetric) :
    dixonAndersonPolynomialImage t N (p+q) (hp.add hq) =
      dixonAndersonPolynomialImage t N p hp + dixonAndersonPolynomialImage t N q hq := by
  symm
  apply dixonAndersonPolynomialImage_unique t N (p+q) (hp.add hq)
  intro b
  simp only [map_add]
  rw [integral_add (integrable_polynomial_actualWeightedRootKernel (.finite t) N p b)
    (integrable_polynomial_actualWeightedRootKernel (.finite t) N q b),
    (dixonAndersonPolynomialImage_spec t N p hp).2 b,
    (dixonAndersonPolynomialImage_spec t N q hq).2 b]

theorem dixonAndersonPolynomialImage_smul (t : PositiveTheta) (N : ℕ)
    (c : ℝ) (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric) :
    dixonAndersonPolynomialImage t N (c • p) (hp.smul c) =
      c • dixonAndersonPolynomialImage t N p hp := by
  symm
  apply dixonAndersonPolynomialImage_unique t N (c • p) (hp.smul c)
  intro b
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C]
  rw [integral_const_mul, (dixonAndersonPolynomialImage_spec t N p hp).2 b]

/-- The actual probability link preserves every real constant. -/
@[simp] theorem dixonAndersonPolynomialImage_C (t : PositiveTheta) (N : ℕ) (c : ℝ) :
    dixonAndersonPolynomialImage t N (C c) (IsSymmetric.C c) = C c := by
  symm
  apply dixonAndersonPolynomialImage_unique t N (C c) (IsSymmetric.C c)
  intro b
  simp

/-- The canonical real-linear polynomial link on the existing Mathlib
symmetric-subalgebra carriers. It represents the actual ALL weak-row link. -/
def dixonAndersonPolynomialLinearMap (t : PositiveTheta) (N : ℕ) :
    symmetricSubalgebra (Fin N) ℝ →ₗ[ℝ] symmetricSubalgebra (Fin (N+1)) ℝ where
  toFun p := ⟨dixonAndersonPolynomialImage t N p.val p.property,
    (dixonAndersonPolynomialImage_spec t N p.val p.property).1⟩
  map_add' p q := Subtype.ext (dixonAndersonPolynomialImage_add t N p.val q.val p.property q.property)
  map_smul' c p := Subtype.ext (dixonAndersonPolynomialImage_smul t N c p.val p.property)

theorem dixonAndersonPolynomialLinearMap_integral (t : PositiveTheta) (N : ℕ)
    (p : symmetricSubalgebra (Fin N) ℝ) (b : Row (N+1)) :
    (∫ a : Row N, eval a.val p.val
      ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) =
        eval b.val (dixonAndersonPolynomialLinearMap t N p).val :=
  (dixonAndersonPolynomialImage_spec t N p.val p.property).2 b

theorem totalDegree_dixonAndersonPolynomialLinearMap_le (t : PositiveTheta) (N : ℕ)
    (p : symmetricSubalgebra (Fin N) ℝ) :
    (dixonAndersonPolynomialLinearMap t N p).val.totalDegree ≤ p.val.totalDegree :=
  totalDegree_dixonAndersonPolynomialImage_le t N p.val p.property

/-- Exact source-facing integral formula for the constructed actual DA kernel. -/
theorem dixonAndersonPolynomialLinearMap_dixonAnderson_integral
    (t : PositiveTheta) (n : ℕ) (p : symmetricSubalgebra (Fin (n+1)) ℝ)
    (b : Row (n+2)) :
    (∫ a : Row (n+1), eval a.val p.val ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      eval b.val (dixonAndersonPolynomialLinearMap t (n+1) p).val :=
  dixonAndersonPolynomialLinearMap_integral t (n+1) p b

end OrbitalBeta.Foundations
