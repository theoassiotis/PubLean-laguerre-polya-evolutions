module

public import OrbitalBeta.Draft.Definitions
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.OfFn
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
Coefficient coordinates for weak decreasing rows, with root multiplicities.
No distinctness of row coordinates is assumed, including for injectivity.
-/
@[expose] public section
noncomputable section

open MeasureTheory
open scoped BigOperators

namespace OrbitalBeta.Foundations
open Draft

instance (N : ℕ) : BorelSpace (Row N) := inferInstanceAs
  (BorelSpace {x : Fin N → ℝ // Antitone x})

instance (N : ℕ) : T2Space (Row N) := inferInstanceAs
  (T2Space {x : Fin N → ℝ // Antitone x})

instance (N : ℕ) : SecondCountableTopology (Row N) := inferInstanceAs
  (SecondCountableTopology {x : Fin N → ℝ // Antitone x})

theorem isClosed_row (N : ℕ) : IsClosed {x : Fin N → ℝ | Antitone x} :=
  isClosed_antitone

instance (N : ℕ) : PolishSpace (Row N) := (isClosed_row N).polishSpace

theorem rowPolynomial_monic {N : ℕ} (a : Row N) : (rowPolynomial a).Monic :=
  Polynomial.monic_prod_X_sub_C a.val Finset.univ

theorem rowPolynomial_natDegree {N : ℕ} (a : Row N) : (rowPolynomial a).natDegree = N := by
  simpa only [rowPolynomial, Finset.card_univ, Fintype.card_fin] using
    Polynomial.natDegree_finsetProd_X_sub_C_eq_card Finset.univ a.val

theorem rowPolynomial_degree {N : ℕ} (a : Row N) : (rowPolynomial a).degree = N := by
  rw [Polynomial.degree_eq_natDegree (rowPolynomial_monic a).ne_zero, rowPolynomial_natDegree]

theorem rowPolynomial_roots {N : ℕ} (a : Row N) :
    (rowPolynomial a).roots = Finset.univ.val.map a.val := by
  simpa only [rowPolynomial, Finset.prod, Multiset.map_map, Function.comp_def] using
    Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map a.val)

theorem rowPolynomial_roots_ofFn {N : ℕ} (a : Row N) :
    (rowPolynomial a).roots = (List.ofFn a.val : Multiset ℝ) := by
  rw [rowPolynomial_roots]
  exact Fin.univ_val_map a.val

theorem rowPolynomial_injective (N : ℕ) : Function.Injective (rowPolynomial : Row N → Polynomial ℝ) := by
  intro a b hab
  have hroots : (List.ofFn a.val : Multiset ℝ) = (List.ofFn b.val : Multiset ℝ) := by
    rw [← rowPolynomial_roots_ofFn, ← rowPolynomial_roots_ofFn, hab]
  have ha : (List.ofFn a.val).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun _ _ h => a.property h.le
  have hb : (List.ofFn b.val).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun _ _ h => b.property h.le
  apply Subtype.ext
  apply List.ofFn_injective
  exact List.Perm.eq_of_pairwise' ha hb (Multiset.coe_eq_coe.mp hroots)

theorem rowCoefficients_injective (N : ℕ) :
    Function.Injective (rowCoefficients : Row N → ℕ → ℝ) := by
  intro a b hab
  apply rowPolynomial_injective N
  exact Polynomial.ext fun k => congrFun hab k

private theorem continuous_coeff_prod_linear {N : ℕ} (s : Finset (Fin N)) (k : ℕ) :
    Continuous (fun a : Row N => (∏ j ∈ s, (Polynomial.X - Polynomial.C (a.val j))).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa only [Finset.prod_empty] using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Polynomial.coeff_mul]
    apply continuous_finsetSum
    intro p _
    apply Continuous.mul _ (ih p.2)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> first | exact continuous_const | exact continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)

theorem continuous_rowCoefficients_eval (N k : ℕ) :
    Continuous (fun a : Row N => rowCoefficients a k) :=
  continuous_coeff_prod_linear Finset.univ k

theorem continuous_rowCoefficients (N : ℕ) :
    Continuous (rowCoefficients : Row N → ℕ → ℝ) :=
  continuous_pi (continuous_rowCoefficients_eval N)

theorem measurable_rowCoefficients_eval (N k : ℕ) :
    Measurable (fun a : Row N => rowCoefficients a k) := by
  exact (continuous_rowCoefficients_eval N k).measurable

theorem measurable_rowCoefficients (N : ℕ) :
    Measurable (rowCoefficients : Row N → ℕ → ℝ) :=
  measurable_pi_iff.mpr (measurable_rowCoefficients_eval N)

theorem measurableEmbedding_rowCoefficients (N : ℕ) :
    MeasurableEmbedding (rowCoefficients : Row N → ℕ → ℝ) :=
  (continuous_rowCoefficients N).measurableEmbedding (rowCoefficients_injective N)

theorem measurableSet_range_rowCoefficients (N : ℕ) :
    MeasurableSet (Set.range (rowCoefficients : Row N → ℕ → ℝ)) :=
  (measurableEmbedding_rowCoefficients N).measurableSet_range

/-- This inverse is defined only on the actual image of the root coefficient map. -/
def rowCoefficientsEquivRange (N : ℕ) :
    Row N ≃ᵐ Set.range (rowCoefficients : Row N → ℕ → ℝ) :=
  (measurableEmbedding_rowCoefficients N).equivRange

@[simp] theorem rowCoefficientsEquivRange_apply (N : ℕ) (a : Row N) :
    rowCoefficientsEquivRange N a = ⟨rowCoefficients a, Set.mem_range_self a⟩ :=
  (measurableEmbedding_rowCoefficients N).equivRange_apply a

@[simp] theorem rowCoefficientsEquivRange_symm_apply (N : ℕ) (a : Row N) :
    (rowCoefficientsEquivRange N).symm ⟨rowCoefficients a, Set.mem_range_self a⟩ = a :=
  (measurableEmbedding_rowCoefficients N).equivRange_symm_apply_mk a

theorem map_rowCoefficients_injective (N : ℕ) :
    Function.Injective (Measure.map (rowCoefficients : Row N → ℕ → ℝ)) :=
  (measurableEmbedding_rowCoefficients N).map_injective

theorem kernel_eq_of_map_rowCoefficients_eq {X : Type*} [MeasurableSpace X] (N : ℕ)
    {K L : ProbabilityTheory.Kernel X (Row N)}
    (h : ∀ x, Measure.map rowCoefficients (K x) = Measure.map rowCoefficients (L x)) : K = L := by
  ext x s hs
  exact congrArg (fun μ : Measure (Row N) => μ s) (map_rowCoefficients_injective N (h x))

 
theorem isDixonAnderson_unique {θ : Theta} {K L : Links}
    (hK : IsDixonAnderson θ K) (hL : IsDixonAnderson θ L) : K = L := by
  funext n
  apply kernel_eq_of_map_rowCoefficients_eq (n + 1)
  intro b
  exact ((hK.2 n b).2).trans ((hL.2 n b).2).symm

end OrbitalBeta.Foundations
