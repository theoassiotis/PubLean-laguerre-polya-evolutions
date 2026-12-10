module

public import OrbitalBeta.Foundations.Reflection
public import OrbitalBeta.Foundations.FiniteBottomLaw
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Sign-reflection equivariance of the actual Dixon--Anderson links on every weak row. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- Reflection of a monic degree-N root polynomial, preserving its leading sign. -/
def reflectPolynomial (N : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C ((-1 : ℝ)^N)*p.comp (-Polynomial.X)

def reflectCoefficients (N : ℕ) (c : ℕ → ℝ) : ℕ → ℝ :=
  fun k => (-1 : ℝ)^N*(c k*(-1 : ℝ)^k)

lemma measurable_reflectCoefficients (N : ℕ) : Measurable (reflectCoefficients N) := by
  apply Measurable.of_eval
  intro k
  exact measurable_const.mul ((measurable_pi_apply k).mul_const _)

lemma coeff_reflectPolynomial (N : ℕ) (p : Polynomial ℝ) (k : ℕ) :
    (reflectPolynomial N p).coeff k = reflectCoefficients N p.coeff k := by
  have hX : (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1)*Polynomial.X := by simp
  simp only [reflectPolynomial,reflectCoefficients,Polynomial.coeff_C_mul,hX,
    Polynomial.comp_C_mul_X_coeff]

lemma prod_X_sub_C_neg {ι : Type*} [DecidableEq ι] (I : Finset ι) (x : ι → ℝ) :
    (∏ i ∈ I, (Polynomial.X-Polynomial.C (-x i))) =
      Polynomial.C ((-1 : ℝ)^I.card)*(∏ i ∈ I, (Polynomial.X-Polynomial.C (x i))).comp
        (-Polynomial.X) := by
  have hfactor (i : ι) : (Polynomial.X-Polynomial.C (-x i)) =
      Polynomial.C (-1)*(Polynomial.X-Polynomial.C (x i)).comp (-Polynomial.X) := by
    simp only [Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp,Polynomial.C_neg,Polynomial.C_1]
    ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib,Finset.prod_const,← Polynomial.C_pow,← Polynomial.prod_comp]

lemma prod_erase_reverse {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    (∏ i ∈ Finset.univ.erase j, (Polynomial.X-Polynomial.C (x i.rev))) =
      ∏ i ∈ Finset.univ.erase j.rev, (Polynomial.X-Polynomial.C (x i)) := by
  classical
  apply Finset.prod_equiv Fin.revPerm
  · intro i
    simp only [Finset.mem_erase,Finset.mem_univ,and_true,Fin.revPerm_apply,ne_eq,Fin.rev_inj]
  · intro i _
    rfl

lemma rowPolynomial_reflectRow {N : ℕ} (a : Row N) :
    rowPolynomial (reflectRow a) = reflectPolynomial N (rowPolynomial a) := by
  unfold rowPolynomial reflectPolynomial
  simp only [reflectRow_val]
  have hrev : (∏ j : Fin N, (Polynomial.X-Polynomial.C (-a.val j.rev))) =
      ∏ j : Fin N, (Polynomial.X-Polynomial.C (-a.val j)) := by
    simpa only [Fin.revPerm_apply] using
      Equiv.prod_comp Fin.revPerm (fun i => Polynomial.X-Polynomial.C (-a.val i))
  rw [hrev]
  simpa only [Finset.card_univ,Fintype.card_fin] using prod_X_sub_C_neg Finset.univ a.val

lemma deletionPolynomial_reflectRow {N : ℕ} (b : Row (N+1)) (w : Fin (N+1) → ℝ) :
    deletionPolynomial (reflectRow b) (w ∘ Fin.revPerm) =
      reflectPolynomial N (deletionPolynomial b w) := by
  classical
  unfold deletionPolynomial
  simp only [reflectRow_val,Function.comp_apply,Fin.revPerm_apply]
  simp_rw [prod_erase_reverse (fun i => -b.val i)]
  have hrev : (∑ j : Fin (N+1), Polynomial.C (w j.rev)*
      ∏ i ∈ Finset.univ.erase j.rev, (Polynomial.X-Polynomial.C (-b.val i))) =
      ∑ j : Fin (N+1), Polynomial.C (w j)*
        ∏ i ∈ Finset.univ.erase j, (Polynomial.X-Polynomial.C (-b.val i)) := by
    simpa only [Fin.revPerm_apply] using Equiv.sum_comp Fin.revPerm
      (fun j => Polynomial.C (w j)*
        ∏ i ∈ Finset.univ.erase j, (Polynomial.X-Polynomial.C (-b.val i)))
  rw [hrev]
  have hprod (j : Fin (N+1)) :
      (∏ i ∈ Finset.univ.erase j, (Polynomial.X-Polynomial.C (-b.val i))) =
        Polynomial.C ((-1 : ℝ)^N)*(∏ i ∈ Finset.univ.erase j,
          (Polynomial.X-Polynomial.C (b.val i))).comp (-Polynomial.X) := by
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,
      Fintype.card_fin,Nat.add_sub_cancel] using prod_X_sub_C_neg (Finset.univ.erase j) b.val
  simp_rw [hprod]
  unfold reflectPolynomial
  rw [Polynomial.sum_comp,Finset.mul_sum]
  simp only [Polynomial.mul_comp,Polynomial.C_comp]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma rowCoefficients_reflectRow {N : ℕ} (a : Row N) :
    rowCoefficients (reflectRow a) = reflectCoefficients N (rowCoefficients a) := by
  funext k
  rw [rowCoefficients,rowPolynomial_reflectRow,coeff_reflectPolynomial]
  rfl

lemma deletionCoefficients_reflectRow {N : ℕ} (b : Row (N+1)) (w : Fin (N+1) → ℝ) :
    deletionCoefficients (reflectRow b) (w ∘ Fin.revPerm) =
      reflectCoefficients N (deletionCoefficients b w) := by
  funext k
  rw [deletionCoefficients,deletionPolynomial_reflectRow,coeff_reflectPolynomial]
  rfl

lemma weightLaw_map_perm (N : ℕ) (θ : Theta) (e : Equiv.Perm (Fin N)) :
    (weightLaw N θ).map (fun w : Fin N → ℝ => w ∘ e) = weightLaw N θ := by
  cases θ with
  | finite t => exact dirichletWeights_map_perm N t e
  | infinity =>
    rw [weightLaw,Measure.map_dirac' (show Measurable (fun w : Fin N → ℝ => w ∘ e) by
      exact Measurable.of_eval fun i => measurable_pi_apply (e i))]
    rfl

/-- Actual sign-reflection equivariance, for every theta and arbitrary weak upper rows. -/
theorem dixonAnderson_map_reflectRow (θ : Theta) (n : ℕ) (b : Row (n+2)) :
    (OrbitalBeta.dixonAnderson θ n b).map reflectRow =
      OrbitalBeta.dixonAnderson θ n (reflectRow b) := by
  apply map_rowCoefficients_injective (n+1)
  rw [Measure.map_map (measurable_rowCoefficients (n+1)) (measurable_reflectRow (n+1))]
  have hrow : (rowCoefficients : Row (n+1) → ℕ → ℝ) ∘ reflectRow =
      reflectCoefficients (n+1) ∘ rowCoefficients := by
    funext a
    exact rowCoefficients_reflectRow a
  rw [hrow,← Measure.map_map (measurable_reflectCoefficients (n+1))
    (measurable_rowCoefficients (n+1)),(OrbitalBeta.dixonAnderson_spec θ).2 n b |>.2,
    (OrbitalBeta.dixonAnderson_spec θ).2 n (reflectRow b) |>.2]
  rw [Measure.map_map (measurable_reflectCoefficients (n+1)) (measurable_deletionCoefficients b)]
  conv_rhs => rw [← weightLaw_map_perm (n+2) θ Fin.revPerm]
  rw [Measure.map_map (measurable_deletionCoefficients (reflectRow b))
    (show Measurable (fun w : Fin (n+2) → ℝ => w ∘ Fin.revPerm) by
      exact Measurable.of_eval fun i => measurable_pi_apply (Fin.revPerm i))]
  congr 1
  funext w
  exact (deletionCoefficients_reflectRow b w).symm

end OrbitalBeta.Foundations
