module
public import CauchyMoments.InterlacingVandermonde
public import CauchyMoments.SymmetricChamberIntegration
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The nonnegative interlacing integration step for Weyl recursion

The actual box integral of the Vandermonde is converted to a nonnegative
Lebesgue integral. Tonelli swaps the two interlacing levels and yields the
factor 1/n! in the ordered spectral recursion. Positivity and chamber support
are proved internally, including empty dimension. This is an integration
component and assumes no matrix spectral measure formula.
-/

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CauchyMoments

theorem continuous_eigenvalueVandermonde (N : ℕ) :
    Continuous (eigenvalueVandermonde (N := N)) := by
  unfold eigenvalueVandermonde
  fun_prop

theorem strictMono_endpoints_of_mem_interlacingBox {n : ℕ}
    {lam : Fin (n+1) → ℝ} {x : Fin n → ℝ} (hx : x ∈ interlacingBox lam) :
    StrictMono lam := by
  rw [mem_interlacingBox] at hx
  exact Fin.strictMono_iff_lt_succ.mpr (fun i => lt_trans (hx i).1 (hx i).2)

theorem interlacingBox_subset_ascendingChamber {n : ℕ} (lam : Fin (n+1) → ℝ) :
    interlacingBox lam ⊆ ascendingChamber n := by
  intro x hx
  exact strictMono_of_mem_interlacingBox lam
    (strictMono_endpoints_of_mem_interlacingBox hx) hx

theorem interlacingBox_eq_empty_of_not_strictMono {n : ℕ} (lam : Fin (n+1) → ℝ)
    (hlam : ¬StrictMono lam) : interlacingBox lam=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hlam (strictMono_endpoints_of_mem_interlacingBox hx)

theorem lintegral_interlacingBox_ofReal_vandermonde (n : ℕ) (lam : Fin (n+1) → ℝ)
    (hlam : StrictMono lam) :
    (∫⁻ x : Fin n → ℝ in interlacingBox lam,ENNReal.ofReal (eigenvalueVandermonde x))=
      ENNReal.ofReal (eigenvalueVandermonde lam/(n.factorial:ℝ)) := by
  rw [←integral_interlacingBox_vandermonde n lam hlam]
  apply (ofReal_integral_eq_lintegral_ofReal
    (integrableOn_interlacingBox_vandermonde n lam hlam) _).symm
  filter_upwards [ae_restrict_mem (measurableSet_interlacingBox lam)] with x hx
  exact (eigenvalueVandermonde_pos_of_strictMono x
    (strictMono_of_mem_interlacingBox lam hlam hx)).le

theorem measurableSet_interlacingRelation (n : ℕ) :
    MeasurableSet {p : (Fin n → ℝ) × (Fin (n+1) → ℝ) | p.1 ∈ interlacingBox p.2} := by
  simp only [mem_interlacingBox,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_lt ((measurable_pi_apply i.castSucc).comp measurable_snd)
    ((measurable_pi_apply i).comp measurable_fst)).inter
      (measurableSet_lt ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply i.succ).comp measurable_snd))

theorem measurableSet_interlacingEndpoints {n : ℕ} (x : Fin n → ℝ) :
    MeasurableSet {lam : Fin (n+1) → ℝ | x ∈ interlacingBox lam} := by
  exact (measurableSet_interlacingRelation n).preimage (measurable_const.prodMk measurable_id)

/-- The interlacing-box integration step in the recursive Weyl formula. -/
theorem lintegral_interlacing_vandermonde_kernel (n : ℕ)
    (G : (Fin (n+1) → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x : Fin n → ℝ,∫⁻ lam in {lam | x ∈ interlacingBox lam},
      ENNReal.ofReal (eigenvalueVandermonde x)*
        (ENNReal.ofReal (eigenvalueVandermonde lam)*G lam))=
      ENNReal.ofReal (1/(n.factorial:ℝ))*
        ∫⁻ lam in ascendingChamber (n+1),
          ENNReal.ofReal ((eigenvalueVandermonde lam)^2)*G lam := by
  let K : (Fin n → ℝ) × (Fin (n+1) → ℝ) → ℝ≥0∞ :=
    {p | p.1 ∈ interlacingBox p.2}.indicator (fun p =>
      ENNReal.ofReal (eigenvalueVandermonde p.1)*
        (ENNReal.ofReal (eigenvalueVandermonde p.2)*G p.2))
  have hK : Measurable K := by
    apply Measurable.indicator _ (measurableSet_interlacingRelation n)
    exact (((continuous_eigenvalueVandermonde n).measurable.comp measurable_fst).ennreal_ofReal).mul
      ((((continuous_eigenvalueVandermonde (n+1)).measurable.comp measurable_snd).ennreal_ofReal).mul
        (hG.comp measurable_snd))
  have hleft : (∫⁻ x : Fin n → ℝ,∫⁻ lam in {lam | x ∈ interlacingBox lam},
      ENNReal.ofReal (eigenvalueVandermonde x)*
        (ENNReal.ofReal (eigenvalueVandermonde lam)*G lam))=
      ∫⁻ x : Fin n → ℝ,∫⁻ lam : Fin (n+1) → ℝ,K (x,lam) := by
    apply lintegral_congr
    intro x
    rw [←lintegral_indicator (measurableSet_interlacingEndpoints x)]
    rfl
  rw [hleft,lintegral_lintegral_swap (f := fun x lam => K (x,lam)) hK.aemeasurable]
  have hinner (lam : Fin (n+1) → ℝ) :
      (∫⁻ x : Fin n → ℝ,K (x,lam))=
        (ascendingChamber (n+1)).indicator (fun lam =>
          ENNReal.ofReal (1/(n.factorial:ℝ))*
            (ENNReal.ofReal ((eigenvalueVandermonde lam)^2)*G lam)) lam := by
    have he : (fun x : Fin n → ℝ => K (x,lam))=
        (interlacingBox lam).indicator (fun x =>
          ENNReal.ofReal (eigenvalueVandermonde x)*
            (ENNReal.ofReal (eigenvalueVandermonde lam)*G lam)) := rfl
    rw [he,lintegral_indicator (measurableSet_interlacingBox lam),
      lintegral_mul_const _ (continuous_eigenvalueVandermonde n).measurable.ennreal_ofReal]
    by_cases hlam : StrictMono lam
    · rw [lintegral_interlacingBox_ofReal_vandermonde n lam hlam,
        Set.indicator_of_mem hlam]
      have hd : 0≤eigenvalueVandermonde lam :=
        (eigenvalueVandermonde_pos_of_strictMono lam hlam).le
      have hf : 0<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
      rw [←mul_assoc,←ENNReal.ofReal_mul (div_nonneg hd hf.le),
        ←mul_assoc,←ENNReal.ofReal_mul (by positivity : (0:ℝ)≤1/(n.factorial:ℝ))]
      congr 1
      congr 1
      ring
    · have hnot : lam ∉ ascendingChamber (n+1) := hlam
      rw [interlacingBox_eq_empty_of_not_strictMono lam hlam]
      simp only [Measure.restrict_empty,lintegral_zero_measure,zero_mul,
        Set.indicator_of_notMem hnot]
  simp_rw [hinner]
  rw [lintegral_indicator (measurableSet_ascendingChamber (n+1))]
  apply lintegral_const_mul
  exact (((continuous_eigenvalueVandermonde (n+1)).pow 2).measurable.ennreal_ofReal.mul hG)

/-- The same recursion step with the lower-dimensional ordered chamber
explicit, matching induction on Hermitian principal minors. -/
theorem lintegral_ascending_interlacing_vandermonde_kernel (n : ℕ)
    (G : (Fin (n+1) → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x : Fin n → ℝ in ascendingChamber n,
      ∫⁻ lam in {lam | x ∈ interlacingBox lam},
        ENNReal.ofReal (eigenvalueVandermonde x)*
          (ENNReal.ofReal (eigenvalueVandermonde lam)*G lam))=
      ENNReal.ofReal (1/(n.factorial:ℝ))*
        ∫⁻ lam in ascendingChamber (n+1),
          ENNReal.ofReal ((eigenvalueVandermonde lam)^2)*G lam := by
  rw [setLIntegral_eq_of_support_subset]
  · exact lintegral_interlacing_vandermonde_kernel n G hG
  · intro x hx
    by_contra hnot
    have he : {lam : Fin (n+1) → ℝ | x ∈ interlacingBox lam}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro lam hlam
      exact hnot (interlacingBox_subset_ascendingChamber lam hlam)
    have hz : (∫⁻ lam in {lam | x ∈ interlacingBox lam},
        ENNReal.ofReal (eigenvalueVandermonde x)*
          (ENNReal.ofReal (eigenvalueVandermonde lam)*G lam))=0 := by rw [he]; simp
    exact hx hz

end CauchyMoments
end
