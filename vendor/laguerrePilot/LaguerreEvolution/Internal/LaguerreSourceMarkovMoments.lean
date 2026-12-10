module

public import LaguerreEvolution.Internal.LaguerreSourceTransitionFamily
import Mathlib.Tactic

/-! Conditional polynomial moment transport for actual singular Laguerre source
solutions. Past events are retained under the original filtration. -/
public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal
namespace LaguerreSourceSolution

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : SourceBrownianBasis n Ω P}
    {d θ : ℝ} {x : orderedNonnegativeChamber n}

set_option backward.isDefEq.respectTransparency false in
lemma polynomial_setIntegral_eq (S : LaguerreSourceSolution D d θ x)
    (s T : ℝ≥0) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    (∫ ω in A, MvPolynomial.eval (S.Y T ω) p ∂P) =
      (∫ ω in A, MvPolynomial.eval (S.Y s ω) p ∂P) +
        ∫ r in (s : ℝ)..(T : ℝ),
          (∫ ω in A, MvPolynomial.eval (S.Y r.toNNReal ω)
            (laguerrePolynomialRepresentative n d θ p hp) ∂P) := by
  obtain ⟨I,_hI,hM,_hMc,_hM2,hF⟩ := laguerre_polynomial_ito_martingale
    n d θ D.B D.brownian D.filtration D.adapted D.independent D.cross D.joint
    S.Y S.adapted S.continuous (S.ordered.mono fun _ h t => (h t).2)
    S.drift_integrable S.residual_integral S.separated_ae p hp (S.polynomial_energy p)
  let q := laguerrePolynomialRepresentative n d θ p hp
  let R := P.restrict A
  let M := finiteItoDriverSum I Finset.univ
  let f : ℝ → ℝ := fun r => ∫ ω in A, MvPolynomial.eval (S.Y r.toNNReal ω) q ∂P
  have hXm (t : ℝ≥0) : AEMeasurable (S.Y t) R := (S.aemeasurable t).restrict
  have hc : ∀ᵐ ω ∂R, Continuous (fun t => S.Y t ω) := ae_restrict_of_ae S.continuous
  have hprod (t : ℝ≥0) : Integrable
      (fun z : ℝ × Ω => MvPolynomial.eval (S.Y z.1.toNNReal z.2) q)
        ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod R) :=
    (S.polynomial_product_integrable t q).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have htime (t : ℝ≥0) : Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (t : ℝ),
      MvPolynomial.eval (S.Y r.toNNReal ω) q) R ∧
      (∫ ω, (∫ r in Ioc (0 : ℝ) (t : ℝ), MvPolynomial.eval (S.Y r.toNNReal ω) q) ∂R) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), f r :=
    ⟨(hprod t).integral_prod_right,(integral_integral_swap (hprod t)).symm⟩
  have hfi (t : ℝ≥0) : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr (hprod t).integral_prod_left
  have hi (t : ℝ≥0) : Integrable (fun ω => MvPolynomial.eval (S.Y t ω) p) R :=
    (S.polynomial_integrable t p).restrict
  have hmi (t : ℝ≥0) : Integrable (M t) R := (hM.integrable t).restrict
  have heq (t : ℝ≥0) :
      (∫ ω in A, MvPolynomial.eval (S.Y t ω) p ∂P) -
        (∫ ω in A, MvPolynomial.eval (S.Y 0 ω) p ∂P) =
      (∫ ω in A, M t ω ∂P) + ∫ r in (0 : ℝ)..(t : ℝ), f r := by
    have h := integral_congr_ae (μ := R) (ae_restrict_of_ae (hF.mono fun _ h => h t))
    rw [integral_sub (hi t) (hi 0), integral_add (hmi t) (htime t).1,
      (htime t).2, ← intervalIntegral.integral_of_le t.coe_nonneg] at h
    exact h
  have hm : (∫ ω in A, M T ω ∂P) = ∫ ω in A, M s ω ∂P :=
    (hM.setIntegral_eq hsT hA).symm
  have ht := heq T
  have hs := heq s
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hfi s) ((hfi T).mono_set (by
      rw [uIcc_of_le (show (s : ℝ) ≤ (T : ℝ) from hsT),uIcc_of_le T.coe_nonneg]
      exact Icc_subset_Icc_left s.coe_nonneg))
  dsimp only [f] at hadd
  rw [hm] at ht
  linarith only [ht,hs,hadd]

set_option backward.isDefEq.respectTransparency false in
/-- Actual conditional polynomial transition moments on every event in the
original past filtration. The polynomial noise is a true martingale produced
from this solution's own source SDE representation. -/
lemma markov_moment (S : LaguerreSourceSolution D d θ x)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A)
    (k : ℕ) (p : symmetricDegreeSubmodule n k) :
    (∫ ω in A, MvPolynomial.eval (S.Y (s+t) ω) p.val ∂P) =
      ∫ ω in A, MvPolynomial.eval (S.Y s ω)
        (degreeLinearFlow n k (laguerreDegreeLinearMap n k d θ) p (t : ℝ)).val ∂P := by
  let R := P.restrict A
  have hXm (u : ℝ≥0) : AEMeasurable (S.Y u) R := (S.aemeasurable u).restrict
  have hc : ∀ᵐ ω ∂R, Continuous (fun u => S.Y u ω) := ae_restrict_of_ae S.continuous
  let L := laguerreDegreeLinearMap n k d θ
  let m : ℝ → Module.Dual ℝ (symmetricDegreeSubmodule n k) := fun u =>
    (integrablePolynomialMean n R (S.Y (((s : ℝ)+u).toNNReal))
      (fun q => (S.polynomial_integrable _ q).restrict)).comp (symmetricDegreeSubmodule n k).subtype
  have hm (u : ℝ) (q : symmetricDegreeSubmodule n k) : m u q =
      ∫ ω in A, MvPolynomial.eval (S.Y (((s : ℝ)+u).toNNReal) ω) q.val ∂P := rfl
  have hL (q : symmetricDegreeSubmodule n k) : (L q).val =
      laguerrePolynomialRepresentative n d θ q.val
        ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1 := rfl
  have heq (u : ℝ) (hu : u ∈ Ici 0) (q : symmetricDegreeSubmodule n k) :
      m u q = m 0 q + ∫ r in (0 : ℝ)..u, m r (L q) := by
    change 0 ≤ u at hu
    have hnonneg : 0 ≤ (s : ℝ)+u := add_nonneg s.coe_nonneg hu
    have hsu : s ≤ ((s : ℝ)+u).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnonneg]
      linarith only [hu]
    have h := S.polynomial_setIntegral_eq s (((s : ℝ)+u).toNNReal) hsu A hA q.val
      ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1
    rw [Real.coe_toNNReal _ hnonneg] at h
    have hshift := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := u)
      (fun r : ℝ => ∫ ω in A, MvPolynomial.eval (S.Y r.toNNReal ω)
        (laguerrePolynomialRepresentative n d θ q.val
          ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1) ∂P) (s : ℝ)
    simp only [add_zero] at hshift
    rw [← hshift] at h
    simpa only [hm,hL,add_zero,Real.toNNReal_coe] using h
  have hmc (q : symmetricDegreeSubmodule n k) :
      ContinuousOn (fun u => m u q) (Ici (0 : ℝ)) := by
    apply scalar_integral_equation_continuousOn_Ici _ _ (m 0 q) ?_ (fun u hu => heq u hu q)
    intro U
    have hprod : Integrable (fun z : ℝ × Ω => MvPolynomial.eval (S.Y z.1.toNNReal z.2) (L q).val)
        ((volume.restrict (Ioc (0 : ℝ) ((s+U : ℝ≥0) : ℝ))).prod R) :=
      (S.polynomial_product_integrable (s+U) (L q).val).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hint : IntervalIntegrable (fun r : ℝ => ∫ ω in A,
        MvPolynomial.eval (S.Y r.toNNReal ω) (L q).val ∂P) volume 0 ((s+U : ℝ≥0) : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (s+U).coe_nonneg).mpr hprod.integral_prod_left
    have hint' := hint.mono_set (show uIcc (s : ℝ) ((s+U : ℝ≥0) : ℝ) ⊆
        uIcc (0 : ℝ) ((s+U : ℝ≥0) : ℝ) by
      rw [uIcc_of_le (show (s : ℝ) ≤ ((s+U : ℝ≥0) : ℝ) by simp),uIcc_of_le (s+U).coe_nonneg]
      exact Icc_subset_Icc_left s.coe_nonneg)
    simpa only [hm,NNReal.coe_add,sub_self,add_sub_cancel_left] using hint'.comp_add_left (s : ℝ)
  have h := degreeMoments_eq_flow_of_scalar_integral_eq_Ici n k L (m 0) m hmc heq
    (t : ℝ) t.coe_nonneg p
  simpa only [hm,L,add_zero,Real.toNNReal_coe,← NNReal.coe_add] using h

end LaguerreSourceSolution
end LaguerreGeneral.Internal
