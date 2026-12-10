module

public import LaguerreEvolution.Internal.JacobiSourceTransitionFamily
import Mathlib.Tactic

/-! Conditional polynomial moment transport for actual singular Jacobi source
solutions. Past events are retained under the original filtration. -/
public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal
namespace JacobiSourceSolution

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : JacobiSourceBrownianBasis n Ω P}
    {a b θ : ℝ} {x : orderedUnitCube n}

set_option backward.isDefEq.respectTransparency false in
lemma polynomial_setIntegral_eq (S : JacobiSourceSolution D a b θ x)
    (s T : ℝ≥0) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    (∫ ω in A, MvPolynomial.eval (S.Y T ω) p ∂P) =
      (∫ ω in A, MvPolynomial.eval (S.Y s ω) p ∂P) +
        ∫ r in (s : ℝ)..(T : ℝ),
          (∫ ω in A, MvPolynomial.eval (S.Y r.toNNReal ω)
            (jacobiPolynomialRepresentative n a b θ p hp) ∂P) := by
  obtain ⟨I,_hI,hM,_hMc,_hM2,hF⟩ := jacobi_polynomial_ito_martingale
    n a b θ D.B D.brownian D.filtration D.adapted D.independent D.cross D.joint
    S.Y S.adapted S.continuous (S.ordered.mono fun _ h t => (h t).2)
    S.drift_integrable S.residual_integral S.separated_ae p hp
  let q := jacobiPolynomialRepresentative n a b θ p hp
  let R := P.restrict A
  let M := finiteItoDriverSum I Finset.univ
  let f : ℝ → ℝ := fun r => ∫ ω in A, MvPolynomial.eval (S.Y r.toNNReal ω) q ∂P
  have hXm (t : ℝ≥0) : AEMeasurable (S.Y t) R := (S.aemeasurable t).restrict
  have hc : ∀ᵐ ω ∂R, Continuous (fun t => S.Y t ω) := ae_restrict_of_ae S.continuous
  have hcube : ∀ᵐ ω ∂R, ∀ t, S.Y t ω ∈ Icc (0 : Fin n → ℝ) 1 :=
    ae_restrict_of_ae (S.ordered.mono fun _ h t => (h t).2)
  have htime := compact_polynomial_expectation_time n S.Y hXm hc hcube q
  have hf : Continuous f := htime.1.comp continuous_real_toNNReal
  have hi (t : ℝ≥0) : Integrable (fun ω => MvPolynomial.eval (S.Y t ω) p) R :=
    integrable_polynomial_of_ae_unitCube n R (S.Y t) (hXm t)
      (hcube.mono fun _ h => h t) p
  have hmi (t : ℝ≥0) : Integrable (M t) R := (hM.integrable t).restrict
  have heq (t : ℝ≥0) :
      (∫ ω in A, MvPolynomial.eval (S.Y t ω) p ∂P) -
        (∫ ω in A, MvPolynomial.eval (S.Y 0 ω) p ∂P) =
      (∫ ω in A, M t ω ∂P) + ∫ r in (0 : ℝ)..(t : ℝ), f r := by
    have h := integral_congr_ae (μ := R) (ae_restrict_of_ae (hF.mono fun _ h => h t))
    rw [integral_sub (hi t) (hi 0), integral_add (hmi t) (htime.2 t).1,
      (htime.2 t).2, ← intervalIntegral.integral_of_le t.coe_nonneg] at h
    exact h
  have hm : (∫ ω in A, M T ω ∂P) = ∫ ω in A, M s ω ∂P :=
    (hM.setIntegral_eq hsT hA).symm
  have ht := heq T
  have hs := heq s
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (s : ℝ))
    (hf.intervalIntegrable (μ := volume) (s : ℝ) (T : ℝ))
  dsimp only [f] at hadd
  rw [hm] at ht
  linarith only [ht,hs,hadd]

set_option backward.isDefEq.respectTransparency false in
/-- Actual conditional polynomial transition moments on every event in the
original past filtration. The polynomial noise is a true martingale produced
from this solution's own source SDE representation. -/
lemma markov_moment (S : JacobiSourceSolution D a b θ x)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[D.filtration s] A)
    (k : ℕ) (p : symmetricDegreeSubmodule n k) :
    (∫ ω in A, MvPolynomial.eval (S.Y (s+t) ω) p.val ∂P) =
      ∫ ω in A, MvPolynomial.eval (S.Y s ω)
        (degreeLinearFlow n k (jacobiDegreeLinearMap n k a b θ) p (t : ℝ)).val ∂P := by
  let R := P.restrict A
  have hXm (u : ℝ≥0) : AEMeasurable (S.Y u) R := (S.aemeasurable u).restrict
  have hc : ∀ᵐ ω ∂R, Continuous (fun u => S.Y u ω) := ae_restrict_of_ae S.continuous
  have hcube : ∀ᵐ ω ∂R, ∀ u, S.Y u ω ∈ Icc (0 : Fin n → ℝ) 1 :=
    ae_restrict_of_ae (S.ordered.mono fun _ h u => (h u).2)
  let L := jacobiDegreeLinearMap n k a b θ
  let m : ℝ → Module.Dual ℝ (symmetricDegreeSubmodule n k) := fun u =>
    (cubePolynomialMean n R (S.Y (((s : ℝ)+u).toNNReal)) (hXm _)
      (hcube.mono fun _ h => h _)).comp (symmetricDegreeSubmodule n k).subtype
  have hm (u : ℝ) (q : symmetricDegreeSubmodule n k) : m u q =
      ∫ ω in A, MvPolynomial.eval (S.Y (((s : ℝ)+u).toNNReal) ω) q.val ∂P := rfl
  have hmc (q : symmetricDegreeSubmodule n k) :
      ContinuousOn (fun u => m u q) (Ici (0 : ℝ)) := by
    exact ((compact_polynomial_expectation_time n S.Y hXm hc hcube q.val).1.comp
      (continuous_real_toNNReal.comp (continuous_const.add continuous_id))).continuousOn
  have hL (q : symmetricDegreeSubmodule n k) : (L q).val =
      jacobiPolynomialRepresentative n a b θ q.val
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
        (jacobiPolynomialRepresentative n a b θ q.val
          ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1) ∂P) (s : ℝ)
    simp only [add_zero] at hshift
    rw [← hshift] at h
    simpa only [hm,hL,add_zero,Real.toNNReal_coe] using h
  have h := degreeMoments_eq_flow_of_scalar_integral_eq_Ici n k L (m 0) m hmc heq
    (t : ℝ) t.coe_nonneg p
  simpa only [hm,L,add_zero,Real.toNNReal_coe,← NNReal.coe_add] using h

end JacobiSourceSolution
end LaguerreGeneral.Internal
