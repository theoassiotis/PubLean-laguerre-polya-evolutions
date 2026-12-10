module

public import LaguerreEvolution.Internal.JacobiSymmetricTestIto
import Mathlib.Tactic

/-! Actual expected generator bounds obtained from the source test Itô theorem. -/
public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_source_symmetric_test_expected_generator_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P,Continuous (fun t => X t ω))
    (hX : ∀ᵐ ω ∂P,∀ t,X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hsep : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x)
    (A : ℝ) (hbound : ∀ z ∈ Icc (0 : Fin n → ℝ) 1, 0 ≤ f z ∧ f z ≤ A)
    (T : ℝ≥0) :
    Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
      symmetricJacobiGeneratorExtension n a b θ f (X r.toNNReal ω)) P ∧
    (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ),
      symmetricJacobiGeneratorExtension n a b θ f (X r.toNNReal ω)) ∂P) ≤ A := by
  obtain ⟨I,_hI,hM,_hMc,_hM2,hEq⟩ := jacobi_source_symmetric_C2_ito_martingale
    n a b θ B hB ℱ hBa hind hcross hjoint X hXa hXc hX hsep ha hXI f hf hsym
  let M := finiteItoDriverSum I Finset.univ
  have hMi (t) : Integrable (M t) P := hM.integrable t
  have hMzero : M 0 =ᵐ[P] 0 := by
    filter_upwards [hEq] with ω hω
    have hh := hω 0
    simpa only [sub_self, NNReal.coe_zero, Ioc_self, Measure.restrict_empty,
      integral_zero_measure, add_zero, Pi.zero_apply] using hh.symm
  have hmean : (∫ ω, M T ω ∂P) = 0 := by
    have hh := hM.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le)
      (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hh
    exact hh.symm.trans ((integral_congr_ae hMzero).trans (integral_zero _ _))
  have hfi (t) : Integrable (fun ω => f (X t ω)) P := by
    apply (integrable_const A).mono'
      (hf.continuous.comp_stronglyMeasurable ((hXa t).mono (ℱ.le t))).aestronglyMeasurable
    filter_upwards [hX] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound _ (hω t)).1]
    exact (hbound _ (hω t)).2
  have heq : (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
      symmetricJacobiGeneratorExtension n a b θ f (X r.toNNReal ω)) =ᵐ[P]
      (fun ω => f (X T ω)-f (X 0 ω)-M T ω) := by
    filter_upwards [hEq] with ω hω
    linarith only [hω T]
  have hG := ((hfi T).sub (hfi 0)).sub (hMi T)
  refine ⟨hG.congr heq.symm, ?_⟩
  have hi₁ := integral_sub ((hfi T).sub (hfi 0)) (hMi T)
  have hi₂ := integral_sub (hfi T) (hfi 0)
  simp only [Pi.sub_apply] at hi₁ hi₂
  rw [integral_congr_ae heq, hi₁, hi₂, hmean, sub_zero]
  have hu : (∫ ω, f (X T ω) ∂P) ≤ A := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae (hfi T) (integrable_const A)
        (hX.mono fun ω hω => (hbound _ (hω T)).2)
  have hl : 0 ≤ ∫ ω, f (X 0 ω) ∂P := integral_nonneg_of_ae
    (hX.mono fun ω hω => (hbound _ (hω 0)).1)
  linarith

end LaguerreGeneral.Internal
