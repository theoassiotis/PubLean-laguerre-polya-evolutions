module

public import LaguerreEvolution.Internal.LaguerreWeightedTraceAlgebra
public import LaguerreEvolution.Internal.JacobiUniformDriftL1
import Mathlib.Tactic

/-! Absolute singular drift L1 produced from the actual source equation and trace integrability. -/
@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

noncomputable def laguerreUniformDriftConstant (n : ℕ) (d θ : ℝ) : ℝ :=
  2*θ*((n : ℝ)*|d/2|+(n : ℝ)^2)

lemma laguerreItoDrift_measurable (n : ℕ) (d θ : ℝ) (i : Fin n) :
    Measurable (fun x : Fin n → ℝ => laguerreItoDrift n d θ x i) := by
  unfold laguerreItoDrift
  fun_prop

lemma laguerreItoDrift_continuous_along {α : Type*} [TopologicalSpace α]
    (n : ℕ) (d θ : ℝ) (X : α → Fin n → ℝ) (hc : Continuous X)
    (hs : ∀t,Function.Injective (X t)) (i : Fin n) :
    Continuous (fun t => laguerreItoDrift n d θ (X t) i) := by
  have hcoord (j : Fin n) := (continuous_apply j).comp hc
  unfold laguerreItoDrift
  apply continuous_const.mul
  apply continuous_const.add
  apply continuous_finsetSum
  intro j hj
  exact (continuous_const.mul (hcoord i)).div ((hcoord i).sub (hcoord j))
    (fun t => sub_ne_zero.mpr ((hs t).ne (Finset.mem_erase.mp hj).1.symm))

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_source_uniform_drift_L1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (d θ : ℝ) (hd : 0≤d) (hθ : 0≤θ)
    (X J : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀t,AEStronglyMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P,Continuous (fun t => X t ω))
    (hXnonneg : ∀ᵐ ω ∂P,∀t i,0≤X t ω i)
    (hXstrict : ∀ᵐ ω ∂P,∀t,StrictMono (X t ω))
    (hJi : ∀i t,Integrable (fun ω => J t ω i) P)
    (hJmean : ∀i t,(∫ω,J t ω i ∂P)=0)
    (hEq : ∀ᵐ ω ∂P,∀t i,X t ω i=X 0 ω i+J t ω i+
      ∫r in Ioc (0 : ℝ) (t : ℝ),laguerreItoDrift n d θ (X r.toNNReal ω) i)
    (T : ℝ≥0) (htrace : Integrable (fun ω => laguerreTrace n (X T ω)) P) :
    Integrable (fun ω => ∫r in Ioc (0 : ℝ) (T : ℝ),
      ∑i,|laguerreItoDrift n d θ (X r.toNNReal ω) i|) P ∧
    (∫ω,(∫r in Ioc (0 : ℝ) (T : ℝ),∑i,|laguerreItoDrift n d θ (X r.toNNReal ω) i|) ∂P) ≤
      2*(n : ℝ)*(∫ω,laguerreTrace n (X T ω) ∂P)+laguerreUniformDriftConstant n d θ*T := by
  let H := fun t ω => ∑ i, |laguerreItoDrift n d θ (X t ω) i|
  let A := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), H r.toNNReal ω
  let C := laguerreUniformDriftConstant n d θ
  let M := fun ω => ∑ i, jacobiTraceWeight i * J T ω i
  let R := fun ω => 2 * (n : ℝ) * laguerreTrace n (X T ω) - 2 * M ω + C * T
  have hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω) := by
    filter_upwards [hXc, hXstrict] with ω hc hs
    exact continuous_finsetSum _ fun i _ =>
      (laguerreItoDrift_continuous_along n d θ _ hc (fun t => (hs t).injective) i).abs
  have hHm (t) : AEStronglyMeasurable (H t) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    exact continuous_abs.comp_aestronglyMeasurable
      ((laguerreItoDrift_measurable n d θ i).comp_aemeasurable (hXm t).aemeasurable).aestronglyMeasurable
  have hAm : AEStronglyMeasurable A P :=
    continuous_process_time_integral_aestronglyMeasurable P H hHm hHc T
  have hAn : ∀ ω, 0 ≤ A ω := fun ω => integral_nonneg fun r =>
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMi : Integrable M P := integrable_finsetSum _ fun i _ => (hJi i T).const_mul _
  have hRi : Integrable R P := ((htrace.const_mul (2*(n : ℝ))).sub (hMi.const_mul 2)).add (integrable_const _)
  have hbound : ∀ᵐ ω ∂P, A ω ≤ R ω := by
    filter_upwards [hXc, hXnonneg, hXstrict, hEq] with ω hc hn hs heq
    have hbc (i : Fin n) : Continuous (fun r : ℝ => laguerreItoDrift n d θ (X r.toNNReal ω) i) :=
      (laguerreItoDrift_continuous_along n d θ _ hc (fun t => (hs t).injective) i).comp
        continuous_real_toNNReal
    have hbi (i : Fin n) : IntegrableOn (fun r : ℝ => laguerreItoDrift n d θ (X r.toNNReal ω) i)
        (Ioc (0 : ℝ) (T : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp ((hbc i).intervalIntegrable 0 T)
    have hHi : IntegrableOn (fun r : ℝ => H r.toNNReal ω) (Ioc (0 : ℝ) (T : ℝ)) :=
      integrable_finsetSum _ fun i _ => (hbi i).abs
    have hDi : IntegrableOn (fun r : ℝ => ∑ i, jacobiTraceWeight i *
        laguerreItoDrift n d θ (X r.toNNReal ω) i) (Ioc (0 : ℝ) (T : ℝ)) :=
      integrable_finsetSum _ fun i _ => (hbi i).const_mul _
    have hint : A ω ≤ 2 * (∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∑ i, jacobiTraceWeight i * laguerreItoDrift n d θ (X r.toNNReal ω) i) + C * T := by
      have hh := integral_mono_ae hHi ((hDi.const_mul 2).add (integrableOn_const measure_Ioc_lt_top.ne))
        (Eventually.of_forall fun r => laguerreItoDrift_sum_abs_le_weighted_trace n d θ hd hθ
          (X r.toNNReal ω) (hs _) (hn _))
      simp only [Pi.add_apply] at hh
      rw [integral_add (hDi.const_mul 2) (integrableOn_const measure_Ioc_lt_top.ne),
        integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le T.coe_nonneg] at hh
      simpa only [sub_zero, smul_eq_mul, mul_comm, C, laguerreUniformDriftConstant, A, H] using hh
    have htrace : (∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∑ i, jacobiTraceWeight i * laguerreItoDrift n d θ (X r.toNNReal ω) i) =
        (∑ i, jacobiTraceWeight i * X T ω i) - (∑ i, jacobiTraceWeight i * X 0 ω i) - M ω := by
      rw [integral_finsetSum _ (fun i _ => (hbi i).const_mul _)]
      simp_rw [integral_const_mul]
      have hid (i : Fin n) : (∫ r in Ioc (0 : ℝ) (T : ℝ),
          laguerreItoDrift n d θ (X r.toNNReal ω) i) = X T ω i - X 0 ω i - J T ω i := by
        linarith only [heq T i]
      simp_rw [hid, mul_sub, Finset.sum_sub_distrib]
      rfl
    rw [htrace] at hint
    have htop : (∑ i, jacobiTraceWeight i * X T ω i) ≤ (n : ℝ) * laguerreTrace n (X T ω) := by
      rw [laguerreTrace, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hw : jacobiTraceWeight i ≤ (n : ℝ) := by
        have hi : i.val+1≤n := i.isLt
        dsimp only [jacobiTraceWeight]
        exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right hw (hn T i)
    have hbot : 0 ≤ ∑ i, jacobiTraceWeight i * X 0 ω i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (jacobiTraceWeight_nonneg i) (hn 0 i)
    dsimp only [R]
    linarith only [hint, htop, hbot]
  have hAi : Integrable A P := hRi.mono' hAm (hbound.mono fun ω h => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hAn ω)]
    exact h)
  refine ⟨hAi, ?_⟩
  have hmeanM : (∫ ω, M ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hJi i T).const_mul _)]
    simp only [integral_const_mul, hJmean, mul_zero, Finset.sum_const_zero]
  have he := integral_mono_ae hAi hRi hbound
  dsimp only [R] at he
  have h01 : Integrable (fun ω => 2 * (n : ℝ) * laguerreTrace n (X T ω) - 2 * M ω) P :=
    (htrace.const_mul (2*(n : ℝ))).sub (hMi.const_mul 2)
  rw [integral_add h01 (integrable_const (C * (T : ℝ))),
    integral_sub (htrace.const_mul (2*(n : ℝ))) (hMi.const_mul 2)] at he
  simpa only [integral_const_mul, hmeanM, integral_const, probReal_univ, one_smul,
    mul_zero, sub_zero, R, A, H, C] using he

end LaguerreGeneral.Internal
