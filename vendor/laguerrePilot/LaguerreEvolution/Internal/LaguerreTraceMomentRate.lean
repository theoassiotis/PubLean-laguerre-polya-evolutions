module

public import LaguerreEvolution.Internal.LaguerreTraceMomentIto
public import LaguerreEvolution.Internal.LaguerreTraceMomentExpectation
import Mathlib.Tactic

/-! Literal stopped trace-power Itô rates, uniform in spatial and gap
regularizations. The drift sum and quadratic variation bounds are derived
from the actual Laguerre coefficients. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

lemma laguerre_clipped_diffusion_sum_sq_le_trace (n : ℕ) (R : ℝ) (z : Fin n → ℝ)
    (hz : ∀ i,0 ≤ z i) :
    (∑ i,laguerreItoDiffusion (laguerreClip R (z i))^2) ≤ 4*laguerreTrace n z := by
  rw [laguerreTrace,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [laguerreItoDiffusion_sq (laguerreClip R (z i)) (by exact le_max_left _ _)]
  exact mul_le_mul_of_nonneg_left (max_le (hz i) (min_le_right _ _)) (by norm_num)

lemma laguerre_trace_moment_rate_le (n : ℕ) (d θ R δ W : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) (k : ℕ) (z : Fin n → ℝ)
    (hz : ∀ i,0 ≤ z i) (hcap : laguerreTrace n z ≤ W) :
    (∑ i,vectorPartial (traceMomentTest n W (k+1)) i z*laguerreDriftRegularization n d θ R δ z i)+
      (1/2 : ℝ)*(∑ i,vectorSecondPartial (traceMomentTest n W (k+1)) i i z*
        laguerreItoDiffusion (laguerreClip R (z i))^2) ≤
      (k+1 : ℝ)*(laguerreTraceDimension n d θ+2*k)*(laguerreTrace n z)^k := by
  let s := laguerreTrace n z
  have hs : 0 ≤ s := laguerreTrace_nonneg n z hz
  have hj := traceMomentScalar_jets W (k+1) s hcap
  have hp (i : Fin n) : vectorPartial (traceMomentTest n W (k+1)) i z=(k+1 : ℝ)*s^k := by
    rw [(traceMomentTest_vector_jets n W (k+1) z i i).1,hj.2.1]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  have hpp (i : Fin n) : vectorSecondPartial (traceMomentTest n W (k+1)) i i z=
      (k+1 : ℝ)*k*s^(k-1) := by
    rw [(traceMomentTest_vector_jets n W (k+1) z i i).2,hj.2.2]
    have hdesc : ((k+1).descFactorial 2 : ℝ)=(k+1 : ℝ)*k := by
      rw [show (2 : ℕ)=1+1 from rfl,Nat.descFactorial_succ,Nat.descFactorial_one,Nat.add_sub_cancel]
      push_cast
      ring
    have hexp : k+1-2=k-1 := by omega
    rw [hdesc,hexp]
  have hd := laguerreDriftRegularization_sum_le n d θ R δ hθ hδ z
  have hq := laguerre_clipped_diffusion_sum_sq_le_trace n R z hz
  have hc₁ : 0 ≤ (k+1 : ℝ)*s^k := by positivity
  have hc₂ : 0 ≤ (1/2 : ℝ)*((k+1 : ℝ)*k*s^(k-1)) := by positivity
  have hd' := mul_le_mul_of_nonneg_left hd hc₁
  have hq' := mul_le_mul_of_nonneg_left hq hc₂
  have he : (∑ i,vectorPartial (traceMomentTest n W (k+1)) i z*laguerreDriftRegularization n d θ R δ z i)+
      (1/2 : ℝ)*(∑ i,vectorSecondPartial (traceMomentTest n W (k+1)) i i z*
        laguerreItoDiffusion (laguerreClip R (z i))^2)=
      ((k+1 : ℝ)*s^k)*(∑ i,laguerreDriftRegularization n d θ R δ z i)+
        ((1/2 : ℝ)*((k+1 : ℝ)*k*s^(k-1)))*(∑ i,laguerreItoDiffusion (laguerreClip R (z i))^2) := by
    simp only [hp,hpp,← Finset.mul_sum,mul_assoc]
  rw [he]
  calc
    _ ≤ ((k+1 : ℝ)*s^k)*laguerreTraceDimension n d θ+
        ((1/2 : ℝ)*((k+1 : ℝ)*k*s^(k-1)))*(4*s) := add_le_add hd' hq'
    _ = _ := by
      cases k with
      | zero => simp [s]
      | succ k => simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]; ring

lemma laguerre_trace_moment_prefix_rate_integral_le {Ω : Type*}
    (n : ℕ) (d θ R δ W : ℝ) (hd : 0 ≤ d) (hθ : 0 ≤ θ) (hR : 0 ≤ R) (hδ : 0 < δ)
    (k : ℕ) (X : ℝ≥0 → Ω → Fin n → ℝ) (T t : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s => X s ω)) (hx : ∀ s i,0 ≤ X s ω i)
    (h0 : laguerreTrace n (X 0 ω) ≤ W) :
    let ρ := boundedClosedExitTime (fun s ω => W-laguerreTrace n (X s ω)) T ω
    (∫ r in Ioc (0 : ℝ) ((min t ρ : ℝ≥0) : ℝ),
      (∑ i,vectorPartial (traceMomentTest n W (k+1)) i (X r.toNNReal ω)*
        laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i)+
      (1/2 : ℝ)*(∑ i,vectorSecondPartial (traceMomentTest n W (k+1)) i i (X r.toNNReal ω)*
        laguerreItoDiffusion (laguerreClip R (X r.toNNReal ω i))^2)) ≤
      ((k+1 : ℝ)*(laguerreTraceDimension n d θ+2*k))*
        ∫ r in Ioc (0 : ℝ) (t : ℝ),(laguerreTrace n (X (min r.toNNReal ρ) ω))^k := by
  dsimp only
  let ρ := boundedClosedExitTime (fun s ω => W-laguerreTrace n (X s ω)) T ω
  let τ := min t ρ
  let α := (k+1 : ℝ)*(laguerreTraceDimension n d θ+2*k)
  have hα : 0 ≤ α := mul_nonneg (by positivity)
    (add_nonneg (laguerreTraceDimension_nonneg n d θ hd hθ) (by positivity))
  let U := fun s => (laguerreTrace n (X (min s ρ) ω))^k
  let G := fun s => (∑ i,vectorPartial (traceMomentTest n W (k+1)) i (X s ω)*
    laguerreDriftRegularization n d θ R δ (X s ω) i)+
    (1/2 : ℝ)*(∑ i,vectorSecondPartial (traceMomentTest n W (k+1)) i i (X s ω)*
      laguerreItoDiffusion (laguerreClip R (X s ω i))^2)
  have hUc : Continuous U :=
    (((laguerreTrace_continuous n).comp hc).comp (continuous_id.min continuous_const)).pow k
  have hUi (S : ℝ≥0) : IntegrableOn (fun r : ℝ => U r.toNNReal) (Ioc (0 : ℝ) (S : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le S.coe_nonneg).mp ((hUc.comp continuous_real_toNNReal).intervalIntegrable 0 S)
  have hGc : Continuous G := by
    apply Continuous.add
    · apply continuous_finsetSum
      intro i _
      exact ((vectorPartial_continuous _ (traceMomentTest_contDiff n W (k+1)) i).comp hc).mul
        (((continuous_apply i).comp (laguerreDriftRegularization_lipschitz n d θ R δ hR hδ).continuous).comp hc)
    · apply continuous_const.mul
      apply continuous_finsetSum
      intro i _
      exact ((vectorSecondPartial_continuous _ (traceMomentTest_contDiff n W (k+1)) i i).comp hc).mul
        (((laguerreItoDiffusion_continuous.comp (laguerreClip_lipschitz R).continuous).comp
          ((continuous_apply i).comp hc)).pow 2)
  have hGi : IntegrableOn (fun r : ℝ => G r.toNNReal) (Ioc (0 : ℝ) (τ : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le τ.coe_nonneg).mp ((hGc.comp continuous_real_toNNReal).intervalIntegrable 0 τ)
  change (∫ r in Ioc (0 : ℝ) (τ : ℝ),G r.toNNReal) ≤ α*∫ r in Ioc (0 : ℝ) (t : ℝ),U r.toNNReal
  calc
    _ ≤ ∫ r in Ioc (0 : ℝ) (τ : ℝ),α*U r.toNNReal := by
      apply integral_mono_ae hGi ((hUi τ).const_mul α)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hrNN : r.toNNReal ≤ τ := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hrρ := hrNN.trans (min_le_right t ρ)
      have hcap := laguerre_trace_exit_cap n W X T ω hc h0 r.toNNReal hrρ
      have hh := laguerre_trace_moment_rate_le n d θ R δ W hθ hδ k (X r.toNNReal ω) (hx _) hcap
      simpa only [G,U,α,min_eq_left hrρ] using hh
    _ = α*∫ r in Ioc (0 : ℝ) (τ : ℝ),U r.toNNReal := integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hα
      apply setIntegral_mono_set (hUi t)
      · exact Eventually.of_forall fun r => pow_nonneg (laguerreTrace_nonneg n _ (hx _)) _
      · exact Eventually.of_forall fun r hr => ⟨hr.1,hr.2.trans (NNReal.coe_le_coe.mpr (min_le_left t ρ))⟩

end LaguerreGeneral.Internal
