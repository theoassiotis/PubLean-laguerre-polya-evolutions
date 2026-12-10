module

public import LaguerreEvolution.Internal.JacobiSourceL1PathControl
public import LaguerreEvolution.Internal.ItoCutoffEnergy
public import LaguerreEvolution.Internal.BoundedProcessExpectation
import Mathlib.Tactic

/-! Produced energy for the actual synchronous source Jacobi sign-noise sum. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_source_sign_noise_sum_energy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXo : ∀ᵐ ω ∂P, ∀ t, Monotone (X t ω))
    (hYo : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω))
    (hXs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (hYs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y r.toNNReal ω))
    (hXd : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X r.toNNReal ω) i) volume s t)
    (hYd : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift n a b θ (X r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i - Y 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift n a b θ (Y r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (I : Fin n → ℝ≥0 → Ω → ℝ) (hI2 : ∀ i t, MemLp (I i t) 2 P)
    (hIH : ∀ i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
        (fun t ω => Real.sign (X t ω i - Y t ω i) *
          (jacobiItoDiffusion (X t ω i) - jacobiItoDiffusion (Y t ω i))) T ∧
      I i T =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) :
    ∀ T, (∫ ω, finiteItoDriverSum I Finset.univ T ω ^ 2 ∂P) ≤
      4 * n * T * (∫ ω, ∑ i, |X 0 ω i - Y 0 ω i| ∂P) := by
  let K := fun i t ω => Real.sign (X t ω i-Y t ω i) *
    (jacobiItoDiffusion (X t ω i)-jacobiItoDiffusion (Y t ω i))
  let Q := fun i t ω => K i t ω ^ 2
  have hxi (i) : StronglyAdapted ℱ (fun t ω => X t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hyi (i) : StronglyAdapted ℱ (fun t ω => Y t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hYa t)
  have hxc (i) : ∀ᵐ ω ∂P, Continuous (fun t => X t ω i) :=
    hXc.mono fun _ h => (continuous_apply i).comp h
  have hyc (i) : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω i) :=
    hYc.mono fun _ h => (continuous_apply i).comp h
  have hKa (i) : StronglyAdapted ℱ (K i) := jacobi_signed_noise_adapted ℱ _ _ (hxi i) (hyi i)
  have hKc (i) : ∀ᵐ ω ∂P, Continuous (fun t => K i t ω) :=
    jacobi_signed_noise_paths_continuous P _ _ (hxc i) (hyc i)
  have hKb (i) : ∀ᵐ ω ∂P, ∀ t, ‖K i t ω‖ ≤ (2 : ℝ) := by
    filter_upwards [hX,hY] with ω hx hy t
    exact jacobi_signed_noise_bound _ _ ⟨(hx t).1 i,(hx t).2 i⟩ ⟨(hy t).1 i,(hy t).2 i⟩
  have hQm (i) (t : ℝ≥0) : AEStronglyMeasurable (Q i t) P :=
    (((hKa i t).mono (ℱ.le t)).aestronglyMeasurable).pow 2
  have hQc (i) : ∀ᵐ ω ∂P, Continuous (fun t => Q i t ω) := (hKc i).mono fun _ h => h.pow 2
  have hQb (i) : ∀ᵐ ω ∂P, ∀ t, ‖Q i t ω‖ ≤ ((4 : ℝ≥0) : ℝ) := by
    filter_upwards [hKb i] with ω h t
    simpa only [Q,norm_pow,NNReal.coe_ofNat,show (2 : ℝ)^2=4 by norm_num] using
      pow_le_pow_left₀ (norm_nonneg _) (h t) 2
  have hQi (i) (t : ℝ≥0) : Integrable (Q i t) P :=
    (integrable_const (4 : ℝ)).mono' (hQm i t) ((hQb i).mono fun _ h => h t)
  have hEc (i) : Continuous (fun t => ∫ ω,Q i t ω ∂P) :=
    bounded_process_expectation_continuous (Q i) (hQm i) (hQc i) 4 (hQb i)
  have hD (t : ℝ≥0) := jacobi_synchronous_l1_contraction n a b θ ha hb hθ B hB ℱ hBa hind
    X Y hXa hYa hXc hYc hX hY hXo hYo hXs hYs hXd hYd hXI hYI t
  have hsign (x y : ℝ) :
      (Real.sign (x-y)*(jacobiItoDiffusion x-jacobiItoDiffusion y))^2 ≤
        (jacobiItoDiffusion x-jacobiItoDiffusion y)^2 := by
    have hs : (Real.sign (x-y))^2 ≤ 1 := by
      have h := real_sign_abs_le_one (x-y)
      nlinarith [sq_abs (Real.sign (x-y)),abs_nonneg (Real.sign (x-y))]
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq (one_mul _)
  have hpoint (t : ℝ≥0) : (∫ ω,∑ i,Q i t ω ∂P) ≤
      4*(∫ ω,∑ i,|X 0 ω i-Y 0 ω i| ∂P) := by
    have h := integral_mono_ae (integrable_finsetSum _ fun i _ => hQi i t) ((hD t).1.const_mul 4) (by
      filter_upwards [hX,hY] with ω hx hy
      change (∑ i,(Real.sign (X t ω i-Y t ω i)*
        (jacobiItoDiffusion (X t ω i)-jacobiItoDiffusion (Y t ω i)))^2) ≤ _
      exact (Finset.sum_le_sum fun i _ => hsign _ _).trans
        (jacobiItoDiffusion_sum_sub_sq_le n _ _ (hx t) (hy t)))
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hD t).2 (by norm_num))
  intro T
  have hEi (i) : IntegrableOn (fun r : ℝ => ∫ ω,Q i r.toNNReal ω ∂P)
      (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((hEc i).comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have henergy (i) : (∫ ω,I i T ω^2 ∂P) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ),∫ ω,Q i r.toNNReal ω ∂P := by
    obtain ⟨H,hH,hI⟩ := hIH i T
    rw [integral_congr_ae (hI.mono fun _ h => congrArg (fun z : ℝ => z^2) h)]
    exact ito_terminal_cutoff_energy_time (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (K i) T H hH
  have hsum : (∑ i,∫ ω,I i T ω^2 ∂P) ≤
      4*T*(∫ ω,∑ i,|X 0 ω i-Y 0 ω i| ∂P) := by
    simp_rw [henergy]
    rw [← integral_finsetSum _ (fun i _ => hEi i)]
    have heq : (fun r : ℝ => ∑ i,∫ ω,Q i r.toNNReal ω ∂P) =
        (fun r : ℝ => ∫ ω,∑ i,Q i r.toNNReal ω ∂P) := by
      funext r
      exact (integral_finsetSum _ (fun i _ => hQi i r.toNNReal)).symm
    rw [heq]
    have h := integral_mono_of_nonneg (μ:=volume.restrict (Ioc (0 : ℝ) (T : ℝ)))
      (Eventually.of_forall fun r => integral_nonneg fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (integrable_const (4*(∫ ω,∑ i,|X 0 ω i-Y 0 ω i| ∂P)))
      (Eventually.of_forall fun r => hpoint r.toNNReal)
    rw [setIntegral_const,Real.volume_real_Ioc_of_le T.coe_nonneg,sub_zero,smul_eq_mul] at h
    nlinarith only [h]
  have hpointSum (ω : Ω) : finiteItoDriverSum I Finset.univ T ω^2 ≤ (n : ℝ)*(∑ i,I i T ω^2) := by
    simpa only [finiteItoDriverSum,Finset.sum_apply,one_mul,one_pow,
      Finset.sum_const,Finset.card_fin,nsmul_eq_mul,mul_one] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => I i T ω))
  have hsumI : Integrable (fun ω => ∑ i,I i T ω^2) P :=
    integrable_finsetSum _ fun i _ => (hI2 i T).integrable_sq
  have h := integral_mono ((finiteItoDriverSum_memLp_two I hI2 _ T).integrable_sq)
    (hsumI.const_mul (n : ℝ)) hpointSum
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hI2 i T).integrable_sq)] at h
  calc
    _ ≤ (n : ℝ)*(∑ i,∫ ω,I i T ω^2 ∂P) := h
    _ ≤ (n : ℝ)*(4*T*(∫ ω,∑ i,|X 0 ω i-Y 0 ω i| ∂P)) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
lemma exists_jacobi_synchronous_l1_path_control_with_energy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXo : ∀ᵐ ω ∂P, ∀ t, Monotone (X t ω))
    (hYo : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω))
    (hXs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (hYs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y r.toNNReal ω))
    (hXd : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X r.toNNReal ω) i) volume s t)
    (hYd : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift n a b θ (X r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i - Y 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift n a b θ (Y r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) :
    ∃ I : Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i, StronglyAdapted ℱ (I i) ∧ Martingale (I i) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I i t ω)) ∧ (∀ t, MemLp (I i t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => Real.sign (X t ω i - Y t ω i) *
              (jacobiItoDiffusion (X t ω i) - jacobiItoDiffusion (Y t ω i))) T ∧
          I i T =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (∀ T, (∫ ω, I i T ω ∂P) = 0) ∧
        ∀ᵐ ω ∂P, ∀ T,
          |X T ω i - Y T ω i| - |X 0 ω i - Y 0 ω i| = I i T ω +
            ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (X r.toNNReal ω i - Y r.toNNReal ω i) *
              (jacobiItoDrift n a b θ (X r.toNNReal ω) i - jacobiItoDrift n a b θ (Y r.toNNReal ω) i)) ∧
      StronglyAdapted ℱ (finiteItoDriverSum I Finset.univ) ∧
      Martingale (finiteItoDriverSum I Finset.univ) ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => finiteItoDriverSum I Finset.univ t ω)) ∧
      (∀ t, MemLp (finiteItoDriverSum I Finset.univ t) 2 P) ∧
      (∀ T, (∫ ω, finiteItoDriverSum I Finset.univ T ω ∂P) = 0) ∧
      (∀ᵐ ω ∂P, ∀ T,
        (∑ i, |X T ω i - Y T ω i|) ≤
          (∑ i, |X 0 ω i - Y 0 ω i|) + finiteItoDriverSum I Finset.univ T ω) ∧
      ∀ T, (∫ ω, finiteItoDriverSum I Finset.univ T ω ^ 2 ∂P) ≤
        4 * n * T * (∫ ω, ∑ i, |X 0 ω i - Y 0 ω i| ∂P) := by
  obtain ⟨I,hcoord,hMa,hMm,hMc,hM2,hmean,hpath⟩ :=
    exists_jacobi_synchronous_l1_path_control n a b θ ha hb hθ B hB ℱ hBa hind
      X Y hXa hYa hXc hYc hX hY hXo hYo hXs hYs hXd hYd hXI hYI
  refine ⟨I,hcoord,hMa,hMm,hMc,hM2,hmean,hpath,?_⟩
  exact jacobi_source_sign_noise_sum_energy n a b θ ha hb hθ B hB ℱ hBa hind
    X Y hXa hYa hXc hYc hX hY hXo hYo hXs hYs hXd hYd hXI hYI
    I (fun i => (hcoord i).2.2.2.1) (fun i => (hcoord i).2.2.2.2.1)

end LaguerreGeneral.Internal
