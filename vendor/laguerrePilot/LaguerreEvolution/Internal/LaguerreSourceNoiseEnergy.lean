module

public import LaguerreEvolution.Internal.LaguerreSourceL1PathControl
public import LaguerreEvolution.Internal.ItoCutoffEnergy
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Actual finite energy for the source Laguerre sign-noise sum, obtained from
own terminal classes and the produced L¹ contraction. No bounded diffusion or
expected drift integrability premise is used. -/
public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_source_sign_noise_sum_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hX : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (hY : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ Y t ω i)
    (hcon : ∀ t, Integrable (fun ω => ∑ i, |X t ω i-Y t ω i|) P ∧
      (∫ ω, ∑ i, |X t ω i-Y t ω i| ∂P) ≤ ∫ ω, ∑ i, |X 0 ω i-Y 0 ω i| ∂P)
    (I : Fin n → ℝ≥0 → Ω → ℝ) (hI2 : ∀ i t, MemLp (I i t) 2 P)
    (hIH : ∀ i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
        (fun t ω => Real.sign (X t ω i-Y t ω i)*
          (laguerreItoDiffusion (X t ω i)-laguerreItoDiffusion (Y t ω i))) T ∧
      I i T =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) :
    ∀ T, (∫ ω, finiteItoDriverSum I Finset.univ T ω ^ 2 ∂P) ≤
      4*n*T*(∫ ω, ∑ i, |X 0 ω i-Y 0 ω i| ∂P) := by
  intro T
  let K := fun i t ω => Real.sign (X t ω i-Y t ω i)*
    (laguerreItoDiffusion (X t ω i)-laguerreItoDiffusion (Y t ω i))
  let Q := fun i z => horizonIntegrand (K i) T z ^ 2
  let C := 4*(∫ ω, ∑ i, |X 0 ω i-Y 0 ω i| ∂P)
  have hQi (i) : Integrable (Q i) (volume.prod P) := by
    obtain ⟨H,hH,_hI⟩ := hIH i T
    exact ((Lp.memLp H.val).ae_eq hH).integrable_sq
  have hQs : Integrable (fun z => ∑ i, Q i z) (volume.prod P) :=
    integrable_finsetSum _ fun i _ => hQi i
  have hsign (x y : ℝ) :
      (Real.sign (x-y)*(laguerreItoDiffusion x-laguerreItoDiffusion y))^2 ≤
        (laguerreItoDiffusion x-laguerreItoDiffusion y)^2 := by
    have hs : Real.sign (x-y)^2 ≤ 1 := by
      have h := real_sign_abs_le_one (x-y)
      nlinarith [sq_abs (Real.sign (x-y)),abs_nonneg (Real.sign (x-y))]
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq (one_mul _)
  have hQeq (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (T : ℝ)) (ω : Ω) :
      (∑ i, Q i (r,ω)) = ∑ i, K i r.toNNReal ω ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun q : ℝ => q^2) (indicator_of_mem (show (r,ω) ∈ itoTimeWindow T from hr) _)
  have hslice : ∀ᵐ r ∂volume, Integrable (fun ω => ∑ i, Q i (r,ω)) P :=
    ((integrable_prod_iff hQs.aestronglyMeasurable).mp hQs).1
  have hpoint : ∀ᵐ r ∂volume,
      (∫ ω, ∑ i, Q i (r,ω) ∂P) ≤ (Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ => C) r := by
    filter_upwards [hslice] with r hi
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · rw [indicator_of_mem hr]
      have hb : (∫ ω, ∑ i, Q i (r,ω) ∂P) ≤
          ∫ ω, 4*(∑ i, |X r.toNNReal ω i-Y r.toNNReal ω i|) ∂P := by
        apply integral_mono_ae hi ((hcon r.toNNReal).1.const_mul 4)
        filter_upwards [hX,hY] with ω hx hy
        rw [hQeq r hr ω]
        exact (Finset.sum_le_sum fun i _ => hsign _ _).trans
          (laguerreItoDiffusion_sum_sub_sq_le n _ _ (hx r.toNNReal) (hy r.toNNReal))
      rw [integral_const_mul] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (hcon r.toNNReal).2 (by norm_num))
    · have hz (ω : Ω) : (∑ i, Q i (r,ω)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp only [Q,horizonIntegrand,indicator_of_notMem
          (show (r,ω) ∉ itoTimeWindow T from hr),zero_pow (by decide : 2 ≠ 0)]
      simp only [hz,integral_zero,indicator_of_notMem hr,le_refl]
  have hCint : Integrable ((Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ => C)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const C)
  have hsumEnergy : (∑ i, ∫ ω, I i T ω ^ 2 ∂P) ≤ 4*T*(∫ ω, ∑ i, |X 0 ω i-Y 0 ω i| ∂P) := by
    have he (i) : (∫ ω, I i T ω ^ 2 ∂P) = ∫ z, Q i z ∂volume.prod P := by
      obtain ⟨H,hH,hI⟩ := hIH i T
      calc
        _ = ∫ ω, itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H ω ^ 2 ∂P :=
          integral_congr_ae (hI.mono fun _ h => congrArg (fun q : ℝ => q^2) h)
        _ = ∫ z, H.val z ^ 2 ∂volume.prod P :=
          itoTerminalIsometry_energy (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H
        _ = _ := integral_congr_ae (hH.mono fun _ h => congrArg (fun q : ℝ => q^2) h)
    simp_rw [he]
    rw [← integral_finsetSum _ (fun i _ => hQi i),integral_prod _ hQs]
    have h := integral_mono_ae hQs.integral_prod_left hCint hpoint
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,
      Real.volume_real_Ioc_of_le T.coe_nonneg,sub_zero,smul_eq_mul] at h
    exact h.trans_eq (by dsimp only [C]; ring)
  have hpointSum (ω : Ω) : finiteItoDriverSum I Finset.univ T ω ^ 2 ≤ (n : ℝ)*(∑ i, I i T ω ^ 2) := by
    simpa only [finiteItoDriverSum,Finset.sum_apply,one_mul,one_pow,
      Finset.sum_const,Finset.card_fin,nsmul_eq_mul,mul_one] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => I i T ω))
  have hsumI : Integrable (fun ω => ∑ i, I i T ω ^ 2) P :=
    integrable_finsetSum _ fun i _ => (hI2 i T).integrable_sq
  have h := integral_mono ((finiteItoDriverSum_memLp_two I hI2 _ T).integrable_sq)
    (hsumI.const_mul (n : ℝ)) hpointSum
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hI2 i T).integrable_sq)] at h
  calc
    _ ≤ (n : ℝ)*(∑ i, ∫ ω, I i T ω ^ 2 ∂P) := h
    _ ≤ (n : ℝ)*(4*T*(∫ ω, ∑ i, |X 0 ω i-Y 0 ω i| ∂P)) :=
      mul_le_mul_of_nonneg_left hsumEnergy (Nat.cast_nonneg n)
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
lemma exists_laguerre_synchronous_l1_path_control_with_energy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (d θ : ℝ) (hθ : 0 ≤ θ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (hY : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ Y t ω i)
    (hXo : ∀ᵐ ω ∂P, ∀ t, Monotone (X t ω))
    (hYo : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω))
    (hXs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (hYs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y r.toNNReal ω))
    (hXd : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X r.toNNReal ω) i) volume s t)
    (hYd : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (Y r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreItoDrift n d θ (X r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i - Y 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreItoDrift n d θ (Y r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hD0 : Integrable (fun ω => ∑ i, |X 0 ω i-Y 0 ω i|) P) :
    ∃ I : Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i, StronglyAdapted ℱ (I i) ∧ Martingale (I i) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I i t ω)) ∧ (∀ t, MemLp (I i t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => Real.sign (X t ω i - Y t ω i) *
              (laguerreItoDiffusion (X t ω i) - laguerreItoDiffusion (Y t ω i))) T ∧
          I i T =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (∀ T, (∫ ω, I i T ω ∂P) = 0) ∧
        ∀ᵐ ω ∂P, ∀ T,
          |X T ω i - Y T ω i| - |X 0 ω i - Y 0 ω i| = I i T ω +
            ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (X r.toNNReal ω i - Y r.toNNReal ω i) *
              (laguerreItoDrift n d θ (X r.toNNReal ω) i - laguerreItoDrift n d θ (Y r.toNNReal ω) i)) ∧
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
    exists_laguerre_synchronous_l1_path_control n d θ hθ B hB ℱ hBa hind
      X Y hXa hYa hXc hYc hX hY hXo hYo hXs hYs hXd hYd hXI hYI
  refine ⟨I,hcoord,hMa,hMm,hMc,hM2,hmean,hpath,?_⟩
  have hcon := source_l1_contraction_of_path_control ℱ n X Y hXa hYa
    (finiteItoDriverSum I Finset.univ) hMm hmean hpath hD0
  exact laguerre_source_sign_noise_sum_energy n B hB ℱ hBa hind X Y hX hY hcon I
    (fun i => (hcoord i).2.2.2.1) (fun i => (hcoord i).2.2.2.2.1)

end LaguerreGeneral.Internal
