module

public import LaguerreEvolution.Internal.LaguerreAbsoluteDifferenceIto
public import LaguerreEvolution.Internal.FiniteDriverItoSum
public import LaguerreEvolution.Internal.VectorL1Expectation
import Mathlib.Tactic

/-! Actual sign-noise comparison martingales for given source Laguerre SDEs. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_laguerre_synchronous_l1_path_control {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) :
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
      ∀ᵐ ω ∂P, ∀ T,
        (∑ i, |X T ω i - Y T ω i|) ≤
          (∑ i, |X 0 ω i - Y 0 ω i|) + finiteItoDriverSum I Finset.univ T ω := by
  have hxi (i) : StronglyAdapted ℱ (fun t ω => X t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hyi (i) : StronglyAdapted ℱ (fun t ω => Y t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hYa t)
  have hxc (i) : ∀ᵐ ω ∂P, Continuous (fun t => X t ω i) :=
    hXc.mono fun _ h => (continuous_apply i).comp h
  have hyc (i) : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω i) :=
    hYc.mono fun _ h => (continuous_apply i).comp h
  choose I hIa hIm hIc hI2 hIH hmean hIto using fun i =>
    laguerre_absolute_difference_ito (hB i) ℱ (hBa i) (hind i)
      (fun t ω => X t ω i) (fun t ω => Y t ω i)
      (fun t ω => laguerreItoDrift n d θ (X t ω) i)
      (fun t ω => laguerreItoDrift n d θ (Y t ω) i)
      (hxi i) (hyi i) (hxc i) (hyc i) (hXd i) (hYd i)
      (hX.mono fun _ h t => h t i)
      (hY.mono fun _ h t => h t i) (hXI i) (hYI i)
  have hsumMart := finiteItoDriverSum_martingale ℱ I hIm Finset.univ
  refine ⟨I, fun i => ⟨hIa i,hIm i,hIc i,hI2 i,hIH i,hmean i,hIto i⟩,
    hsumMart.stronglyAdapted, hsumMart,
    finiteItoDriverSum_continuous I hIc _, finiteItoDriverSum_memLp_two I hI2 _, ?_, ?_⟩
  · intro T
    have hIM (i) : Integrable (fun ω => I i T ω) P := (hIm i).integrable T
    simp only [finiteItoDriverSum, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => hIM i)]
    simp only [hmean, Finset.sum_const_zero]
  · have hdrift : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (X r.toNNReal ω i-Y r.toNNReal ω i)*
          (laguerreItoDrift n d θ (X r.toNNReal ω) i-laguerreItoDrift n d θ (Y r.toNNReal ω) i)) ≤ 0 := by
      filter_upwards [hXc,hYc,hX,hY,hXo,hYo,hXs,hYs,ae_all_iff.mpr hXd,ae_all_iff.mpr hYd] with
        ω hxc hyc hxn hyn hxo hyo hxs hys hxd hyd T
      exact (laguerre_signed_drift_integral_nonpos n d θ hθ _ _ hxc hyc hxn hyn hxo hyo hxs hys hxd hyd T).2
    filter_upwards [ae_all_iff.mpr hIto, hdrift] with ω hi hd
    intro T
    have hs : (∑ i, |X T ω i-Y T ω i|) - (∑ i, |X 0 ω i-Y 0 ω i|) =
        (∑ i, I i T ω) +
        ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (X r.toNNReal ω i - Y r.toNNReal ω i) *
          (laguerreItoDrift n d θ (X r.toNNReal ω) i - laguerreItoDrift n d θ (Y r.toNNReal ω) i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hi i T
    simp only [finiteItoDriverSum, Finset.sum_apply]
    linarith only [hs, hd T]


set_option backward.isDefEq.respectTransparency false in
lemma source_l1_contraction_of_path_control {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ) (n : ℕ)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hmean : ∀ T, (∫ ω, M T ω ∂P) = 0)
    (hpath : ∀ᵐ ω ∂P, ∀ T, (∑ i, |X T ω i-Y T ω i|) ≤
      (∑ i, |X 0 ω i-Y 0 ω i|)+M T ω)
    (hD0 : Integrable (fun ω => ∑ i, |X 0 ω i-Y 0 ω i|) P) (T : ℝ≥0) :
    Integrable (fun ω => ∑ i, |X T ω i-Y T ω i|) P ∧
      (∫ ω, ∑ i, |X T ω i-Y T ω i| ∂P) ≤ ∫ ω, ∑ i, |X 0 ω i-Y 0 ω i| ∂P := by
  have hm : AEStronglyMeasurable (fun ω => ∑ i, |X T ω i-Y T ω i|) P :=
    (((vector_l1_distance_stronglyAdapted ℱ n X Y hXa hYa) T).mono
    (ℱ.le T)).aestronglyMeasurable
  have hR := hD0.add (hM.integrable T)
  have hi : Integrable (fun ω => ∑ i, |X T ω i-Y T ω i|) P := by
    apply hR.mono' hm
    filter_upwards [hpath] with ω hp
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact hp T
  refine ⟨hi,?_⟩
  have h := integral_mono_ae hi hR (hpath.mono fun _ hp => hp T)
  simp only [Pi.add_apply] at h
  rw [integral_add hD0 (hM.integrable T),hmean T,add_zero] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_synchronous_l1_contraction {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    ∀ T, Integrable (fun ω => ∑ i, |X T ω i-Y T ω i|) P ∧
      (∫ ω, ∑ i, |X T ω i-Y T ω i| ∂P) ≤ ∫ ω, ∑ i, |X 0 ω i-Y 0 ω i| ∂P := by
  obtain ⟨I,_hcoord,_hMa,hMm,_hMc,_hM2,hmean,hpath⟩ :=
    exists_laguerre_synchronous_l1_path_control n d θ hθ B hB ℱ hBa hind
      X Y hXa hYa hXc hYc hX hY hXo hYo hXs hYs hXd hYd hXI hYI
  exact source_l1_contraction_of_path_control ℱ n X Y hXa hYa
    (finiteItoDriverSum I Finset.univ) hMm hmean hpath hD0

end LaguerreGeneral.Internal
