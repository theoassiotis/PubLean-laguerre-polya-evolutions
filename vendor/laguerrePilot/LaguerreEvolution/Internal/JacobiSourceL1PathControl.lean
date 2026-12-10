module

public import LaguerreEvolution.Internal.JacobiSynchronousUniqueness
public import LaguerreEvolution.Internal.FiniteDriverItoSum
import Mathlib.Tactic

/-! Actual sign-noise comparison martingales for given source Jacobi SDEs. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_jacobi_synchronous_l1_path_control {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    jacobi_absolute_difference_ito (hB i) ℱ (hBa i) (hind i)
      (fun t ω => X t ω i) (fun t ω => Y t ω i)
      (fun t ω => jacobiItoDrift n a b θ (X t ω) i)
      (fun t ω => jacobiItoDrift n a b θ (Y t ω) i)
      (hxi i) (hyi i) (hxc i) (hyc i) (hXd i) (hYd i)
      (hX.mono fun _ h t => ⟨(h t).1 i, (h t).2 i⟩)
      (hY.mono fun _ h t => ⟨(h t).1 i, (h t).2 i⟩) (hXI i) (hYI i)
  have hsumMart := finiteItoDriverSum_martingale ℱ I hIm Finset.univ
  refine ⟨I, fun i => ⟨hIa i,hIm i,hIc i,hI2 i,hIH i,hmean i,hIto i⟩,
    hsumMart.stronglyAdapted, hsumMart,
    finiteItoDriverSum_continuous I hIc _, finiteItoDriverSum_memLp_two I hI2 _, ?_, ?_⟩
  · intro T
    have hIM (i) : Integrable (fun ω => I i T ω) P := (hIm i).integrable T
    simp only [finiteItoDriverSum, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => hIM i)]
    simp only [hmean, Finset.sum_const_zero]
  · have hdrift := jacobi_signed_drift_integral_nonpos_ae P n a b θ ha hb hθ X Y
      hXc hYc hX hY hXo hYo hXs hYs hXd hYd
    filter_upwards [ae_all_iff.mpr hIto, hdrift] with ω hi hd
    intro T
    have hs : (∑ i, |X T ω i-Y T ω i|) - (∑ i, |X 0 ω i-Y 0 ω i|) =
        (∑ i, I i T ω) +
        ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (X r.toNNReal ω i - Y r.toNNReal ω i) *
          (jacobiItoDrift n a b θ (X r.toNNReal ω) i - jacobiItoDrift n a b θ (Y r.toNNReal ω) i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hi i T
    simp only [finiteItoDriverSum, Finset.sum_apply]
    linarith only [hs, hd T]

end LaguerreGeneral.Internal
