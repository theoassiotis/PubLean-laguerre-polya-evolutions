module

public import MatrixBougerol.ZeroDriftPicardConvergence
public import MatrixBougerol.ZeroDriftPicardLimit

/-!
# Constructed zero-drift finite-driver SDEs with linear-growth coefficients

The actual Picard sequence, its geometric energies, its continuous L² limit
and all limiting stochastic integrals are constructed inside the proof.
No SDE solution, Picard convergence or moment envelope is assumed.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.ZeroDriftPicardConvergence MatrixBougerol.ZeroDriftPicardLimit

namespace MatrixBougerol.ZeroDriftSDE

/-- Global strong existence for zero-drift finite-dimensional SDEs with
globally Lipschitz, linear-growth diffusion coefficients. Actual canonical
Itô residuals and finite-horizon moment bounds are produced. -/
theorem exists_zeroDrift_sde
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ) (L C : ℝ≥0)
    (hσL : ∀ i a, LipschitzWith L (fun z => σ z i a))
    (hσ : ∀ z i a, ‖σ z i a‖ ≤ (C : ℝ) * (1 + ‖z‖))
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P) :
    ∃ X : ℝ≥0 → Ω → Fin n → ℝ,
    ∃ hXa : StronglyAdapted ℱ X,
    ∃ hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
    ∃ J : Fin n → Fin m → ℝ≥0 → Ω → ℝ,
      (∀ t, MemLp (X t) 2 P) ∧ (X 0 =ᵐ[P] ξ) ∧
      (∀ i, Martingale (fun t ω => X t ω i) ℱ P) ∧
      (∀ i a, StronglyAdapted ℱ (J i a) ∧ Martingale (J i a) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => J i a t ω)) ∧ (∀ t, MemLp (J i a t) 2 P) ∧
        ∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => σ (X t ω) i a) T ∧
          J i a T =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H) ∧
      (∀ᵐ ω ∂P, ∀ T i, X T ω i = ξ ω i + ∑ a : Fin m, J i a T ω) ∧
      (∀ᵐ ω ∂P, ∀ T i, X T ω i - X 0 ω i =
        ∑ a : Fin m, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
          (fun t ω => σ (X t ω) i a)
          (fun t => (hσL i a).continuous.comp_stronglyMeasurable (hXa t))
          (hXc.mono fun _ h => (hσL i a).continuous.comp h) T ω) ∧
      ∀ T s, s ≤ T → (∫ ω, ‖X s ω‖ ^ 2 ∂P) ≤ ∑ i : Fin n, ∫ ω, X T ω i ^ 2 ∂P := by
  classical
  obtain ⟨Xk, Ik, _, hstate, hnoise, hrec, hgeo⟩ :=
    exists_zeroDrift_picard_sequence_geometric n m B hB ℱ hBa hind σ L C hσL hσ ξ hξa hξ2
  obtain ⟨X, hXa, hXc, hX2, hXM, hconv⟩ := exists_coordinate_martingale_limit n ℱ Xk
    (fun k i => (hstate k).2.2.2.2 i) (fun k => (hstate k).2.1)
    (fun k t => (hstate k).2.2.1 t) hgeo
  obtain ⟨J, hJ, hJcan, hIconv⟩ := exists_canonical_coefficient_limit n m B hB ℱ hBa hind
    σ L C hσL hσ Xk X (fun k => (hstate k).1) (fun k => (hstate k).2.1)
    (fun k t => (hstate k).2.2.1 t) (fun k i => (hstate k).2.2.2.2 i)
    hXa hXc hX2 hXM hconv Ik (fun k i a T => (hnoise k i a).2.2.2.2 T)
  let R := fun i T ω => ξ ω i + ∑ a : Fin m, J i a T ω
  have hR2 (i T) : MemLp (R i T) 2 P :=
    (hξ2.eval i).add (memLp_finsetSum Finset.univ fun a _ => (hJ i a).2.2.2.1 T)
  have hRc (i) : ∀ᵐ ω ∂P, Continuous (fun T => R i T ω) := by
    filter_upwards [ae_all_iff.mpr (fun a => (hJ i a).2.2.1)] with ω hω
    exact continuous_const.add (continuous_finsetSum Finset.univ fun a _ => hω a)
  have heq (i : Fin n) (T : ℝ≥0) : (fun ω => X T ω i) =ᵐ[P] R i T := by
    have hD2 (k a) : MemLp (fun ω => Ik k i a T ω - J i a T ω) 2 P :=
      ((hnoise k i a).2.2.2.1 T).sub ((hJ i a).2.2.2.1 T)
    have hbound (k) : (∫ ω, (Xk (k + 1) T ω i - R i T ω) ^ 2 ∂P) ≤
        (m : ℝ) * ∑ a : Fin m, ∫ ω, (Ik k i a T ω - J i a T ω) ^ 2 ∂P := by
      have hp : ∀ᵐ ω ∂P, Xk (k + 1) T ω i - R i T ω =
          ∑ a : Fin m, (Ik k i a T ω - J i a T ω) := by
        filter_upwards [hrec] with ω hω
        rw [hω k T i]
        dsimp only [R]
        rw [Finset.sum_sub_distrib]
        ring
      calc
        _ = ∫ ω, (∑ a : Fin m, (Ik k i a T ω - J i a T ω)) ^ 2 ∂P :=
          integral_congr_ae (hp.mono fun ω h => congrArg (fun z : ℝ => z ^ 2) h)
        _ ≤ ∫ ω, (m : ℝ) * ∑ a : Fin m, (Ik k i a T ω - J i a T ω) ^ 2 ∂P := by
          apply integral_mono (memLp_finsetSum _ fun a _ => hD2 k a).integrable_sq
            ((integrable_finsetSum _ fun a _ => (hD2 k a).integrable_sq).const_mul _)
          intro ω
          simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
            (fun _ => (1 : ℝ)) (fun a => Ik k i a T ω - J i a T ω)
        _ = _ := by
          rw [integral_const_mul, integral_finsetSum _ (fun a _ => (hD2 k a).integrable_sq)]
    have hsum : Tendsto
        (fun k => (m : ℝ) * ∑ a : Fin m, ∫ ω, (Ik k i a T ω - J i a T ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero, mul_zero] using
        (tendsto_finsetSum Finset.univ (fun a _ => hIconv i a T)).const_mul (m : ℝ)
    have hRlim := squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) hbound hsum
    have hpR := real_tendstoInMeasure_of_mean_square_tendsto
      (fun k ω => Xk (k + 1) T ω i) (R i T)
      (fun k => (((hstate (k + 1)).2.2.1 T).eval i).sub (hR2 i T)) hRlim
    have hpX := (real_tendstoInMeasure_of_mean_square_tendsto
      (fun k ω => Xk k T ω i) (fun ω => X T ω i)
      (fun k => (((hstate k).2.2.1 T).eval i).sub ((hX2 T).eval i)) (hconv i T)).comp
        (Filter.tendsto_add_atTop_nat 1)
    exact tendstoInMeasure_ae_unique hpX hpR
  have hcommon (i) := continuous_process_indistinguishable (fun t ω => X t ω i) (R i)
    (hXc.mono fun _ h => (continuous_apply i).comp h) (hRc i) (heq i)
  have hrecX : ∀ᵐ ω ∂P, ∀ T i, X T ω i = ξ ω i + ∑ a : Fin m, J i a T ω := by
    filter_upwards [ae_all_iff.mpr hcommon] with ω hω
    intro T i
    exact hω i T
  have hJ0 (i a) : J i a 0 =ᵐ[P] 0 := by
    rw [hJcan i a]
    exact continuousLocalIto_zero_time (hB a) ℱ (hBa a) (hind a)
      (fun t ω => σ (X t ω) i a)
      (fun t => (hσL i a).continuous.comp_stronglyMeasurable (hXa t))
      (hXc.mono fun _ h => (hσL i a).continuous.comp h)
  have hX0 : X 0 =ᵐ[P] ξ := by
    filter_upwards [hrecX, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hJ0 i))] with ω hr hz
    ext i
    rw [hr 0 i]
    simp only [hz, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  refine ⟨X, hXa, hXc, J, hX2, hX0, hXM, hJ, hrecX, ?_, ?_⟩
  · filter_upwards [hrecX, hX0] with ω hr hzero
    intro T i
    have h0i := congrFun hzero i
    rw [h0i, hr T i, add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro a _
    rw [hJcan i a]
  · intro T s hs
    exact vector_martingale_prefix_moment n ℱ X hXM hX2 hs

end MatrixBougerol.ZeroDriftSDE
