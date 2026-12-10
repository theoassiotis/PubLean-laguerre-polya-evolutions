module

public import MatrixBougerol.FiniteDriverSDELift
public import LaguerreEvolution.Internal.BoundedLipschitzVectorGlobalUniqueness
import Mathlib.Tactic

/-!
# Pathwise uniqueness for bounded finite-driver SDEs

This is bounded-coefficient infrastructure. Each candidate stochastic term
must have its own actual terminal integral characterization. Its path
regularity is not assumed: a genuine bounded Picard step supplies the lifted
continuous adapted coordinate solution used in the uniqueness proof.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal MatrixBougerol.FiniteDriverSDELift

namespace MatrixBougerol.FiniteDriverSDEUniqueness

/-- Reconstruct a genuine diagonal solution above a candidate finite-driver
solution. All regularity and diagonal integral classes are produced. -/
theorem exists_diagonal_lift_of_finite_driver_solution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (a₀ : Fin m) (B : Fin m → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ)
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : ∀ i, LipschitzWith Lb (fun x => b x i))
    (hσL : ∀ i a, LipschitzWith Lσ (fun x => σ x i a))
    (hb : ∀ x i, ‖b x i‖ ≤ (Cb : ℝ)) (hσ : ∀ x i a, ‖σ x i a‖ ≤ (Cσ : ℝ))
    (X : ℝ≥0 → Ω → Fin n → ℝ) (I : Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ i t, MemLp (fun ω => X t ω i) 2 P)
    (hXI : ∀ i a S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => σ (X t ω) i a) S ∧
      I i a S =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H)
    (hrecX : ∀ᵐ ω ∂P, ∀ S i, X S ω i = X 0 ω i +
      (∫ r in Ioc (0 : ℝ) (S : ℝ), b (X r.toNNReal ω) i) + ∑ a : Fin m, I i a S ω) :
    ∃ U : ℝ≥0 → Ω → Fin (n * m) → ℝ,
      StronglyAdapted ℱ U ∧ (∀ᵐ ω ∂P, Continuous (fun t => U t ω)) ∧
      (∀ k t, MemLp (fun ω => U t ω k) 2 P) ∧
      (U 0 =ᵐ[P] fun ω => liftInitial a₀ (X 0 ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, liftSum n m (U t ω) = X t ω) ∧
      ∀ k S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => liftDiffusion σ (U t ω) k) S ∧
        (fun ω => U S ω k - U 0 ω k -
          ∫ r in Ioc (0 : ℝ) (S : ℝ), liftDrift a₀ b (U r.toNNReal ω) k) =ᵐ[P]
            itoTerminalIsometry (hB (finProdFinEquiv.symm k).2).toIsPreBrownianReal
              ℱ (hBa (finProdFinEquiv.symm k).2) (hind (finProdFinEquiv.symm k).2) H := by
  classical
  let E : ℝ≥0 → Ω → Fin (n * m) → ℝ := fun t ω => liftInitial a₀ (X t ω)
  have hEa : StronglyAdapted ℱ E :=
    fun t => (continuous_liftInitial a₀).comp_stronglyMeasurable (hXa t)
  have hEc : ∀ᵐ ω ∂P, Continuous (fun t => E t ω) :=
    hXc.mono fun _ h => (continuous_liftInitial a₀).comp h
  have hξ2 (k : Fin (n * m)) : MemLp (fun ω => liftInitial a₀ (X 0 ω) k) 2 P := by
    by_cases ha : (finProdFinEquiv.symm k).2 = a₀
    · simpa only [liftInitial, ha, ite_true] using hX2 (finProdFinEquiv.symm k).1 0
    · simpa only [liftInitial, ha, ite_false] using
        (memLp_const (0 : ℝ) : MemLp (fun _ : Ω => (0 : ℝ)) 2 P)
  obtain ⟨U, J, hUa, hUc, hU2, hU0, _, _, hJcoord, hrecU, _⟩ :=
    exists_bounded_vector_picard_step (n * m)
      (fun k => B (finProdFinEquiv.symm k).2)
      (fun k => hB (finProdFinEquiv.symm k).2) ℱ
      (fun k => hBa (finProdFinEquiv.symm k).2)
      (fun k => hind (finProdFinEquiv.symm k).2)
      (liftDrift a₀ b) (liftDiffusion σ)
      (continuous_pi fun k => (lipschitzWith_liftDrift a₀ b Lb hbL k).continuous)
      (continuous_pi fun k => (lipschitzWith_liftDiffusion σ Lσ hσL k).continuous)
      Cb Cσ (norm_liftDrift_le a₀ b Cb hb) (norm_liftDiffusion_le σ Cσ hσ)
      (fun ω => liftInitial a₀ (X 0 ω))
      ((continuous_liftInitial a₀).comp_stronglyMeasurable (hXa 0)) hξ2 E hEa hEc
  have hJI (i : Fin n) (a : Fin m) (S : ℝ≥0) :
      (fun ω => J S ω (finProdFinEquiv (i, a))) =ᵐ[P] I i a S := by
    obtain ⟨H, hH, hJ⟩ := (hJcoord (finProdFinEquiv (i, a))).2.2.1 S
    obtain ⟨G, hG, hI⟩ := hXI i a S
    have hH' : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => σ (X t ω) i a) S := by
      simpa only [liftDiffusion, E, liftSum_liftInitial, Equiv.symm_apply_apply] using hH
    have hHG : H = G := Subtype.ext (Lp.ext (hH'.trans hG.symm))
    subst G
    have hJ' : (fun ω => J S ω (finProdFinEquiv (i, a))) =ᵐ[P]
        itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H := by
      simpa only [Equiv.symm_apply_apply] using hJ
    exact hJ'.trans hI.symm
  have hsumFixed (S : ℝ≥0) (i : Fin n) :
      (fun ω => liftSum n m (U S ω) i) =ᵐ[P] (fun ω => X S ω i) := by
    filter_upwards [hrecU, hrecX, ae_all_iff.mpr (fun a => hJI i a S)] with ω hU hX hJ
    change (∑ a : Fin m, U S ω (finProdFinEquiv (i, a))) = _
    calc
      _ = ∑ a : Fin m, (liftInitial a₀ (X 0 ω) (finProdFinEquiv (i, a)) +
          (∫ r in Ioc (0 : ℝ) (S : ℝ),
            liftDrift a₀ b (E r.toNNReal ω) (finProdFinEquiv (i, a))) +
          J S ω (finProdFinEquiv (i, a))) :=
        Finset.sum_congr rfl fun a _ => hU S (finProdFinEquiv (i, a))
      _ = X 0 ω i + (∫ r in Ioc (0 : ℝ) (S : ℝ), b (X r.toNNReal ω) i) +
          ∑ a : Fin m, I i a S ω := by
        simp only [liftInitial, liftDrift, E, liftSum_liftInitial,
          Equiv.symm_apply_apply, Finset.sum_add_distrib, hJ]
        have hi (a : Fin m) :
            (∫ r in Ioc (0 : ℝ) (S : ℝ), if a = a₀ then b (X r.toNNReal ω) i else 0) =
            if a = a₀ then (∫ r in Ioc (0 : ℝ) (S : ℝ), b (X r.toNNReal ω) i) else 0 := by
          by_cases ha : a = a₀ <;> simp only [ha, ite_true, ite_false, integral_zero]
        simp_rw [hi]
        simp
      _ = _ := (hX S i).symm
  have hsumI (i : Fin n) : ∀ᵐ ω ∂P, ∀ t, liftSum n m (U t ω) i = X t ω i :=
    continuous_process_indistinguishable _ _
      (hUc.mono fun _ h => ((continuous_apply i).comp (lipschitzWith_liftSum n m).continuous).comp h)
      (hXc.mono fun _ h => (continuous_apply i).comp h) (fun t => hsumFixed t i)
  have hsum : ∀ᵐ ω ∂P, ∀ t, liftSum n m (U t ω) = X t ω := by
    filter_upwards [ae_all_iff.mpr hsumI] with ω hω t
    exact funext fun i => hω i t
  refine ⟨U, hUa, hUc, hU2, hU0, hsum, ?_⟩
  intro k S
  obtain ⟨H, hH, hJ⟩ := (hJcoord k).2.2.1 S
  refine ⟨H, hH.trans ?_, ?_⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hsum] with z hz
    by_cases ht : z ∈ itoTimeWindow S
    · simp only [horizonIntegrand, Set.indicator_of_mem ht, liftDiffusion, E, liftSum_liftInitial]
      rw [hz z.1.toNNReal]
    · simp only [horizonIntegrand, Set.indicator_of_notMem ht]
  · filter_upwards [hrecU, hU0, hsum, hJ] with ω hr h₀ hs hj
    have hD : (∫ r in Ioc (0 : ℝ) (S : ℝ), liftDrift a₀ b (E r.toNNReal ω) k) =
        ∫ r in Ioc (0 : ℝ) (S : ℝ), liftDrift a₀ b (U r.toNNReal ω) k := by
      apply integral_congr_ae
      exact Eventually.of_forall fun r => by
        simp only [liftDrift, E, liftSum_liftInitial]
        rw [hs r.toNNReal]
    have hu := hr S k
    have hz := congrFun h₀ k
    change U S ω k - U 0 ω k - _ = _
    rw [hD] at hu
    linarith only [hu, hz, hj]

/-- Pathwise uniqueness for the bounded globally Lipschitz general
finite-driver equation, with each candidate integral characterized directly. -/
theorem bounded_lipschitz_finite_driver_pathwise_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (hm : 0 < m) (B : Fin m → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ)
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : ∀ i, LipschitzWith Lb (fun x => b x i))
    (hσL : ∀ i a, LipschitzWith Lσ (fun x => σ x i a))
    (hb : ∀ x i, ‖b x i‖ ≤ (Cb : ℝ)) (hσ : ∀ x i a, ‖σ x i a‖ ≤ (Cσ : ℝ))
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (I J : Fin n → Fin m → ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX2 : ∀ i t, MemLp (fun ω => X t ω i) 2 P)
    (hY2 : ∀ i t, MemLp (fun ω => Y t ω i) 2 P)
    (hXI : ∀ i a S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => σ (X t ω) i a) S ∧
      I i a S =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H)
    (hYI : ∀ i a S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => σ (Y t ω) i a) S ∧
      J i a S =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H)
    (hrecX : ∀ᵐ ω ∂P, ∀ S i, X S ω i = X 0 ω i +
      (∫ r in Ioc (0 : ℝ) (S : ℝ), b (X r.toNNReal ω) i) + ∑ a : Fin m, I i a S ω)
    (hrecY : ∀ᵐ ω ∂P, ∀ S i, Y S ω i = Y 0 ω i +
      (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω) i) + ∑ a : Fin m, J i a S ω)
    (h0 : X 0 =ᵐ[P] Y 0) : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  let a₀ : Fin m := ⟨0, hm⟩
  obtain ⟨U, hUa, hUc, hU2, hU0, hUX, hUI⟩ :=
    exists_diagonal_lift_of_finite_driver_solution n m a₀ B hB ℱ hBa hind b σ Lb Lσ Cb Cσ
      hbL hσL hb hσ X I hXa hXc hX2 hXI hrecX
  obtain ⟨V, hVa, hVc, hV2, hV0, hVY, hVI⟩ :=
    exists_diagonal_lift_of_finite_driver_solution n m a₀ B hB ℱ hBa hind b σ Lb Lσ Cb Cσ
      hbL hσL hb hσ Y J hYa hYc hY2 hYI hrecY
  have hUV0 : U 0 =ᵐ[P] V 0 := by
    filter_upwards [hU0, hV0, h0] with ω hu hv hxy
    exact hu.trans ((congrArg (liftInitial a₀) hxy).trans hv.symm)
  have hUV := bounded_lipschitz_vector_global_pathwise_unique (n * m)
    (fun k => B (finProdFinEquiv.symm k).2)
    (fun k => (hB (finProdFinEquiv.symm k).2).toIsPreBrownianReal) ℱ
    (fun k => hBa (finProdFinEquiv.symm k).2) (fun k => hind (finProdFinEquiv.symm k).2)
    (liftDrift a₀ b) (liftDiffusion σ) (Lb * m) (Lσ * m) Cb Cσ
    (lipschitzWith_liftDrift a₀ b Lb hbL) (lipschitzWith_liftDiffusion σ Lσ hσL)
    (norm_liftDrift_le a₀ b Cb hb) (norm_liftDiffusion_le σ Cσ hσ)
    U V hUa hVa hUc hVc hU2 hV2 hUI hVI hUV0
  filter_upwards [hUX, hVY, hUV] with ω hx hy huv t
  exact (hx t).symm.trans ((congrArg (liftSum n m) (huv t)).trans (hy t))

/-- Bounded globally Lipschitz finite-driver existence with same-driver
pathwise uniqueness. Every stochastic term retains its own actual integral
class; no existence or uniqueness premise is supplied by the caller. -/
theorem exists_bounded_lipschitz_finite_driver_sde_with_pathwise_uniqueness
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (hm : 0 < m) (B : Fin m → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ)
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ) (Lb Lσ Cb Cσ : ℝ≥0)
    (hbL : ∀ i, LipschitzWith Lb (fun x => b x i))
    (hσL : ∀ i a, LipschitzWith Lσ (fun x => σ x i a))
    (hb : ∀ x i, ‖b x i‖ ≤ (Cb : ℝ)) (hσ : ∀ x i a, ‖σ x i a‖ ≤ (Cσ : ℝ))
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ2 : ∀ i, MemLp (fun ω => ξ ω i) 2 P) :
    ∃ X : ℝ≥0 → Ω → Fin n → ℝ,
    ∃ I : Fin n → Fin m → ℝ≥0 → Ω → ℝ,
      (StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ i t, MemLp (fun ω => X t ω i) 2 P) ∧ (X 0 =ᵐ[P] ξ) ∧
      (∀ i a, StronglyAdapted ℱ (I i a) ∧ Martingale (I i a) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I i a t ω)) ∧
        (∀ t, MemLp (I i a t) 2 P) ∧
        ∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => σ (X t ω) i a) S ∧
          I i a S =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H) ∧
      (∀ᵐ ω ∂P, ∀ S i, X S ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (S : ℝ), b (X r.toNNReal ω) i) + ∑ a : Fin m, I i a S ω)) ∧
      ∀ (Y : ℝ≥0 → Ω → Fin n → ℝ) (J : Fin n → Fin m → ℝ≥0 → Ω → ℝ),
        StronglyAdapted ℱ Y → (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) →
        (∀ i t, MemLp (fun ω => Y t ω i) 2 P) → (Y 0 =ᵐ[P] ξ) →
        (∀ i a S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => σ (Y t ω) i a) S ∧
          J i a S =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H) →
        (∀ᵐ ω ∂P, ∀ S i, Y S ω i = Y 0 ω i +
          (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω) i) + ∑ a : Fin m, J i a S ω) →
        ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  obtain ⟨X, I, hXa, hXc, hX2, hX0, hI, hrec⟩ :=
    exists_bounded_lipschitz_finite_driver_sde n m hm B hB ℱ hBa hind b σ Lb Lσ
      hbL hσL Cb Cσ hb hσ ξ hξa hξ2
  refine ⟨X, I, ⟨hXa, hXc, hX2, hX0, hI, hrec⟩, ?_⟩
  intro Y J hYa hYc hY2 hY0 hYI hrecY
  have hrecX : ∀ᵐ ω ∂P, ∀ S i, X S ω i = X 0 ω i +
      (∫ r in Ioc (0 : ℝ) (S : ℝ), b (X r.toNNReal ω) i) + ∑ a : Fin m, I i a S ω := by
    filter_upwards [hrec, hX0] with ω hr h₀ S i
    rw [hr S i, congrFun h₀ i]
  exact bounded_lipschitz_finite_driver_pathwise_unique n m hm B hB ℱ hBa hind b σ
    Lb Lσ Cb Cσ hbL hσL hb hσ X Y I J hXa hYa hXc hYc hX2 hY2
    (fun i a S => (hI i a).2.2.2.2 S) hYI hrecX hrecY (hX0.trans hY0.symm)

end MatrixBougerol.FiniteDriverSDEUniqueness
