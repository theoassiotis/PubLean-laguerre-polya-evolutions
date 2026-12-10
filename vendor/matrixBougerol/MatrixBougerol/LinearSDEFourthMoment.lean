module

public import MatrixBougerol.LinearQuadraticLiftSDE

/-! Produced finite-prefix polynomial moments for actual homogeneous linear
SDE solutions. Quadratic lifting and closed global L² wellposedness are used;
no state moments or convergence hypotheses are supplied. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.LinearQuadraticLift

namespace MatrixBougerol.LinearSDEFourthMoment

noncomputable def reindexLinear {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e.symm j)

lemma reindexLinear_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : ι → ℝ) (j : κ) : reindexLinear e x j = x (e.symm j) := rfl

lemma inverse_reindexLinear {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : ι → ℝ) : reindexLinear e.symm (reindexLinear e x) = x := by
  funext i
  simp only [reindexLinear_apply,Equiv.symm_symm,Equiv.symm_apply_apply]

lemma norm_reindexLinear {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : ι → ℝ) : ‖reindexLinear e x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => norm_le_pi_norm x _
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (reindexLinear e x))).mpr
    intro i
    simpa only [reindexLinear_apply,Equiv.symm_apply_apply] using
      norm_le_pi_norm (reindexLinear e x) (e i)

noncomputable def conjugateLinear {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) : (κ → ℝ) →L[ℝ] (κ → ℝ) :=
  (reindexLinear e).comp (L.comp (reindexLinear e.symm))

lemma conjugateLinear_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) (x : ι → ℝ) :
    conjugateLinear e L (reindexLinear e x) = reindexLinear e (L x) := by
  simp only [conjugateLinear,ContinuousLinearMap.comp_apply,inverse_reindexLinear]

/-- The actual deterministic-start homogeneous linear SDE has its L² state
class and finite-prefix moment caps produced by unrestricted uniqueness. -/
theorem homogeneous_linear_uniformL2
    {ι α Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a c, a ≠ c → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B c t ω-B c s ω) P)
    (hjoint : ∀ a c, a ≠ c → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B a t ω-B a s ω,B c t ω-B c s ω)) inferInstance) (ℱ s) P)
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (S : α → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (x₀ : ι → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hX0 : X 0 =ᵐ[P] fun _ => x₀)
    (hXI : ∀ i T, (fun ω => X T ω i-X 0 ω i-
      ∫ r in Ioc (0:ℝ) (T:ℝ), A (X r.toNNReal ω) i) =ᵐ[P] fun ω =>
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => S a (X t ω) i)
        (linearCoordinate_adapted ℱ (S a) X hXa i) (linearCoordinate_continuous (S a) X hXc i) T ω) :
    (∀ t, MemLp (X t) 2 P) ∧
      ∀ T, ∃ C : ℝ≥0, ∀ t, t ≤ T → (∫ ω, ‖X t ω‖^2 ∂P) ≤ (C:ℝ) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let d : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let AF := conjugateLinear e A
  let SF := fun a => conjugateLinear e (S (d.symm a))
  let F := fun t ω => reindexLinear e (X t ω)
  have hFa : StronglyAdapted ℱ F := fun t => (reindexLinear e).continuous.comp_stronglyMeasurable (hXa t)
  have hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω) := hXc.mono fun _ hx =>
    (reindexLinear e).continuous.comp hx
  have hFI j T : (fun ω => F T ω j-F 0 ω j-∫r in Ioc (0:ℝ) (T:ℝ), AF (F r.toNNReal ω) j) =ᵐ[P]
      (fun ω => ∑a, continuousLocalIto (hB (d.symm a)) ℱ (hBa (d.symm a)) (hind (d.symm a))
        (fun t ω => SF a (F t ω) j)
        (linearCoordinate_adapted ℱ (SF a) F hFa j) (linearCoordinate_continuous (SF a) F hFc j) T ω) := by
    simp_rw [← d.sum_comp]
    simpa only [F,AF,SF,conjugateLinear_reindex,reindexLinear_apply,Equiv.symm_apply_apply] using hXI (e.symm j) T
  have hFabs j T : (fun ω => F T ω j) =ᵐ[P] fun ω => reindexLinear e x₀ j+
      (∫r in Ioc (0:ℝ) (T:ℝ), AF (F r.toNNReal ω) j)+
      ∑a, continuousLocalIto (hB (d.symm a)) ℱ (hBa (d.symm a)) (hind (d.symm a))
        (fun t ω => SF a (F t ω) j)
        (fun t => (diffusion_coordinate_lipschitz SF j a).continuous.comp_stronglyMeasurable (hFa t))
        (hFc.mono fun _ hx => (diffusion_coordinate_lipschitz SF j a).continuous.comp hx) T ω := by
    filter_upwards [hFI j T,hX0] with ω h h0
    have hz : F 0 ω j = reindexLinear e x₀ j := congrArg (fun x => reindexLinear e x j) h0
    linarith only [h,hz]
  obtain ⟨hF2,hFcap⟩ := GeneralSDEInitialStability.globally_lipschitz_solution_uniformL2
    (Fintype.card ι) (Fintype.card α) (fun a => B (d.symm a)) (fun a => hB (d.symm a)) ℱ
    (fun a => hBa (d.symm a)) (fun a => hind (d.symm a))
    (fun a c hac s t hst => hcross _ _ (d.symm.injective.ne hac) s t hst)
    (fun a c hac s t hst => hjoint _ _ (d.symm.injective.ne hac) s t hst)
    (fun x i => AF x i) (fun x i a => SF a x i) ‖AF‖₊ (noiseBound SF)
    (coordinate_lipschitz AF) (diffusion_coordinate_lipschitz SF) (reindexLinear e x₀) F hFa hFc hFabs
  have hX2 t : MemLp (X t) 2 P := by
    have h := (hF2 t).continuousLinearMap_comp (reindexLinear e.symm)
    simpa only [F,Function.comp_def,inverse_reindexLinear] using h
  refine ⟨hX2,fun T => ?_⟩
  obtain ⟨C,hC⟩ := hFcap T
  refine ⟨C,fun t ht => ?_⟩
  simpa only [F,norm_reindexLinear] using hC t ht

/-- Every actual deterministic-start homogeneous linear SDE has all dyadic
polynomial moments, with uniform finite-prefix bounds. No moment hypotheses
are supplied: the quadratic tensor lift is constructed at every induction step. -/
theorem homogeneous_linear_uniform_dyadic_moments (k : ℕ) :
    ∀ {ι α Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (_hcross : ∀ a c, a ≠ c → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B c t ω-B c s ω) P)
    (_hjoint : ∀ a c, a ≠ c → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B a t ω-B a s ω,B c t ω-B c s ω)) inferInstance) (ℱ s) P)
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (S : α → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (x₀ : ι → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (_hX0 : X 0 =ᵐ[P] fun _ => x₀)
    (_hXI : ∀ i T, (fun ω => X T ω i-X 0 ω i-
      ∫ r in Ioc (0:ℝ) (T:ℝ), A (X r.toNNReal ω) i) =ᵐ[P] fun ω =>
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => S a (X t ω) i)
        (linearCoordinate_adapted ℱ (S a) X hXa i) (linearCoordinate_continuous (S a) X hXc i) T ω),
    ∀ T, ∃ C : ℝ≥0, ∀ t, t ≤ T →
      Integrable (fun ω => ‖X t ω‖^(2^(k+1))) P ∧
        (∫ ω, ‖X t ω‖^(2^(k+1)) ∂P) ≤ (C:ℝ) := by
  induction k with
  | zero =>
    intro ι α Ω _ _ _ mΩ P _ B hB ℱ hBa hind hcross hjoint A S x₀ X hXa hXc hX0 hXI T
    obtain ⟨hX2,hcap⟩ := homogeneous_linear_uniformL2 B hB ℱ hBa hind hcross hjoint A S x₀ X
      hXa hXc hX0 hXI
    obtain ⟨C,hC⟩ := hcap T
    refine ⟨C,fun t ht => ?_⟩
    simpa only [Nat.zero_add,pow_one] using ⟨(hX2 t).norm.integrable_sq,hC t ht⟩
  | succ k ih =>
    intro ι α Ω _ _ _ mΩ P _ B hB ℱ hBa hind hcross hjoint A S x₀ X hXa hXc hX0 hXI T
    let Y := fun t ω => quadraticLift (X t ω)
    have hYa : StronglyAdapted ℱ Y := quadraticProcess_adapted ℱ X hXa
    have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := quadraticProcess_continuous X hXc
    have hY0 : Y 0 =ᵐ[P] fun _ => quadraticLift x₀ := hX0.mono fun _ h => congrArg quadraticLift h
    have hYI := quadratic_lift_sde B hB ℱ hBa hind hcross hjoint A S X hXa hXc hXI
    obtain ⟨C,hC⟩ := ih B hB ℱ hBa hind hcross hjoint (liftDrift A S) (liftDiffusion S)
      (quadraticLift x₀) Y hYa hYc hY0 hYI T
    refine ⟨C,fun t ht => ?_⟩
    have he ω : ‖Y t ω‖^(2^(k+1)) = ‖X t ω‖^(2^(k.succ+1)) := by
      change ‖quadraticLift (X t ω)‖^(2^(k+1)) = _
      rw [norm_quadraticLift,← pow_mul]
      congr 1
      simp only [Nat.succ_eq_add_one,pow_succ]
      ring
    refine ⟨(hC t ht).1.congr (Eventually.of_forall he),?_⟩
    calc
      _ = ∫ ω, ‖Y t ω‖^(2^(k+1)) ∂P := integral_congr_ae (Eventually.of_forall fun ω => (he ω).symm)
      _ ≤ _ := (hC t ht).2

end MatrixBougerol.LinearSDEFourthMoment
