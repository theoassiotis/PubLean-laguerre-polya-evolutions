module

public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.ScalarAdapter
public import InterlacingDiffusions.Analysis.ScalarDiffusionStopped
public import MatrixBougerol.ContinuousLocalItoLocality

/-! A scalar bounded Lipschitz producer using the actual pinned Picard solution. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

structure GlobalScalarSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (σ : ℝ → ℝ) (hσc : Continuous σ) (x : ℝ) where
  path : ℝ≥0 → Ω → ℝ
  adapted : StronglyAdapted ℱ path
  continuous_path : ∀ ω, Continuous (fun t => path t ω)
  initial : ∀ ω, path 0 ω = x
  equation : ∀ᵐ ω ∂P, ∀ t, path t ω = x +
    continuousLocalIto hB ℱ hBa hind (fun s ω => σ (path s ω))
      (fun t => hσc.comp_stronglyMeasurable (adapted t))
      (Eventually.of_forall fun ω => hσc.comp (continuous_path ω)) t ω

theorem exists_global_scalar_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (σ : ℝ → ℝ) (L C : ℝ≥0) (hσL : LipschitzWith L σ)
    (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ)) (x : ℝ) :
    Nonempty (GlobalScalarSolution P B hB ℱ hBa hind σ hσL.continuous x) := by
  let σV := fun z : Fin 1 → ℝ => fun _ _ : Fin 1 => σ (z 0)
  have heval : LipschitzWith 1 (fun z : Fin 1 → ℝ => z 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [dist_eq_norm, Pi.sub_apply, NNReal.coe_one, one_mul] using norm_le_pi_norm (z-w) 0
  have hσVL : ∀ i j, LipschitzWith L (fun z => σV z i j) := fun _ _ => by
    simpa only [σV, Function.comp_def, mul_one] using hσL.comp heval
  have hvσ : ∀ z i j, ‖σV z i j‖ ≤ (C : ℝ)*(1+‖z‖) := by
    intro z i j
    exact (hσb _).trans (by nlinarith [norm_nonneg z, C.coe_nonneg])
  obtain ⟨X, hXa, hXc, J, hX2, hX0, hcap, hJ, he⟩ :=
    MatrixBougerol.GeneralL2PicardSDE.exists_general_sde 1 1
      (fun _ => B) (fun _ => hB) ℱ (fun _ => hBa) (fun _ => hind)
      (fun _ _ => 0) σV 0 L 0 C (fun _ => by simp) hσVL
      (fun _ _ => by simp) hvσ (fun _ _ => x) stronglyMeasurable_const (memLp_const _)
  let Z := fun t ω => X t ω 0
  have hZa : StronglyAdapted ℱ Z := fun t => (continuous_apply 0).comp_stronglyMeasurable (hXa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    hXc.mono fun _ hc => (continuous_apply 0).comp hc
  have hZ0 : Z 0 =ᵐ[P] fun _ => x := hX0.mono fun _ h => congrFun h 0
  obtain ⟨z, hza, hz0, hzZ⟩ := exists_continuous_adapted_initial_repair ℱ hnull
    (fun _ => x) stronglyMeasurable_const Z hZa hZc hZ0
  have hzc : ∀ᵐ ω ∂P, Continuous (fun t => z ω t) := Eventually.of_forall fun ω => (z ω).continuous
  have hl := MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_indistinguishable
    hB ℱ hBa hind (fun t ω => σ (Z t ω)) (fun t ω => σ (z ω t))
    (fun t => hσL.continuous.comp_stronglyMeasurable (hZa t))
    (fun t => hσL.continuous.comp_stronglyMeasurable (hza t))
    (hZc.mono fun _ hc => hσL.continuous.comp hc)
    (hzc.mono fun _ hc => hσL.continuous.comp hc)
    (hzZ.mono fun _ h t => congrArg σ (h t).symm)
  refine ⟨⟨(fun t ω => z ω t), hza, (fun ω => (z ω).continuous), hz0, ?_⟩⟩
  filter_upwards [he, hZ0, hzZ, hl] with ω he h0 hz hl t
  have ht := he t 0
  simp only [Fin.sum_univ_one, integral_zero, sub_zero] at ht
  change Z t ω - Z 0 ω = _ at ht
  rw [h0, hl t] at ht
  rw [hz t]
  linarith only [ht]


theorem GlobalScalarSolution.toCompact {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
    {σ : ℝ → ℝ} {hσc : Continuous σ} {x : ℝ}
    (Z : GlobalScalarSolution P B hB ℱ hBa hind σ hσc x)
    (C : ℝ≥0) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ)) (l u : ℝ) (T : ℝ≥0) :
    ∃ S : ScalarCompactStoppedSDE P B hB ℱ hBa hind σ (fun _ => 0) l u x T,
      S.path = Z.path := by
  let K := fun t ω => σ (Z.path t ω)
  have hKa : StronglyAdapted ℱ K := fun t => hσc.comp_stronglyMeasurable (Z.adapted t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    Eventually.of_forall fun ω => hσc.comp (Z.continuous_path ω)
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ) := Eventually.of_forall fun ω t => hσb _
  obtain ⟨J, hJa, hJm, hJc, hJ2, hJH⟩ :=
    exists_global_bounded_ito_terminal hB ℱ hBa hind K hKa hKc C hKb
  have hcan := continuousLocalIto_bounded_prefix_terminal_agreement (hB := hB)
    K hKa hKc C hKb J hJc T (fun t _ => hJH t)
  refine ⟨{
    path := Z.path
    integral := J
    adapted := Z.adapted
    continuous_path := Z.continuous_path
    initial := Z.initial
    integral_adapted := hJa
    integral_martingale := hJm
    integral_continuous := hJc
    integral_memLp := hJ2
    integral_terminal := fun t _ => hJH t
    equation := ?_ }, rfl⟩
  filter_upwards [Z.equation, hcan] with ω he hc t ht
  rw [he t, integral_zero, add_zero]
  rw [hc t (ht.trans (boundedClosedExitTime_le _ T ω))]

 theorem global_scalar_path_identDistrib
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} {C : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (hC : IsBrownianReal C Q)
    (ℱ : Filtration ℝ≥0 mΩ) (𝒢 : Filtration ℝ≥0 mΩ')
    (hBa : StronglyAdapted ℱ B) (hCa : StronglyAdapted 𝒢 C)
    (hindB : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hindC : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C t ω-C s ω) inferInstance) (𝒢 s) Q)
    (σ : ℝ → ℝ) (L D : ℝ≥0) (hσL : LipschitzWith L σ)
    (hσb : ∀ z, ‖σ z‖ ≤ (D : ℝ)) (x : ℝ)
    (X : GlobalScalarSolution P B hB ℱ hBa hindB σ hσL.continuous x)
    (Y : GlobalScalarSolution Q C hC 𝒢 hCa hindC σ hσL.continuous x) :
    IdentDistrib (fun ω t => X.path t ω) (fun ω t => Y.path t ω) P Q := by
  have h := global_scalar_joint_identDistrib hB hC ℱ 𝒢 hBa hCa hindB hindC
    (fun _ => 0) σ 0 L 0 D (by simp) hσL (fun _ => by simp)
    (fun z => (hσb z).trans (by nlinarith [norm_nonneg z, D.coe_nonneg]))
    x X.path Y.path X.adapted Y.adapted
    (Eventually.of_forall X.continuous_path) (Eventually.of_forall Y.continuous_path)
    (fun T => X.equation.mono fun _ he => by simpa only [integral_zero, add_zero] using he T)
    (fun T => Y.equation.mono fun _ he => by simpa only [integral_zero, add_zero] using he T)
  exact h.comp measurable_fst

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
