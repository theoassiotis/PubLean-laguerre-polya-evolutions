module

public import MatrixBougerol.GeneralSDEInitialStability
public import MatrixBougerol.GeneralL2PicardSDE
public import MatrixBougerol.GeneralLocalSDEUniqueness

/-! Initial-state mean-square stability for all actual continuous adapted
globally Lipschitz SDE solutions. The L² class and coefficient growth inputs
are produced internally; they are not source hypotheses. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.GeneralL2SDEUniqueness MatrixBougerol.L2PicardMomentProfile

namespace MatrixBougerol.GeneralSDEInitialStability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
  (hind : ∀ a s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ a c, a ≠ c → ∀ s t, s ≤ t →
    IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B c t ω - B c s ω) P)
  (hjoint : ∀ a c, a ≠ c → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
    (fun ω => (B a t ω - B a s ω, B c t ω - B c s ω)) inferInstance) (ℱ s) P)
  (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
  (Lb Lσ : ℝ≥0) (hb : ∀ i, LipschitzWith Lb (fun z => b z i))
  (hσ : ∀ i a, LipschitzWith Lσ (fun z => σ z i a))

include hcross hjoint hb

/-- Every actual deterministic-start continuous adapted solution is in the
finite-prefix L² class, by comparison with the produced global L² solution.
No coefficient growth bound or state moment premise is supplied. -/
theorem globally_lipschitz_solution_uniformL2
    (x₀ : Fin n → ℝ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXeq : ∀ i T, (fun ω => X T ω i) =ᵐ[P] fun ω => x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (X t ω) i a)
        (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (hσ i a).continuous.comp hc) T ω) :
    (∀ t, MemLp (X t) 2 P) ∧
      ∀ T, ∃ A : ℝ≥0, ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ (A : ℝ) := by
  let Cb : ℝ≥0 := ‖b 0‖₊ + Lb
  let Cσ : ℝ≥0 := ‖σ 0‖₊ + Lσ
  have hbg z i : ‖b z i‖ ≤ (Cb : ℝ) * (1+‖z‖) := by
    apply (lipschitz_linearGrowth_bound n (fun z => b z i) Lb (hb i) z).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change ‖b 0 i‖ + (Lb : ℝ) ≤ ‖b 0‖ + (Lb : ℝ)
    linarith only [norm_le_pi_norm (b 0) i]
  have hσg z i a : ‖σ z i a‖ ≤ (Cσ : ℝ) * (1+‖z‖) := by
    apply (lipschitz_linearGrowth_bound n (fun z => σ z i a) Lσ (hσ i a) z).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change ‖σ 0 i a‖ + (Lσ : ℝ) ≤ ‖σ 0‖ + (Lσ : ℝ)
    linarith only [(norm_le_pi_norm (σ 0 i) a).trans (norm_le_pi_norm (σ 0) i)]
  obtain ⟨Z,hZa,hZc,J,hZ2,hZ0,hZcap,_hJ,hZI⟩ :=
    GeneralL2PicardSDE.exists_general_sde n m B hB ℱ hBa hind b σ Lb Lσ Cb Cσ
      hb hσ hbg hσg (fun _ => x₀) stronglyMeasurable_const (memLp_const _)
  have hZeq i T : (fun ω => Z T ω i) =ᵐ[P] fun ω => x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Z r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (Z t ω) i a)
        (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hZa t))
        (hZc.mono fun _ hc => (hσ i a).continuous.comp hc) T ω := by
    filter_upwards [hZI,hZ0] with ω hz h0
    have he := hz T i
    have hi : Z 0 ω i = x₀ i := congrFun h0 i
    linarith only [he,hi]
  have he := GeneralLocalSDEUniqueness.globally_lipschitz_pathwise_unique n m B hB ℱ hBa hind
    hcross hjoint b σ Lb Lσ hb hσ (fun _ => x₀) X Z hXa hZa hXc hZc hXeq hZeq
  constructor
  · intro t
    exact (hZ2 t).ae_eq (he.mono fun _ h => (h t).symm)
  · intro T
    obtain ⟨A,hA,hcap⟩ := hZcap T
    refine ⟨⟨A,hA⟩, fun t ht => ?_⟩
    change (∫ ω, ‖X t ω‖^2 ∂P) ≤ A
    calc
      _ = ∫ ω, ‖Z t ω‖^2 ∂P := integral_congr_ae (he.mono fun _ h => congrArg (fun z => ‖z‖^2) (h t))
      _ ≤ A := hcap t ht

/-- Actual continuous adapted solutions on the same Brownian model are
mean-square stable in different deterministic initial states. All state
L² and finite-prefix bounds are produced internally, with no such premises. -/
theorem globally_lipschitz_initial_stability
    (x₀ y₀ : Fin n → ℝ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hXeq : ∀ i T, (fun ω => X T ω i) =ᵐ[P] fun ω => x₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (X t ω) i a)
        (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (hσ i a).continuous.comp hc) T ω)
    (hYeq : ∀ i T, (fun ω => Y T ω i) =ᵐ[P] fun ω => y₀ i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (Y r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => σ (Y t ω) i a)
        (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hYa t))
        (hYc.mono fun _ hc => (hσ i a).continuous.comp hc) T ω) :
    ∀ T t : ℝ≥0, t ≤ T → (∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P) ≤
      4 * n * ‖x₀-y₀‖ ^ 2 * Real.exp (finiteDriverPicardRate n m 0 0 Lb Lσ T * t) := by
  obtain ⟨hX2,hXcap⟩ := globally_lipschitz_solution_uniformL2 n m B hB ℱ hBa hind hcross hjoint
    b σ Lb Lσ hb hσ x₀ X hXa hXc hXeq
  obtain ⟨hY2,hYcap⟩ := globally_lipschitz_solution_uniformL2 n m B hB ℱ hBa hind hcross hjoint
    b σ Lb Lσ hb hσ y₀ Y hYa hYc hYeq
  exact globally_lipschitz_initial_stability_in_uniformL2 n m B hB ℱ hBa hind b σ Lb Lσ hb hσ
    x₀ y₀ X Y hXa hYa hXc hYc hX2 hY2 hXcap hYcap hXeq hYeq

end MatrixBougerol.GeneralSDEInitialStability
