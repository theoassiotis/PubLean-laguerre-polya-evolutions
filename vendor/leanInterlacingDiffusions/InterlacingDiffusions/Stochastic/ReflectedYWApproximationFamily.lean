module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeLipschitzPrefix
public import InterlacingDiffusions.Stochastic.ApproximateYWPrefixCauchy
public import InterlacingDiffusions.Stochastic.ReflectedYWExistenceApproximation
import Mathlib.Tactic

/-! Actual bounded Lipschitz reflected approximation families for a general
YW coefficient on a compact state interval. Every path and Brownian integral
is constructed; uniform finite-prefix L¹ Cauchy is a proved output. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Meaning-carrying actual approximation witnesses. The Cauchy field is an
output of the constructor below, never a hypothesis of that constructor. -/
structure ReflectedYWApproximationFamily {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (R T : ℝ≥0) (ξ : Ω → ℝ) (l u : Ω → C(ℝ≥0, ℝ)) where
  noiseCap : ℝ≥0
  coefficient : ℕ → ℝ → ℝ
  lip : ℕ → ℝ≥0
  error : ℕ → ℝ≥0
  error_tendsto : Tendsto (fun i => (error i : ℝ)) atTop (𝓝 0)
  coefficient_lipschitz : ∀ i, LipschitzWith (lip i) (coefficient i)
  coefficient_bound : ∀ i x, ‖coefficient i x‖ ≤ (noiseCap : ℝ)
  coefficient_error : ∀ i, ∀ x ∈ Icc (-(R : ℝ)) (R : ℝ),
    ‖coefficient i x - σ x‖ ≤ (error i : ℝ)
  data : ℕ → Ω → Reflection.GlobalData
  integral : ℕ → ℝ≥0 → Ω → ℝ
  walls : ∀ i ω, (data i ω).lower = Reflection.stoppedContinuous (l ω) T ∧
    (data i ω).upper = Reflection.stoppedContinuous (u ω) T
  path_adapted : ∀ i, StronglyAdapted ℱ (additiveReflectedPath (data i))
  net_adapted : ∀ i, StronglyAdapted ℱ (fun t ω =>
    additiveReflectedLower (data i) ω t - additiveReflectedUpper (data i) ω t)
  initial : ∀ i ω, additiveReflectedPath (data i) 0 ω = ξ ω
  path_bound : ∀ i ω t, ‖additiveReflectedPath (data i) t ω‖ ≤ (R : ℝ)
  integral_adapted : ∀ i, StronglyAdapted ℱ (integral i)
  integral_martingale : ∀ i, Martingale (integral i) ℱ P
  integral_continuous : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => integral i t ω)
  integral_memLp : ∀ i t, MemLp (integral i t) 2 P
  equation : ∀ i, ∀ᵐ ω ∂P, ∀ t, t ≤ T → additiveReflectedPath (data i) t ω = ξ ω +
    (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath (data i) r.toNNReal ω)) +
      integral i t ω + additiveReflectedLower (data i) ω t - additiveReflectedUpper (data i) ω t
  terminal : ∀ i t, t ≤ T → ∃ H : predictableL2Closure ℱ P,
    (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun s ω => coefficient i (additiveReflectedPath (data i) s ω)) t ∧
        integral i t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H
  uniform_l1_cauchy : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
    ∀ t : ℝ≥0, t ≤ T →
      (∫ ω, |additiveReflectedPath (data i) t ω - additiveReflectedPath (data j) t ω| ∂P) < δ


/-- Construct actual Lipschitz reflected approximants and prove their
uniform finite-prefix L¹ Cauchy property for a general YW coefficient. -/
theorem exists_reflected_yw_approximation_family {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (Lb Cb R : ℝ≥0)
    (hbL : LipschitzWith Lb b) (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ))
    (hσ : ContinuousOn σ (Icc (-(R : ℝ)) (R : ℝ)))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (c : ℝ≥0)
    (hnoise : ∀ x ∈ Icc (-(R : ℝ)) (R : ℝ), ∀ y ∈ Icc (-(R : ℝ)) (R : ℝ),
      x ≠ y → (σ x - σ y)^2 ≤ (c : ℝ) * ρ |x-y|)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (T : ℝ≥0) (hsep : ∀ ω t, t ≤ T → l ω t < u ω t)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (hwallBound : ∀ ω t, t ≤ T → ‖l ω t‖ + ‖u ω t‖ ≤ (R : ℝ)) :
    Nonempty (ReflectedYWApproximationFamily P B hB ℱ hBa hind σ b R T ξ l u) := by
  obtain ⟨Cσ, σa, La, hLa, hσa, happ⟩ :=
    Analysis.exists_bounded_lipschitz_approximation_sequence_Icc σ (-(R : ℝ)) (R : ℝ)
      (by linarith [R.coe_nonneg]) hσ
  let ε : ℕ → ℝ≥0 := fun i => ⟨1 / (i + 1 : ℝ), by positivity⟩
  have hε : Tendsto (fun i => (ε i : ℝ)) atTop (𝓝 0) :=
    Analysis.coefficientApproximationScale_tendsto
  have hξ2 := memLp_initial_of_deterministic_wall_bound (P := P) ℱ ξ hξa l u R hinitL hinitU
    (fun ω => hwallBound ω 0 bot_le)
  choose D I hwall hXa hnet hinit hIa hIm hIc hI2 hrec hraw using fun i =>
    exists_bounded_lipschitz_reflected_on_arbitrary_prefix hB ℱ hBa hind hnull b (σa i)
      Lb (La i) Cb Cσ hbL (hLa i) hb (hσa i) ξ hξa hξ2 l u hl hu T hsep hinitL hinitU
      (fun _ => (R : ℝ)) (memLp_const (R : ℝ)) hwallBound
  have hbound (i : ℕ) : ∀ ω t, ‖additiveReflectedPath (D i) t ω‖ ≤ (R : ℝ) :=
    reflectedPath_bounded_of_stopped_walls (D i) l u T R (hwall i) hwallBound
  have heq (i : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ T → additiveReflectedPath (D i) t ω -
      additiveReflectedPath (D i) 0 ω -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath (D i) r.toNNReal ω)) -
      (additiveReflectedLower (D i) ω t - additiveReflectedUpper (D i) ω t) = I i t ω := by
    filter_upwards [hrec i] with ω hr t ht
    rw [hinit i ω]
    linarith only [hr t ht]
  let E := fun i => reflectedPrefixEquationOfData (hB := hB) b (σa i)
    hbL.continuous (hLa i).continuous Cσ (hσa i) l u T (D i) (hwall i) (hXa i) (hnet i)
      (I i) (hIc i) (heq i) (hraw i)
  let A := fun i => (E i).toPrefixSolution
  have hprefix (i : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ T →
      (A i).path t ω = additiveReflectedPath (D i) t ω :=
    (E i).auxiliaryPath_prefix
  have hAp (i : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖(A i).path t ω‖ ≤ (R : ℝ) := by
    filter_upwards [hprefix i] with ω hp t ht
    rw [hp t ht]
    exact hbound i ω t
  have hAn (i : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖(A i).noise t ω‖ ≤ (Cσ : ℝ) :=
    Eventually.of_forall fun ω t _ht => hσa i _
  have hAD (i : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ T → (A i).path t ω ∈ Icc (-(R : ℝ)) (R : ℝ) := by
    filter_upwards [hAp i] with ω hp t ht
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hp t ht)
  have hA0 (i j : ℕ) : (A i).path 0 =ᵐ[P] (A j).path 0 := by
    filter_upwards [(E i).auxiliaryPath_zero, (E j).auxiliaryPath_zero] with ω hi hj
    exact hi.trans ((hinit i ω).trans ((hinit j ω).symm.trans hj.symm))
  have hcauchy (δ : ℝ) (hδ : 0 < δ) : ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      ∀ t : ℝ≥0, t ≤ T →
        (∫ ω, |additiveReflectedPath (D i) t ω - additiveReflectedPath (D j) t ω| ∂P) < δ := by
    obtain ⟨N, hN⟩ := approximate_reflected_prefix_uniform_l1_cauchy_of_modulus T σa A hρ c hnoise
      (fun _ => R) (fun _ => Cσ) hAp hAn hAD ε hε happ Lb hbL.lipschitzOnWith hA0 δ hδ
    refine ⟨N, fun i hi j hj t ht => ?_⟩
    have he : (fun ω => |(A i).path t ω - (A j).path t ω|) =ᵐ[P]
        (fun ω => |additiveReflectedPath (D i) t ω - additiveReflectedPath (D j) t ω|) := by
      filter_upwards [hprefix i, hprefix j] with ω hpi hpj
      rw [hpi t ht, hpj t ht]
    rw [← integral_congr_ae he]
    exact hN i hi j hj t ht
  exact ⟨{
    noiseCap := Cσ
    coefficient := σa
    lip := La
    error := ε
    error_tendsto := hε
    coefficient_lipschitz := hLa
    coefficient_bound := hσa
    coefficient_error := happ
    data := D
    integral := I
    walls := hwall
    path_adapted := hXa
    net_adapted := hnet
    initial := hinit
    path_bound := hbound
    integral_adapted := hIa
    integral_martingale := hIm
    integral_continuous := hIc
    integral_memLp := hI2
    equation := hrec
    terminal := hraw
    uniform_l1_cauchy := hcauchy }⟩

end InterlacingDiffusions.Stochastic
