module

public import MatrixBougerol.GammaProcess
public import MatrixBougerol.ContinuousLocalItoLinearity

/-! Actual deterministic real projections of the constructed Gamma integral.
Every projection and coefficient below is the literal finite linear sum;
no replacement process, Brownian law, or exponential martingale is assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.GammaCoefficients MatrixBougerol.GammaProcess
open MatrixBougerol.FiniteLinearItoAssembly MatrixBougerol.ContinuousLocalItoLinearity

namespace MatrixBougerol.GammaProjection

variable {n Ω : Type*} [Fintype n] [DecidableEq n]

/-- Literal Σ_u θ_u γ_u,a(X). -/
noncomputable def projectedCoefficient (θ : n × n × Bool → ℝ)
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (a : Bool × (n × n × Bool)) : ℝ≥0 → Ω → ℝ :=
  finiteLinearProcess θ (fun u => gammaIntegrand X u a)

lemma projectedCoefficient_adapted {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (θ : n × n × Bool → ℝ) (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X)
    (a : Bool × (n × n × Bool)) : StronglyAdapted ℱ (projectedCoefficient θ X a) :=
  finiteLinearProcess_adapted ℱ θ _ (fun u => gammaIntegrand_adapted ℱ X hXa u a)

lemma projectedCoefficient_continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (θ : n × n × Bool → ℝ) (X : ℝ≥0 → Ω → Matrix n n ℂ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (a : Bool × (n × n × Bool)) :
    ∀ᵐ ω ∂P, Continuous (fun t => projectedCoefficient θ X a t ω) :=
  finiteLinearProcess_continuous θ _ (fun u => gammaIntegrand_continuous X hXc u a)

lemma projectedCoefficient_bound (θ : n × n × Bool → ℝ) (X : ℝ≥0 → Ω → Matrix n n ℂ)
    (a : Bool × (n × n × Bool)) (t : ℝ≥0) (ω : Ω) :
    ‖projectedCoefficient θ X a t ω‖ ≤ ∑ u, |θ u| := by
  calc
    _ ≤ ∑ u, ‖θ u * gammaIntegrand X u a t ω‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u _
      simpa only [norm_mul, Real.norm_eq_abs, mul_one] using
        mul_le_mul_of_nonneg_left (gammaIntegrand_bound X u a t ω) (norm_nonneg (θ u))

/-- The full projected variance is the Euclidean square length of θ. -/
lemma projectedCoefficient_energy (θ : n × n × Bool → ℝ) (X : ℝ≥0 → Ω → Matrix n n ℂ)
    (t : ℝ≥0) (ω : Ω) :
    ∑ a, (projectedCoefficient θ X a t ω) ^ 2 = ∑ u, (θ u) ^ 2 := by
  change ∑ a, (∑ u, θ u * gammaRealCoefficient (X t ω) u a) ^ 2 = _
  calc
    _ = ∑ a, ∑ u, ∑ v, θ u * θ v *
        (gammaRealCoefficient (X t ω) u a * gammaRealCoefficient (X t ω) v a) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = ∑ u, ∑ v, θ u * θ v * (∑ a,
        gammaRealCoefficient (X t ω) u a * gammaRealCoefficient (X t ω) v a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [gammaReal_rowGram]
      simp [mul_ite, pow_two]

section Integral

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (θ : n × n × Bool → ℝ)

/-- Literal Σ_u θ_u Gamma_u, using the original canonical Gamma coordinates. -/
noncomputable def gammaProjection : ℝ≥0 → Ω → ℝ :=
  finiteLinearProcess θ (gammaCoordinate hB ℱ hBa hind X hXa hXc)

lemma gammaProjection_spec :
    StronglyAdapted ℱ (gammaProjection hB ℱ hBa hind X hXa hXc θ) ∧
      Martingale (gammaProjection hB ℱ hBa hind X hXa hXc θ) ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => gammaProjection hB ℱ hBa hind X hXa hXc θ t ω)) ∧
      ∀ t, MemLp (gammaProjection hB ℱ hBa hind X hXa hXc θ t) 2 P :=
  finite_linear_process_properties ℱ θ (gammaCoordinate hB ℱ hBa hind X hXa hXc)
    (fun u => (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).2.1)
    (fun u => (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).2.2.1)
    (fun u => (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).2.2.2)

lemma gammaProjection_zero_time : gammaProjection hB ℱ hBa hind X hXa hXc θ 0 =ᵐ[P] 0 := by
  filter_upwards [ae_all_iff.mpr (gammaCoordinate_zero_time hB ℱ hBa hind X hXa hXc)] with ω hω
  simp only [gammaProjection, finiteLinearProcess, hω, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

/-- Actual finite-linearity and sum interchange give the projection's canonical
zero-drift SDE on one almost-sure event for every time. -/
theorem gammaProjection_canonical_residual :
    ∀ᵐ ω ∂P, ∀ T,
      gammaProjection hB ℱ hBa hind X hXa hXc θ T ω -
        gammaProjection hB ℱ hBa hind X hXa hXc θ 0 ω =
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a) (projectedCoefficient θ X a)
        (projectedCoefficient_adapted ℱ θ X hXa a) (projectedCoefficient_continuous θ X hXc a) T ω := by
  have hlin a := continuousLocalIto_finite_linear (hB a) ℱ (hBa a) (hind a) θ
    (fun u => gammaIntegrand X u a)
    (fun u => gammaIntegrand_adapted ℱ X hXa u a)
    (fun u => gammaIntegrand_continuous X hXc u a)
  filter_upwards [gammaProjection_zero_time hB ℱ hBa hind X hXa hXc θ,
    ae_all_iff.mpr hlin] with ω hz hω
  intro T
  rw [hz, Pi.zero_apply, sub_zero]
  simp only [gammaProjection, finiteLinearProcess, gammaCoordinate, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact (hω a T).symm

end Integral

end MatrixBougerol.GammaProjection
