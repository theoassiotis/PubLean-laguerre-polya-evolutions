module

public import MatrixBougerol.GammaProjection
public import MatrixBougerol.ScalarRotationExponential
public import MatrixBougerol.CharacteristicIncrementLaw

/-!
# Actual spectral martingales and increment laws of Gamma projections

The exponential martingales are proved by the actual scalar Itô theorem.
Their variance is the sum of squares of the projection coefficients. Neither
spectral martingales nor Gaussian laws are construction inputs.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open MatrixBougerol.GammaProjection MatrixBougerol.FiniteLinearItoAssembly
open MatrixBougerol.ScalarRotationExponential MatrixBougerol.CharacteristicIncrementLaw

namespace MatrixBougerol.GammaSpectralMartingales

variable {n Ω : Type*} [Fintype n] [DecidableEq n]

/-- The Euclidean variance rate of a real projection, including degenerate projections. -/
noncomputable def projectionVariance (θ : n × n × Bool → ℝ) : ℝ≥0 :=
  ⟨∑ u, (θ u) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

omit [DecidableEq n] in
lemma projectionVariance_eq_toNNReal (θ : n × n × Bool → ℝ) :
    projectionVariance θ = (∑ u, (θ u) ^ 2).toNNReal := by
  apply NNReal.eq
  exact (Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm

omit [DecidableEq n] in
lemma projectionVariance_scale (θ : n × n × Bool → ℝ) (z : ℝ) :
    (projectionVariance (fun u => z * θ u) : ℝ) = z ^ 2 * (projectionVariance θ : ℝ) := by
  change (∑ u, (z * θ u) ^ 2) = z ^ 2 * ∑ u, (θ u) ^ 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

section Source

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))

/-- Scaling the actual projection coefficients scales the actual process exactly. -/
lemma gammaProjection_scale (θ : n × n × Bool → ℝ) (z : ℝ) :
    gammaProjection hB ℱ hBa hind X hXa hXc (fun u => z * θ u) =
      fun t ω => z * gammaProjection hB ℱ hBa hind X hXa hXc θ t ω := by
  funext t ω
  simp only [gammaProjection, finiteLinearProcess, Finset.mul_sum, mul_assoc]

lemma gammaProjection_increment_eq_sum (θ : n × n × Bool → ℝ) (s t : ℝ≥0) :
    (fun ω => gammaProjection hB ℱ hBa hind X hXa hXc θ t ω -
      gammaProjection hB ℱ hBa hind X hXa hXc θ s ω) =
    fun ω => ∑ u, θ u *
      (MatrixBougerol.GammaProcess.gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω -
       MatrixBougerol.GammaProcess.gammaCoordinate hB ℱ hBa hind X hXa hXc u s ω) := by
  funext ω
  simp only [gammaProjection, finiteLinearProcess, mul_sub, Finset.sum_sub_distrib]

include hcross hjoint

/-- All real spectral frequencies yield true cosine and sine martingales of
the actual Gamma projection. Every Itô and energy premise is produced internally. -/
theorem gammaProjection_trig_martingales (θ : n × n × Bool → ℝ) (z : ℝ) :
    Martingale (fun (t : ℝ≥0) ω =>
      Real.exp (z ^ 2 * (projectionVariance θ : ℝ) * (t : ℝ) / 2) *
        Real.cos (z * gammaProjection hB ℱ hBa hind X hXa hXc θ t ω)) ℱ P ∧
    Martingale (fun (t : ℝ≥0) ω =>
      Real.exp (z ^ 2 * (projectionVariance θ : ℝ) * (t : ℝ) / 2) *
        Real.sin (z * gammaProjection hB ℱ hBa hind X hXa hXc θ t ω)) ℱ P := by
  let η := fun u => z * θ u
  let C : ℝ≥0 := ⟨∑ u, |η u|, Finset.sum_nonneg fun _ _ => abs_nonneg _⟩
  have hUa := (gammaProjection_spec hB ℱ hBa hind X hXa hXc η).1
  have hUc := (gammaProjection_spec hB ℱ hBa hind X hXa hXc η).2.2.1
  have hKb a : ∀ᵐ ω ∂P, ∀ t, ‖projectedCoefficient η X a t ω‖ ≤ (C : ℝ) :=
    Filter.Eventually.of_forall fun ω t => projectedCoefficient_bound η X a t ω
  have hUI T : (fun ω => gammaProjection hB ℱ hBa hind X hXa hXc η T ω -
      gammaProjection hB ℱ hBa hind X hXa hXc η 0 ω) =ᵐ[P] fun ω =>
      ∑ a, LaguerreGeneral.Internal.continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (projectedCoefficient η X a) (projectedCoefficient_adapted ℱ η X hXa a)
        (projectedCoefficient_continuous η X hXc a) T ω :=
    (gammaProjection_canonical_residual hB ℱ hBa hind X hXa hXc η).mono fun _ h => h T
  have hGram : ∀ᵐ ω ∂P, ∀ t,
      ∑ a, (projectedCoefficient η X a t ω) ^ 2 = (projectionVariance η : ℝ) :=
    Filter.Eventually.of_forall fun ω t => projectedCoefficient_energy η X t ω
  have h := cos_sin_exponential_martingales B hB ℱ hBa hind hcross hjoint
    (gammaProjection hB ℱ hBa hind X hXa hXc η) hUa hUc
    (projectedCoefficient η X) (projectedCoefficient_adapted ℱ η X hXa)
    (projectedCoefficient_continuous η X hXc) (fun _ => C) hKb hUI
    (gammaProjection_zero_time hB ℱ hBa hind X hXa hXc η)
    (projectionVariance η : ℝ) (projectionVariance η).coe_nonneg hGram
  have hf (g : ℝ → ℝ) :
      (fun (t : ℝ≥0) ω => Real.exp ((projectionVariance η : ℝ) / 2 * (t : ℝ)) *
        g (gammaProjection hB ℱ hBa hind X hXa hXc η t ω)) =
      (fun (t : ℝ≥0) ω => Real.exp (z ^ 2 * (projectionVariance θ : ℝ) * (t : ℝ) / 2) *
        g (z * gammaProjection hB ℱ hBa hind X hXa hXc θ t ω)) := by
    funext t ω
    rw [gammaProjection_scale hB ℱ hBa hind X hXa hXc θ z, projectionVariance_scale θ z]
    congr 2
    ring
  exact ⟨by rw [← hf Real.cos]; exact h.1, by rw [← hf Real.sin]; exact h.2.1⟩

/-- A centered Gaussian increment law and independence from the full specified
past, derived from the actual Itô-produced spectral martingales. -/
theorem gammaProjection_increment_law_and_indep (θ : n × n × Bool → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => gammaProjection hB ℱ hBa hind X hXa hXc θ t ω -
      gammaProjection hB ℱ hBa hind X hXa hXc θ s ω)
      (gaussianReal 0 (projectionVariance θ * (t-s))) P ∧
    Indep (MeasurableSpace.comap (fun ω => gammaProjection hB ℱ hBa hind X hXa hXc θ t ω -
      gammaProjection hB ℱ hBa hind X hXa hXc θ s ω) inferInstance) (ℱ s) P :=
  gaussianLaw_and_indep_of_trig_martingales ℱ _
    (gammaProjection_spec hB ℱ hBa hind X hXa hXc θ).1 (projectionVariance θ)
    (fun z => (gammaProjection_trig_martingales hB ℱ hBa hind hcross hjoint X hXa hXc θ z).1)
    (fun z => (gammaProjection_trig_martingales hB ℱ hBa hind hcross hjoint X hXa hXc θ z).2) hst

/-- The actual restricted-event projection law, including null past events,
ready for the finite-measure Cramér–Wold bridge. -/
theorem gammaProjection_map_restrict_increment (θ : n × n × Bool → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (fun ω => gammaProjection hB ℱ hBa hind X hXa hXc θ t ω -
      gammaProjection hB ℱ hBa hind X hXa hXc θ s ω) =
      P A • gaussianReal 0 (projectionVariance θ * (t-s)) :=
  map_restrict_increment_of_trig_martingales ℱ _
    (gammaProjection_spec hB ℱ hBa hind X hXa hXc θ).1 (projectionVariance θ)
    (fun z => (gammaProjection_trig_martingales hB ℱ hBa hind hcross hjoint X hXa hXc θ z).1)
    (fun z => (gammaProjection_trig_martingales hB ℱ hBa hind hcross hjoint X hXa hXc θ z).2) hst A hA

/-- Restricted law in exactly the finite-coordinate Cramér–Wold form: the
variance is elapsed time times the sum of squared projection coefficients. -/
theorem gammaCoordinates_map_restrict_projection (θ : n × n × Bool → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (fun ω => ∑ u, θ u *
      (MatrixBougerol.GammaProcess.gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω -
       MatrixBougerol.GammaProcess.gammaCoordinate hB ℱ hBa hind X hXa hXc u s ω)) =
      P A • gaussianReal 0 ((t-s) * (∑ u, (θ u) ^ 2).toNNReal) := by
  have h := gammaProjection_map_restrict_increment hB ℱ hBa hind hcross hjoint X hXa hXc θ hst A hA
  have hv : projectionVariance θ * (t-s) = (t-s) * (∑ u, (θ u) ^ 2).toNNReal := by
    rw [projectionVariance_eq_toNNReal]
    exact mul_comm _ _
  rw [gammaProjection_increment_eq_sum, hv] at h
  exact h

end Source

end MatrixBougerol.GammaSpectralMartingales
