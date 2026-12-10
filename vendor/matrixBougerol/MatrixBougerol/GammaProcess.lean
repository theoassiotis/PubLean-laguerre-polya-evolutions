module

public import MatrixBougerol.GammaCoefficients
public import MatrixBougerol.ContinuousPredictableL2
public import MatrixBougerol.FiniteLinearItoAssembly
public import MatrixBougerol.JointSourceMatrices
public import MatrixBougerol.FiniteDriverItoCovariation

/-!
# The actual normalized Gamma integral

Each real coordinate is the literal finite sum of the canonical scalar local
Itô integrals of the paper's normalized coefficients. Their proved global
bound supplies finite-horizon L² and the true martingale property. No Brownian
characterization is inferred here from deterministic coefficient contractions.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.GammaCoefficients MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.FiniteLinearItoAssembly MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.JointSourceMatrices MatrixBougerol.FiniteDriverItoCovariation

namespace MatrixBougerol.GammaProcess

variable {n Ω : Type*} [Fintype n] [DecidableEq n]

/-- The actual continuous adapted real coefficient along the supplied matrix path. -/
noncomputable def gammaIntegrand (X : ℝ≥0 → Ω → Matrix n n ℂ)
    (u : n × n × Bool) (a : Bool × (n × n × Bool)) : ℝ≥0 → Ω → ℝ :=
  fun t ω => gammaRealCoefficient (X t ω) u a

lemma gammaIntegrand_adapted {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X)
    (u : n × n × Bool) (a : Bool × (n × n × Bool)) :
    StronglyAdapted ℱ (gammaIntegrand X u a) :=
  fun t => (continuous_gammaRealCoefficient u a).comp_stronglyMeasurable (hXa t)

lemma gammaIntegrand_continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : ℝ≥0 → Ω → Matrix n n ℂ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (u : n × n × Bool) (a : Bool × (n × n × Bool)) :
    ∀ᵐ ω ∂P, Continuous (fun t => gammaIntegrand X u a t ω) :=
  hXc.mono fun _ hc => (continuous_gammaRealCoefficient u a).comp hc

lemma gammaIntegrand_bound (X : ℝ≥0 → Ω → Matrix n n ℂ)
    (u : n × n × Bool) (a : Bool × (n × n × Bool)) (t : ℝ≥0) (ω : Ω) :
    ‖gammaIntegrand X u a t ω‖ ≤ 1 :=
  norm_gammaRealCoefficient_le_one (X t ω) u a

lemma gammaIntegrand_eq_matrixEntryCoordinate (X : ℝ≥0 → Ω → Matrix n n ℂ)
    (r : Bool) (i j : n) (a : Bool × (n × n × Bool)) :
    gammaIntegrand X (i,j,r) a =
      MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate
        (fun t ω => gammaCoefficient (X t ω) a) r i j := rfl

section Integral

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))

/-- A genuine canonical scalar integral for one real output row and driver. -/
noncomputable def gammaScalarIntegral (u : n × n × Bool) (a : Bool × (n × n × Bool)) :
    ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (hB a) ℱ (hBa a) (hind a) (gammaIntegrand X u a)
    (gammaIntegrand_adapted ℱ X hXa u a) (gammaIntegrand_continuous X hXc u a)

/-- A literal finite sum of actual scalar integrals, without a chosen replacement. -/
noncomputable def gammaCoordinate (u : n × n × Bool) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ a, gammaScalarIntegral hB ℱ hBa hind X hXa hXc u a t ω

/-- The actual complex Gamma matrix, real and imaginary coordinates reconstructed literally. -/
noncomputable def gammaProcess (t : ℝ≥0) (ω : Ω) : Matrix n n ℂ :=
  matrixOfCoordinates (fun u => gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω)

lemma gammaProcess_coordinate (r : Bool) (i j : n) :
    MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate
      (gammaProcess hB ℱ hBa hind X hXa hXc) r i j =
      gammaCoordinate hB ℱ hBa hind X hXa hXc (i,j,r) := by
  cases r <;> rfl

include ℱ hXa hXc in
lemma gammaIntegrand_horizon_memLp (u : n × n × Bool) (a : Bool × (n × n × Bool))
    (T : ℝ≥0) : MemLp (horizonIntegrand (gammaIntegrand X u a) T) 2 (volume.prod P) :=
  horizonIntegrand_memLp_two ℱ _ (gammaIntegrand_adapted ℱ X hXa u a)
    (gammaIntegrand_continuous X hXc u a) 1 T
    (Filter.Eventually.of_forall fun ω t => gammaIntegrand_bound X u a t ω)

/-- Each summand is the actual terminal isometry of its own produced horizon class. -/
theorem gammaScalarIntegral_terminal (u : n × n × Bool) (a : Bool × (n × n × Bool))
    (T : ℝ≥0) : ∃ G : predictableL2Closure ℱ P,
      (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (gammaIntegrand X u a) T ∧
      gammaScalarIntegral hB ℱ hBa hind X hXa hXc u a T =ᵐ[P]
        itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) G := by
  let G := continuousPredictableL2Input ℱ _ (gammaIntegrand_adapted ℱ X hXa u a)
    (gammaIntegrand_continuous X hXc u a) T (gammaIntegrand_horizon_memLp ℱ X hXa hXc u a T)
  exact ⟨G, continuousPredictableL2Input_coeFn ℱ _ _ _ _ _,
    continuousLocalIto_terminal_of_memLp (hB a) ℱ (hBa a) (hind a) _ _ _ T
      (gammaIntegrand_horizon_memLp ℱ X hXa hXc u a T)⟩

/-- Derived true-martingale and finite-time L² properties of each actual summand. -/
theorem gammaScalarIntegral_spec (u : n × n × Bool) (a : Bool × (n × n × Bool)) :
    Martingale (gammaScalarIntegral hB ℱ hBa hind X hXa hXc u a) ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => gammaScalarIntegral hB ℱ hBa hind X hXa hXc u a t ω)) ∧
      ∀ t, MemLp (gammaScalarIntegral hB ℱ hBa hind X hXa hXc u a t) 2 P := by
  refine ⟨continuousLocalIto_martingale_of_memLp (hB a) ℱ (hBa a) (hind a) _ _ _
    (gammaIntegrand_horizon_memLp ℱ X hXa hXc u a),
    (continuousLocalIto_spec (hB a) ℱ (hBa a) (hind a) _ _ _).2.1, ?_⟩
  intro t
  exact continuousLocalIto_memLp_of_memLp (hB a) ℱ (hBa a) (hind a) _ _ _ t
    (gammaIntegrand_horizon_memLp ℱ X hXa hXc u a t)

/-- The actual finite sum retains the true martingale property in the original filtration. -/
theorem gammaCoordinate_spec (u : n × n × Bool) :
    StronglyAdapted ℱ (gammaCoordinate hB ℱ hBa hind X hXa hXc u) ∧
      Martingale (gammaCoordinate hB ℱ hBa hind X hXa hXc u) ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω)) ∧
      ∀ t, MemLp (gammaCoordinate hB ℱ hBa hind X hXa hXc u t) 2 P := by
  have h := finite_linear_process_properties ℱ (fun _ : Bool × (n × n × Bool) => (1 : ℝ))
    (gammaScalarIntegral hB ℱ hBa hind X hXa hXc u)
    (fun a => (gammaScalarIntegral_spec hB ℱ hBa hind X hXa hXc u a).1)
    (fun a => (gammaScalarIntegral_spec hB ℱ hBa hind X hXa hXc u a).2.1)
    (fun a => (gammaScalarIntegral_spec hB ℱ hBa hind X hXa hXc u a).2.2)
  have heq : finiteLinearProcess (fun _ : Bool × (n × n × Bool) => (1 : ℝ))
      (gammaScalarIntegral hB ℱ hBa hind X hXa hXc u) =
      gammaCoordinate hB ℱ hBa hind X hXa hXc u := by
    funext t ω
    simp only [finiteLinearProcess, one_mul, gammaCoordinate]
  rw [heq] at h
  exact h

theorem gammaCoordinate_zero_time (u : n × n × Bool) :
    gammaCoordinate hB ℱ hBa hind X hXa hXc u 0 =ᵐ[P] 0 := by
  have hz a := continuousLocalIto_zero_time (hB a) ℱ (hBa a) (hind a)
    (gammaIntegrand X u a) (gammaIntegrand_adapted ℱ X hXa u a) (gammaIntegrand_continuous X hXc u a)
  filter_upwards [ae_all_iff.mpr hz] with ω hω
  exact Finset.sum_eq_zero fun a _ => hω a

/-- Full matrix adaptation and one-event continuous paths and zero initial value. -/
theorem gammaProcess_spec :
    StronglyAdapted ℱ (gammaProcess hB ℱ hBa hind X hXa hXc) ∧
      ∀ᵐ ω ∂P, Continuous (fun t => gammaProcess hB ℱ hBa hind X hXa hXc t ω) ∧
        gammaProcess hB ℱ hBa hind X hXa hXc 0 ω = 0 := by
  have ha : StronglyAdapted ℱ (fun t ω u => gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval (fun u => ((gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).1 t).measurable)).stronglyMeasurable
  refine ⟨fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (ha t), ?_⟩
  filter_upwards [ae_all_iff.mpr (fun u => (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).2.2.1),
    ae_all_iff.mpr (gammaCoordinate_zero_time hB ℱ hBa hind X hXa hXc)] with ω hc hz
  refine ⟨continuous_matrixOfCoordinates.comp (continuous_pi hc), ?_⟩
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · exact hz (i,j,false)
  · exact hz (i,j,true)

/-- Literal real-row quadratic mesh error, with the deterministic identity covariance. -/
noncomputable def gammaCovariationError (u v : n × n × Bool) (T : ℝ≥0)
    (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    ((gammaCoordinate hB ℱ hBa hind X hXa hXc u (uniformItoTime T k (i + 1)) ω -
       gammaCoordinate hB ℱ hBa hind X hXa hXc u (uniformItoTime T k i) ω) *
     (gammaCoordinate hB ℱ hBa hind X hXa hXc v (uniformItoTime T k (i + 1)) ω -
       gammaCoordinate hB ℱ hBa hind X hXa hXc v (uniformItoTime T k i) ω) -
     (if u = v then (1 : ℝ) else 0) *
       ((uniformItoTime T k (i + 1) : ℝ) - uniformItoTime T k i))

lemma finiteDriverCovariationError_gamma (u v : n × n × Bool) (T : ℝ≥0) (k : ℕ) :
    finiteDriverCovariationError
      (gammaScalarIntegral hB ℱ hBa hind X hXa hXc u)
      (gammaScalarIntegral hB ℱ hBa hind X hXa hXc v)
      (gammaIntegrand X u) (gammaIntegrand X v)
      (uniformItoTime T k) (fun _ _ => 1) (k + 1) =
      gammaCovariationError hB ℱ hBa hind X hXa hXc u v T k := by
  funext ω
  simp only [finiteDriverCovariationError, gammaCovariationError, gammaCoordinate,
    gammaIntegrand, gammaReal_rowGram, one_mul]

/-- Actual compensated Gamma mesh products tend to zero in L¹ and in probability.
The extra hypotheses describe the joint independent Brownian drivers, not
independence of the adapted stochastic-integral outputs. -/
theorem gamma_covariation_limits
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (ℱ s) P)
    (u v : n × n × Bool) (T : ℝ≥0) :
    (∀ k, Integrable (gammaCovariationError hB ℱ hBa hind X hXa hXc u v T k) P) ∧
    Tendsto (fun k => ∫ ω, |gammaCovariationError hB ℱ hBa hind X hXa hXc u v T k ω| ∂P)
      atTop (𝓝 0) ∧
    TendstoInMeasure P (gammaCovariationError hB ℱ hBa hind X hXa hXc u v T)
      atTop (fun _ => 0) := by
  have hb (w : n × n × Bool) (a : Bool × (n × n × Bool)) :
      ∀ᵐ ω ∂P, ∀ t, ‖gammaIntegrand X w a t ω‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    Filter.Eventually.of_forall fun ω t => gammaIntegrand_bound X w a t ω
  have h := bounded_finite_driver_ito_covariation_limits hB ℱ hBa hind hcross hjoint
    (gammaIntegrand X u) (gammaIntegrand X v)
    (gammaIntegrand_adapted ℱ X hXa u) (gammaIntegrand_adapted ℱ X hXa v)
    (gammaIntegrand_continuous X hXc u) (gammaIntegrand_continuous X hXc v)
    (fun _ => 1) (fun _ => 1) (hb u) (hb v)
    (gammaScalarIntegral hB ℱ hBa hind X hXa hXc u)
    (gammaScalarIntegral hB ℱ hBa hind X hXa hXc v)
    (gammaScalarIntegral_terminal hB ℱ hBa hind X hXa hXc u)
    (gammaScalarIntegral_terminal hB ℱ hBa hind X hXa hXc v) T
    (fun _ _ _ => 1) (fun _ _ => stronglyMeasurable_const) 1
    (fun _ _ => Filter.Eventually.of_forall fun _ => by norm_num)
  simpa only [finiteDriverCovariationError_gamma] using h

end Integral

end MatrixBougerol.GammaProcess
