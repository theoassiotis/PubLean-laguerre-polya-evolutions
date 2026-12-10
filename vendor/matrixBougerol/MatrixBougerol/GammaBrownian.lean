module

public import MatrixBougerol.GammaSpectralMartingales
public import MatrixBougerol.BrownianCharacterizationAssembly

/-!
# Brownian characterization of the actual normalized Gamma integral

All spectral and restricted projection laws are produced by actual Itô
calculus upstream. This module constructs the literal Gamma vector and proves
its joint Gaussian/Brownian law, whole-path coordinate independence, and
increment independence from the entire original filtration past.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open MatrixBougerol.GammaProcess MatrixBougerol.GammaProjection
open MatrixBougerol.GammaSpectralMartingales
open MatrixBougerol.BrownianCharacterizationAssembly
open MatrixBougerol.FiniteLinearItoAssembly

namespace MatrixBougerol.GammaBrownian

variable {n Ω : Type*} [Fintype n] [DecidableEq n]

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

/-- The literal vector of the actual real and imaginary Gamma integral coordinates. -/
noncomputable def gammaVector (t : ℝ≥0) (ω : Ω) (u : n × n × Bool) : ℝ :=
  gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω

theorem gammaVector_spec :
    StronglyAdapted ℱ (gammaVector hB ℱ hBa hind X hXa hXc) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => gammaVector hB ℱ hBa hind X hXa hXc t ω)) ∧
      gammaVector hB ℱ hBa hind X hXa hXc 0 =ᵐ[P] 0 := by
  constructor
  · intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval (fun u => ((gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).1 t).measurable)).stronglyMeasurable
  constructor
  · filter_upwards [ae_all_iff.mpr (fun u => (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).2.2.1)] with ω hc
    exact continuous_pi hc
  · filter_upwards [ae_all_iff.mpr (gammaCoordinate_zero_time hB ℱ hBa hind X hXa hXc)] with ω hz
    funext u
    exact hz u

include hcross hjoint

/-- The full vector increment, rather than just each separate coordinate, has
product Gaussian law and is independent of the full original filtration past. -/
theorem gammaVector_increment_law_and_indep {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => gammaVector hB ℱ hBa hind X hXa hXc t ω -
      gammaVector hB ℱ hBa hind X hXa hXc s ω)
      (Measure.pi (fun _ : n × n × Bool => gaussianReal 0 (t-s))) P ∧
    Indep (MeasurableSpace.comap (fun ω => gammaVector hB ℱ hBa hind X hXa hXc t ω -
      gammaVector hB ℱ hBa hind X hXa hXc s ω) inferInstance) (ℱ s) P := by
  have ha := (gammaVector_spec hB ℱ hBa hind X hXa hXc).1
  exact gaussianLaw_and_indep_of_projection_event_laws (ℱ s) (ℱ.le s) _
    (((ha t).mono (ℱ.le t)).sub ((ha s).mono (ℱ.le s))).measurable (t-s)
    (fun θ A hA => gammaCoordinates_map_restrict_projection hB ℱ hBa hind hcross hjoint X hXa hXc θ hst A hA)

/-- Actual Gamma coordinates form an independent Brownian family. Joint
Gaussianity across all coordinates and times is a conclusion. -/
theorem gammaBrownian_family :
    IsGaussianProcess (fun p : Σ _ : n × n × Bool, ℝ≥0 => fun ω =>
      gammaCoordinate hB ℱ hBa hind X hXa hXc p.1 p.2 ω) P ∧
      (∀ u, IsBrownianReal (gammaCoordinate hB ℱ hBa hind X hXa hXc u) P) ∧
      iIndepFun (fun u ω t => gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω) P := by
  obtain ⟨ha, hc, hz⟩ := gammaVector_spec hB ℱ hBa hind X hXa hXc
  exact brownian_family_of_projection_event_laws ℱ _ ha hc hz
    (fun s t hst θ A hA => gammaCoordinates_map_restrict_projection hB ℱ hBa hind hcross hjoint X hXa hXc θ hst A hA)

/-- Every actual Gamma coordinate increment is independent of the FULL
original ℱ_s, as required for integration in that same filtration. -/
theorem gammaCoordinate_increment_indep_past (u : n × n × Bool)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω =>
      gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω -
      gammaCoordinate hB ℱ hBa hind X hXa hXc u s ω) inferInstance) (ℱ s) P := by
  let θ : n × n × Bool → ℝ := Pi.single u 1
  have he : gammaProjection hB ℱ hBa hind X hXa hXc θ =
      gammaCoordinate hB ℱ hBa hind X hXa hXc u := by
    funext r ω
    simp [gammaProjection, finiteLinearProcess, θ, Pi.single_apply]
  have h := (gammaProjection_increment_law_and_indep hB ℱ hBa hind hcross hjoint X hXa hXc θ hst).2
  simpa only [he] using h

end Source

section Natural

open MatrixBougerol.FiniteBrownianFiltration

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted (naturalFiltration mB) X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))

/-- Actual Gamma vector in the concrete common natural filtration; all
increment/past and mixed-driver conditions are produced from full path independence. -/
noncomputable def naturalGammaVector : ℝ≥0 → Ω → n × n × Bool → ℝ :=
  gammaVector hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
    (fun a _ _ hst => coordinate_increment_indep_past (fun a => (hB a).toIsPreBrownianReal)
      mB hpath a hst) X hXa hXc

/-- The full independent Brownian source model produces the Gamma Brownian
family and full-natural-past independence, without extra filtration hypotheses. -/
theorem naturalGammaBrownian_family :
    IsGaussianProcess (fun p : Σ _ : n × n × Bool, ℝ≥0 => fun ω =>
      naturalGammaVector hB mB hpath X hXa hXc p.2 ω p.1) P ∧
      (∀ u, IsBrownianReal (fun t ω => naturalGammaVector hB mB hpath X hXa hXc t ω u) P) ∧
      iIndepFun (fun u ω t => naturalGammaVector hB mB hpath X hXa hXc t ω u) P ∧
      ∀ u s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω =>
        naturalGammaVector hB mB hpath X hXa hXc t ω u -
        naturalGammaVector hB mB hpath X hXa hXc s ω u) inferInstance)
        (naturalFiltration mB s) P := by
  let hBa := stronglyAdapted_coordinate mB
  let hind := fun a s t (hst : s ≤ t) => coordinate_increment_indep_past
    (fun a => (hB a).toIsPreBrownianReal) mB hpath a hst
  have hc a b (hab : a ≠ b) s t (_ : s ≤ t) := distinct_increment_indepFun hpath a b hab s t
  have hj a b (_ : a ≠ b) s t (hst : s ≤ t) := pair_increment_indep_past
    (fun a => (hB a).toIsPreBrownianReal) mB hpath a b hst
  obtain ⟨hG, hBM, hI⟩ := gammaBrownian_family hB (naturalFiltration mB) hBa hind hc hj X hXa hXc
  exact ⟨hG, hBM, hI, fun u _ _ hst =>
    gammaCoordinate_increment_indep_past hB (naturalFiltration mB) hBa hind hc hj X hXa hXc u hst⟩

end Natural

end MatrixBougerol.GammaBrownian
