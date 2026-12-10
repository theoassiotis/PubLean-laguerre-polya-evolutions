module

public import OrbitalBeta.Foundations.AnalyticDunklGermJets
public import OrbitalBeta.Foundations.SymmetricDunklComplexification
public import OrbitalBeta.Foundations.DunklKernelPowerSeries
public import OrbitalBeta.Foundations.AnalyticDunklKernelGerms

/-! Uniqueness of the actual symmetric analytic Dunkl candidate for REAL
spectra and nonnegative real coupling. The competing function is genuinely
analytic on the whole finite complex Pi space, and its polynomial equations
are equations for the actual analytic-germ Dunkl action. No competitor-span,
C1-to-analytic converse, or orbital representation premise is imposed. -/
@[expose] public section
noncomputable section
open Filter Set MvPolynomial
open scoped Topology ENNReal
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The actual symmetric polynomial germ equations and normalization identify
every canonical homogeneous coefficient, for real spectral data. -/
theorem analyticGermCoefficients_eq_symmetricDunklHomogeneousTaylor
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (g : analyticGermSubmodule (σ := σ))
    (hvalue : analyticGermValue g = 1)
    (hsymm : ∀ n, (analyticGermCoefficients g n).IsSymmetric)
    (hP : ∀ p : MvPolynomial σ ℂ, p.IsSymmetric →
      analyticDunklGermAction κ p g = eval (fun i => (a i : ℂ)) p • g) :
    ∀ n, analyticGermCoefficients g n =
      complexifyPolynomial (symmetricDunklHomogeneousTaylor κ hκ a n) := by
  intro n
  apply complexify_symmetricDunklHomogeneousTaylor_unique κ hκ a n _
    (analyticGermCoefficients_isHomogeneous g n) (hsymm n)
  intro p hp hps
  have h := congrArg (fun k : analyticGermSubmodule (σ := σ) => analyticGermValue k) (hP p hps)
  rw [analyticGermValue_action_homogeneous κ n p hp g, map_smul, hvalue,
    smul_eq_mul, mul_one] at h
  exact h

/-- Any entire analytic symmetric function with value one at zero and ALL
actual symmetric complex polynomial germ eigen-equations is the explicitly
constructed symmetric Taylor average. The spectrum a is real. -/
theorem symmetricDunklTaylorSum_unique_analytic
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (f : (σ → ℂ) → ℂ)
    (hf : AnalyticOnNhd ℂ f Set.univ)
    (hsymm : ∀ (e : Equiv.Perm σ) (z : σ → ℂ), f (z ∘ e) = f z)
    (hzero : f 0 = 1)
    (hP : ∀ p : MvPolynomial σ ℂ, p.IsSymmetric →
      analyticDunklGermAction κ p (analyticGermOfFunction (hf 0 (Set.mem_univ _))) =
        eval (fun i => (a i : ℂ)) p • analyticGermOfFunction (hf 0 (Set.mem_univ _))) :
    f = symmetricDunklTaylorSum κ hκ a := by
  let hA : AnalyticAt ℂ f (0 : σ → ℂ) := hf 0 (Set.mem_univ _)
  let g := analyticGermOfFunction hA
  have hgvalue : analyticGermValue g = 1 := by
    simpa only [g, analyticGermValue_ofFunction] using hzero
  have hgsymm : ∀ n, (analyticGermCoefficients g n).IsSymmetric :=
    analyticGermCoefficients_ofFunction_isSymmetric hA
      (fun e => Eventually.of_forall (hsymm e))
  have hcoeff := analyticGermCoefficients_eq_symmetricDunklHomogeneousTaylor
    κ hκ a g hgvalue hgsymm hP
  obtain ⟨p,r,hball⟩ := hA
  have hgp : analyticGermCoefficients g = analyticPolynomialCoefficients p :=
    analyticGermCoefficients_eq_of_hasFPowerSeriesAt g ⟨r,hball⟩ rfl
  have hpc (n : ℕ) : analyticPolynomialCoefficients p n =
      complexifyPolynomial (symmetricDunklHomogeneousTaylor κ hκ a n) := by
    rw [← hgp]
    exact hcoeff n
  have hfg : f =ᶠ[𝓝 (0 : σ → ℂ)] symmetricDunklTaylorSum κ hκ a := by
    filter_upwards [Metric.eball_mem_nhds (0 : σ → ℂ) hball.r_pos] with z hz
    have hsf := hasSum_analyticPolynomialCoefficients_of_onBall hball hz
    have hsb := hasSum_aeval_symmetricDunklHomogeneousTaylor κ hκ a z
    have hterms : (fun n => eval z (analyticPolynomialCoefficients p n)) =
        fun n => aeval z (symmetricDunklHomogeneousTaylor κ hκ a n) := by
      funext n
      rw [hpc n]
      exact eval_complexifyPolynomial _ z
    rw [hterms] at hsf
    exact hsf.unique hsb
  exact hf.eq_of_eventuallyEq (analyticOnNhd_symmetricDunklTaylorSum κ hκ a) hfg

/-- Existence and uniqueness for the precise real-spectrum analytic
symmetric germ eigenproblem. The witness is the explicit finite permutation
average; no new property-specified function is chosen. -/
theorem existsUnique_analytic_symmetric_dunkl_germ_eigenfunction_realSpectrum
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    ∃! f : (σ → ℂ) → ℂ, ∃ hf : AnalyticOnNhd ℂ f Set.univ,
      (∀ (e : Equiv.Perm σ) (z : σ → ℂ), f (z ∘ e) = f z) ∧ f 0 = 1 ∧
        ∀ p : MvPolynomial σ ℂ, p.IsSymmetric →
          analyticDunklGermAction κ p (analyticGermOfFunction (hf 0 (Set.mem_univ _))) =
            eval (fun i => (a i : ℂ)) p • analyticGermOfFunction (hf 0 (Set.mem_univ _)) := by
  refine ⟨symmetricDunklTaylorSum κ hκ a, ?_, ?_⟩
  · refine ⟨analyticOnNhd_symmetricDunklTaylorSum κ hκ a, ?_, ?_, ?_⟩
    · intro e z
      exact symmetricDunklTaylorSum_permutation_variables κ hκ e a z
    · exact symmetricDunklTaylorSum_zero_variables κ hκ a
    · intro p hp
      exact analyticDunklGermAction_symmetricDunklKernelAnalyticGerm κ hκ a p hp
  · rintro f ⟨hf,hsymm,hzero,hP⟩
    exact symmetricDunklTaylorSum_unique_analytic κ hκ a f hf hsymm hzero hP

end OrbitalBeta.Foundations
