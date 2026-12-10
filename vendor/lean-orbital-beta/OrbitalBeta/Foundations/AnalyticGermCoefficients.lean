module

public import OrbitalBeta.Foundations.AnalyticDunklGerms
public import OrbitalBeta.Foundations.AnalyticPolynomialExpansion

/-! Canonical homogeneous polynomial coefficients of actual analytic germs.
Existence and uniqueness are proved before defining the family. Only the
polynomial diagonals are unique; no uniqueness of nonsymmetric multilinear
series representatives is claimed. -/
@[expose] public section
noncomputable section
open Filter MvPolynomial
open scoped Topology ENNReal
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ]

/-- The family is extracted from genuine convergent multilinear series for
an actual representative of the displayed analytic germ. -/
def AnalyticGermCoefficientData (g : analyticGermSubmodule (σ := σ))
    (q : ℕ → MvPolynomial σ ℂ) : Prop :=
  ∃ (f : (σ → ℂ) → ℂ) (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ),
    HasFPowerSeriesAt f p (0 : σ → ℂ) ∧
      (f : Germ (𝓝 (0 : σ → ℂ)) ℂ) = g.val ∧ analyticPolynomialCoefficients p = q

/-- The actual analytic germ has a unique polynomial diagonal coefficient
family, even though its multilinear representatives need not be symmetric. -/
theorem existsUnique_analyticGermCoefficients (g : analyticGermSubmodule (σ := σ)) :
    ∃! q : ℕ → MvPolynomial σ ℂ, AnalyticGermCoefficientData g q := by
  obtain ⟨f,hf,hfg⟩ := g.property
  obtain ⟨p,hp⟩ := hf
  refine ⟨analyticPolynomialCoefficients p, ⟨f,p,hp,hfg,rfl⟩, ?_⟩
  rintro q ⟨k,r,hk,hkg,hrq⟩
  have hfk : k =ᶠ[𝓝 (0 : σ → ℂ)] f := Germ.coe_eq.mp (hkg.trans hfg.symm)
  exact hrq.symm.trans (analyticPolynomialCoefficients_eq_of_eventuallyEq hk hp hfk)

/-- Canonical coefficients are defined only after the preceding unique
convergent representative-based coefficient family has been proved. -/
def analyticGermCoefficients (g : analyticGermSubmodule (σ := σ)) : ℕ → MvPolynomial σ ℂ :=
  (existsUnique_analyticGermCoefficients g).exists.choose

theorem analyticGermCoefficients_spec (g : analyticGermSubmodule (σ := σ)) :
    AnalyticGermCoefficientData g (analyticGermCoefficients g) :=
  (existsUnique_analyticGermCoefficients g).exists.choose_spec

/-- Every genuine series for a representative computes the canonical family. -/
theorem analyticGermCoefficients_eq_of_hasFPowerSeriesAt
    (g : analyticGermSubmodule (σ := σ))
    {f : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p (0 : σ → ℂ))
    (hg : (f : Germ (𝓝 (0 : σ → ℂ)) ℂ) = g.val) :
    analyticGermCoefficients g = analyticPolynomialCoefficients p :=
  (existsUnique_analyticGermCoefficients g).unique (analyticGermCoefficients_spec g)
    ⟨f,p,hp,hg,rfl⟩

/-- Exact computation for a concrete analytic representative and its genuine series. -/
theorem analyticGermCoefficients_of_hasFPowerSeriesAt
    {f : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p (0 : σ → ℂ)) :
    analyticGermCoefficients (analyticGermOfFunction hp.analyticAt) =
      analyticPolynomialCoefficients p :=
  analyticGermCoefficients_eq_of_hasFPowerSeriesAt _ hp rfl

theorem analyticGermCoefficients_isHomogeneous
    (g : analyticGermSubmodule (σ := σ)) (n : ℕ) :
    (analyticGermCoefficients g n).IsHomogeneous n := by
  obtain ⟨f,p,hp,hg,hq⟩ := analyticGermCoefficients_spec g
  rw [← hq]
  exact analyticPolynomialCoefficients_isHomogeneous p n

theorem analyticPolynomialCoefficients_add
    (p q : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) :
    analyticPolynomialCoefficients (p+q) =
      analyticPolynomialCoefficients p+analyticPolynomialCoefficients q := by
  funext n
  apply MvPolynomial.funext
  intro z
  simp only [Pi.add_apply, map_add, eval_analyticPolynomialCoefficients,
    FormalMultilinearSeries.add_apply, add_apply]

theorem analyticPolynomialCoefficients_smul (c : ℂ)
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) :
    analyticPolynomialCoefficients (c • p) = c • analyticPolynomialCoefficients p := by
  funext n
  apply MvPolynomial.funext
  intro z
  simp only [Pi.smul_apply, MvPolynomial.smul_eval, eval_analyticPolynomialCoefficients,
    FormalMultilinearSeries.smul_apply, smul_apply, smul_eq_mul]

@[simp] theorem analyticGermCoefficients_add
    (g h : analyticGermSubmodule (σ := σ)) :
    analyticGermCoefficients (g+h) = analyticGermCoefficients g+analyticGermCoefficients h := by
  obtain ⟨f,p,hp,hfg,hpG⟩ := analyticGermCoefficients_spec g
  obtain ⟨k,q,hq,hkh,hqH⟩ := analyticGermCoefficients_spec h
  rw [analyticGermCoefficients_eq_of_hasFPowerSeriesAt (g+h) (hp.add hq)
    (show ((f+k : (σ → ℂ) → ℂ) : Germ (𝓝 (0 : σ → ℂ)) ℂ) = (g+h).val by
      change (f : Germ (𝓝 (0 : σ → ℂ)) ℂ)+(k : Germ (𝓝 (0 : σ → ℂ)) ℂ) = g.val+h.val
      rw [hfg,hkh]), analyticPolynomialCoefficients_add, hpG, hqH]

@[simp] theorem analyticGermCoefficients_smul (c : ℂ)
    (g : analyticGermSubmodule (σ := σ)) :
    analyticGermCoefficients (c • g) = c • analyticGermCoefficients g := by
  obtain ⟨f,p,hp,hfg,hpG⟩ := analyticGermCoefficients_spec g
  rw [analyticGermCoefficients_eq_of_hasFPowerSeriesAt (c • g) (hp.const_smul (c := c))
    (show ((c • f : (σ → ℂ) → ℂ) : Germ (𝓝 (0 : σ → ℂ)) ℂ) = (c • g).val by
      change c • (f : Germ (𝓝 (0 : σ → ℂ)) ℂ) = c • g.val
      rw [hfg]), analyticPolynomialCoefficients_smul, hpG]

/-- The full canonical polynomial coefficient family is genuinely complex linear. -/
def analyticGermCoefficientsLinear :
    analyticGermSubmodule (σ := σ) →ₗ[ℂ] (ℕ → MvPolynomial σ ℂ) where
  toFun := analyticGermCoefficients
  map_add' := analyticGermCoefficients_add
  map_smul' := analyticGermCoefficients_smul

/-- Each fixed homogeneous-degree coefficient is genuinely complex linear. -/
def analyticGermCoefficientLinear (n : ℕ) :
    analyticGermSubmodule (σ := σ) →ₗ[ℂ] MvPolynomial σ ℂ where
  toFun := fun g => analyticGermCoefficients g n
  map_add' := fun g h => congrFun (analyticGermCoefficients_add g h) n
  map_smul' := fun c g => congrFun (analyticGermCoefficients_smul c g) n

/-- Equal canonical families imply equal actual analytic germs. The proof
uses the actual convergent sums on a common positive neighborhood. -/
theorem analyticGermCoefficients_injective :
    Function.Injective (analyticGermCoefficients (σ := σ)) := by
  intro g h hcoeff
  obtain ⟨f,p,⟨r,hp⟩,hfg,hpG⟩ := analyticGermCoefficients_spec g
  obtain ⟨k,q,⟨s,hq⟩,hkh,hqH⟩ := analyticGermCoefficients_spec h
  have hpq : analyticPolynomialCoefficients p = analyticPolynomialCoefficients q :=
    hpG.trans (hcoeff.trans hqH.symm)
  have hfk : f =ᶠ[𝓝 (0 : σ → ℂ)] k := by
    filter_upwards [Metric.eball_mem_nhds (0 : σ → ℂ) hp.r_pos,
      Metric.eball_mem_nhds (0 : σ → ℂ) hq.r_pos] with z hzr hzs
    have hsumf := hasSum_analyticPolynomialCoefficients_of_onBall hp hzr
    have hsumk := hasSum_analyticPolynomialCoefficients_of_onBall hq hzs
    rw [hpq] at hsumf
    exact hsumf.unique hsumk
  apply Subtype.ext
  exact hfg.symm.trans (hfk.germ_eq.trans hkh)

theorem analyticGermCoefficientsLinear_injective :
    Function.Injective (analyticGermCoefficientsLinear (σ := σ)) :=
  analyticGermCoefficients_injective

end OrbitalBeta.Foundations
