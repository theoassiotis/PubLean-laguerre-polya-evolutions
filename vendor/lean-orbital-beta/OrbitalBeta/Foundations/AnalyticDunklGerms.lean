module

public import OrbitalBeta.Foundations.AnalyticSwapPowerSeries
public import OrbitalBeta.Foundations.AnalyticSwapGerm
public import Mathlib.Topology.Germ

/-! Analytic closure of the actual integral Dunkl operator at zero, and its
well-defined descent to the genuine submodule of analytic function germs.
The descended operator is a self-map here: local linearity is not assumed. -/
@[expose] public section
noncomputable section
open Filter
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The actual integral Dunkl operator preserves analyticity at the origin.
Only analyticity at zero is required; no global C1 assumption is inserted. -/
theorem analyticAt_dunklAnalytic (κ : ℝ) (i : σ)
    {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dunklAnalytic κ i f) 0 := by
  have hd : AnalyticAt ℂ
      (fun z => fderiv ℂ f z (Pi.single i 1)) (0 : σ → ℂ) :=
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : σ → ℂ)).analyticAt
      (fderiv ℂ f 0)).comp hf.fderiv
  have hs : AnalyticAt ℂ
      (fun z => ∑ j ∈ Finset.univ.erase i, analyticSwapDividedDifference i j f z)
      (0 : σ → ℂ) :=
    (Finset.univ.erase i).analyticAt_fun_sum
      (fun j _ => analyticAt_analyticSwapDividedDifference hf i j)
  exact hd.add (analyticAt_const.mul hs)

omit [DecidableEq σ] in
/-- The actual submodule of germs possessing an analytic representative. -/
def analyticGermSubmodule : Submodule ℂ (Germ (𝓝 (0 : σ → ℂ)) ℂ) where
  carrier := {g | ∃ f : (σ → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧
    (f : Germ (𝓝 (0 : σ → ℂ)) ℂ) = g}
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  add_mem' := by
    rintro g h ⟨f,hf,rfl⟩ ⟨k,hk,rfl⟩
    exact ⟨fun z => f z+k z, hf.add hk, rfl⟩
  smul_mem' := by
    rintro c g ⟨f,hf,rfl⟩
    exact ⟨fun z => c*f z, analyticAt_const.mul hf, rfl⟩

omit [DecidableEq σ] in
/-- An analytic function supplies its actual germ in the analytic submodule. -/
def analyticGermOfFunction {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    analyticGermSubmodule (σ := σ) :=
  ⟨(f : Germ (𝓝 (0 : σ → ℂ)) ℂ), f, hf, rfl⟩

omit [DecidableEq σ] in
@[simp] theorem coe_analyticGermOfFunction {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    (analyticGermOfFunction hf : Germ (𝓝 (0 : σ → ℂ)) ℂ) = f := rfl

/-- Descent of the actual operator to all function germs. Locality proves
representative independence before the quotient map is constructed. -/
def dunklGerm (κ : ℝ) (i : σ) :
    Germ (𝓝 (0 : σ → ℂ)) ℂ → Germ (𝓝 (0 : σ → ℂ)) ℂ :=
  Germ.map' (dunklAnalytic κ i) (fun _ _ hfg => dunklAnalytic_congr_germ κ i hfg)

@[simp] theorem dunklGerm_ofFunction (κ : ℝ) (i : σ) (f : (σ → ℂ) → ℂ) :
    dunklGerm κ i (f : Germ (𝓝 (0 : σ → ℂ)) ℂ) =
      (dunklAnalytic κ i f : Germ (𝓝 (0 : σ → ℂ)) ℂ) := rfl

/-- The descended operator preserves the actual analytic-germ carrier. -/
theorem dunklGerm_mem_analyticGermSubmodule (κ : ℝ) (i : σ)
    {g : Germ (𝓝 (0 : σ → ℂ)) ℂ} (hg : g ∈ analyticGermSubmodule (σ := σ)) :
    dunklGerm κ i g ∈ analyticGermSubmodule (σ := σ) := by
  obtain ⟨f,hf,rfl⟩ := hg
  exact ⟨dunklAnalytic κ i f, analyticAt_dunklAnalytic κ i hf, rfl⟩

/-- The actual operator as a well-defined self-map of analytic germs.
No linearity hypothesis or unknown competitor-span premise is used. -/
def analyticDunklGerm (κ : ℝ) (i : σ) :
    analyticGermSubmodule (σ := σ) → analyticGermSubmodule (σ := σ) :=
  fun g => ⟨dunklGerm κ i g, dunklGerm_mem_analyticGermSubmodule κ i g.property⟩

@[simp] theorem coe_analyticDunklGerm (κ : ℝ) (i : σ)
    (g : analyticGermSubmodule (σ := σ)) :
    (analyticDunklGerm κ i g : Germ (𝓝 (0 : σ → ℂ)) ℂ) = dunklGerm κ i g := rfl

@[simp] theorem analyticDunklGerm_ofFunction (κ : ℝ) (i : σ)
    {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    analyticDunklGerm κ i (analyticGermOfFunction hf) =
      analyticGermOfFunction (analyticAt_dunklAnalytic κ i hf) := rfl

omit [DecidableEq σ] in
/-- Evaluation at zero, restricted from the actual germ evaluation map. -/
def analyticGermValue : analyticGermSubmodule (σ := σ) →ₗ[ℂ] ℂ :=
  (Germ.valueₗ (𝕜 := ℂ) (x := (0 : σ → ℂ))).comp (analyticGermSubmodule (σ := σ)).subtype

omit [DecidableEq σ] in
@[simp] theorem analyticGermValue_ofFunction {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    analyticGermValue (analyticGermOfFunction hf) = f 0 := rfl

end OrbitalBeta.Foundations
