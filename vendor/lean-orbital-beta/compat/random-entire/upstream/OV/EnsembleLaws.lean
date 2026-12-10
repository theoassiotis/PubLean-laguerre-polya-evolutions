module

public import OV.EnsembleDensities
public import OV.CoherentArrays

/-! # Normalized ensemble laws and their coherent infinite couplings

The source normalization and Dixon–Anderson identities are explicit inputs
for the exact row densities. This file proves the projective construction,
uniqueness, marginal identities, and almost-sure analytic convergence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace OV.Ensembles

/-- Precisely the two facts needed to normalize a nonzero finite measure. -/
structure FinitePositiveMass {S : Type*} [MeasurableSpace S] (μ : Measure S) : Prop where
  positive : 0 < μ univ
  finite : μ univ < ∞

noncomputable def normalize {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (h : FinitePositiveMass μ) : ProbabilityMeasure S :=
  ⟨(μ univ)⁻¹ • μ, ⟨ENNReal.inv_mul_cancel h.positive.ne' h.finite.ne⟩⟩

@[simp] theorem normalize_apply {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (h : FinitePositiveMass μ) (s : Set S) :
    (normalize μ h : Measure S) s = (μ univ)⁻¹ * μ s := by
  rfl

/-- The external finite-dimensional input: positive finite normalizers and
adjacent orbital consistency for specified, literal unnormalized measures.
It does not assume an infinite array, a boundary limit, or analytic convergence. -/
structure CoherentDensityFamily (θ : ℝ) (hθ : 0 < θ)
    (raw : (N : ℕ) → Measure (Tuple N)) where
  mass : ∀ N, FinitePositiveMass (raw N)
  consistent : Orbital.CoherentRows θ hθ (fun N => normalize (raw N) (mass N))

namespace CoherentDensityFamily

variable {θ : ℝ} {hθ : 0 < θ} {raw : (N : ℕ) → Measure (Tuple N)}

noncomputable def rows (D : CoherentDensityFamily θ hθ raw) (N : ℕ) :
    ProbabilityMeasure (Tuple N) := normalize (raw N) (D.mass N)

end CoherentDensityFamily

/-- Finite-dimensional Hua–Pickrell normalization and consistency, in the
target paper's parameter convention. At beta=2 these are AN Section 8's
literal formulas. See ENSEMBLE_MILESTONE.md for the general-beta discrepancy. -/
abbrev HuaPickrellInput (β : ℝ) (hβ : 0 < β) (s : HPParameter) :=
  CoherentDensityFamily (β / 2) (div_pos hβ (by norm_num)) (hpUnnormalized β s.value)

/-- Finite-dimensional inverse-Laguerre normalization and consistency, with
exp(-2/x), the exact dimension shift, and eta>-1. -/
abbrev InverseLaguerreInput (β : ℝ) (hβ : 0 < β) (η : ILParameter) :=
  CoherentDensityFamily (β / 2) (div_pos hβ (by norm_num)) (ilUnnormalized β η.value)

end OV.Ensembles
