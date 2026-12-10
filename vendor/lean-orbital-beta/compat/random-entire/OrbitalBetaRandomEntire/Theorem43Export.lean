module

public import OV.Theorem43
public import OrbitalBetaRandomEntire.BoundaryTheorems

/-! The actual pinned native Theorem4.3, with its previously explicit AN
boundary input supplied by the independently proved core boundary interface.
All compact-open LP laws are realised at the SAME fixed positive beta. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace OrbitalBetaRandomEntire
open OV

theorem native_theorem_4_3 (β : ℝ) (hβ : 0 < β) :
    (∀ (M : ProbabilityMeasure InterlacingArray)
      (hM : Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M),
      ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
        M.map ω = (nativeBoundaryTheorems ⟨β / 2, div_pos hβ (by norm_num)⟩).boundaryLaw M hM ∧
        ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            (E (ω a)) atTop K) ∧
    (∀ ρ : ProbabilityMeasure LaguerrePolya,
      ∃ M : ProbabilityMeasure InterlacingArray,
        Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧
        ∃ F : InterlacingArray → LaguerrePolya, Measurable F ∧ M.map F = ρ ∧
          ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
            TendstoUniformlyOn
              (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
              ((F a).val : ℂ → ℂ) atTop K) :=
  OV.theorem_4_3 β hβ (nativeBoundaryTheorems ⟨β / 2, div_pos hβ (by norm_num)⟩)

/-- Every native coherent law has the original scaled product limit, with
all compact sets on a single event and its prescribed boundary law. -/
theorem native_theorem_4_3_convergence (β : ℝ) (hβ : 0 < β)
    (M : ProbabilityMeasure InterlacingArray)
    (hM : Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      M.map ω = (nativeBoundaryTheorems ⟨β / 2, div_pos hβ (by norm_num)⟩).boundaryLaw M hM ∧
      ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn
          (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
          (E (ω a)) atTop K := (native_theorem_4_3 β hβ).1 M hM

/-- Every Borel probability law on the ACTUAL compact-open LP subspace is
realised by an actual coherent native array law at this fixed beta. -/
theorem native_theorem_4_3_realisation (β : ℝ) (hβ : 0 < β)
    (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃ M : ProbabilityMeasure InterlacingArray,
      Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧
      ∃ F : InterlacingArray → LaguerrePolya, Measurable F ∧ M.map F = ρ ∧
        ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            ((F a).val : ℂ → ℂ) atTop K := (native_theorem_4_3 β hβ).2 ρ

end OrbitalBetaRandomEntire
