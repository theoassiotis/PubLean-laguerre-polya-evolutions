module

public import HuaPickrell.ScalarMomentMatrix
public import HuaPickrell.InteriorSemigroup
import Mathlib.Tactic

/-! Transfer of the actual scalar-path moments to the existing scalar density
moment interface. No transition law or density is constructed or assumed implicitly. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace HuaPickrell
namespace ScalarMoments

set_option backward.isDefEq.respectTransparency false

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The zero-time past-event transition law contains the fixed-time marginal law. -/
theorem hasLaw_of_scalar_transitionLaw (D : BrownianBasis 1 Ω μ)
    (b : ℝ → ℝ) (P : MarkovSemigroup ℝ) (x : ℝ) (X : Time → Ω → ℝ)
    (hX : IsScalarSolution b D x X) (hLaw : HasTransitionLaw D P X) (t : Time) :
    HasLaw (X t) (P.kernel t x) μ := by
  refine ⟨((hX.adapted t).mono (D.filtration.le t)).measurable.aemeasurable, ?_⟩
  ext U hU
  have he := hLaw 0 t univ MeasurableSet.univ U hU
  simp only [zero_add, Measure.restrict_univ] at he
  rw [he]
  calc
    _ = ∫⁻ _ω : Ω, P.kernel t x U ∂μ :=
      lintegral_congr_ae (hX.initial.mono fun _ h => by rw [h])
    _ = _ := by simp

omit [IsProbabilityMeasure μ] in
/-- Actual-path powers transfer to a named nonnegative measurable Lebesgue density. -/
theorem density_power_moment_of_hasLaw (Z : Ω → ℝ) (r : ℝ → ℝ)
    (hr : Measurable r) (hn : ∀ y, 0 ≤ r y)
    (hLaw : HasLaw Z (volume.withDensity (fun y => ENNReal.ofReal (r y))) μ)
    (k : ℕ) (hi : Integrable (fun ω => Z ω ^ k) μ) :
    Integrable (fun y => r y * y ^ k) volume ∧
      (∫ y, r y * y ^ k) = ∫ ω, Z ω ^ k ∂μ := by
  have hpow : AEStronglyMeasurable (fun y : ℝ => y ^ k) (μ.map Z) :=
    (continuous_id.pow k).aestronglyMeasurable
  have hh := (integrable_map_measure hpow hLaw.aemeasurable).mpr hi
  rw [hLaw.map_eq] at hh
  have hd : Measurable (fun y => ENNReal.ofReal (r y)) := hr.ennreal_ofReal
  have hfin : ∀ᵐ y ∂(volume : Measure ℝ), ENNReal.ofReal (r y) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun y => (ENNReal.ofReal (r y)).toReal • y ^ k) = fun y => r y * y ^ k := by
    funext y
    rw [ENNReal.toReal_ofReal (hn y), smul_eq_mul]
  have hri := (integrable_withDensity_iff_integrable_smul' hd hfin).mp hh
  rw [he] at hri
  refine ⟨hri, ?_⟩
  have hmean := hLaw.integral_comp ((continuous_id.pow k).aestronglyMeasurable)
  change (∫ ω, Z ω ^ k ∂μ) = ∫ y, y ^ k ∂volume.withDensity (fun y => ENNReal.ofReal (r y)) at hmean
  rw [integral_withDensity_eq_integral_toReal_smul hd hfin, he] at hmean
  exact hmean.symm

/-- The polynomial moment input consumed by the strict interior semigroup is a
consequence of its actual scalar diffusion law and density clauses. -/
theorem scalarPolynomialMoments_of_isScalarDiffusion (D : BrownianBasis 1 Ω μ)
    (s : ℂ) (n : ℕ) (P : MarkovSemigroup ℝ) (p : TransitionDensity)
    (hP : IsScalarDiffusion.{u} (drift s n) P p) : ScalarPolynomialMoments s n p := by
  let c := 2 - 2 * (n : ℝ) - 2 * s.re
  let d := 2 * s.im
  have hex (x : ℝ) := hP.1 Ω μ D x
  refine ⟨?_, ?_⟩
  · intro t ht x j
    obtain ⟨X, hX, _, hLaw⟩ := hex x
    have hL := hasLaw_of_scalar_transitionLaw D (drift s n) P x X hX hLaw t
    rw [(hP.2.2 t ht x).2] at hL
    exact (density_power_moment_of_hasLaw (X t) (p t x)
      (((hP.2.1 t ht).comp (continuous_const.prodMk continuous_id)).measurable)
      (hP.2.2 t ht x).1 hL j.val (primal_power_integrable D s n x X hX t j.val)).1
  · intro t ht
    refine ⟨momentMatrix c d n (t : ℝ), momentMatrix_upperTriangular c d n _, ?_, ?_⟩
    · intro j
      exact momentMatrix_diagonal c d n t j
    · intro x j
      obtain ⟨X, hX, _, hLaw⟩ := hex x
      have hL := hasLaw_of_scalar_transitionLaw D (drift s n) P x X hX hLaw t
      rw [(hP.2.2 t ht x).2] at hL
      exact (density_power_moment_of_hasLaw (X t) (p t x)
        (((hP.2.1 t ht).comp (continuous_const.prodMk continuous_id)).measurable)
        (hP.2.2 t ht x).1 hL j.val (primal_power_integrable D s n x X hX t j.val)).2.trans
        (affine_moment_eq_matrix D c d x X hX n t j)

end ScalarMoments
end HuaPickrell
