module

public import OrbitalBeta.Foundations.NaturalSeries
public import OrbitalBeta.Foundations.GammaMoments
public import OrbitalBeta.Foundations.IndependentSeries

/-! Natural-order convergence of the actual normalized Gamma input series. -/
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal

namespace OrbitalBeta.Foundations
open Draft

theorem seriesInputLaw_map_eval_some (t : PositiveTheta) (ω : Omega)
    (sign : Bool) (k : ℕ) :
    Measure.map (fun u => u (some (sign, k))) (seriesInputLaw t ω) =
      gammaMeasure t.val t.val :=
  seriesInputLaw_map_eval t ω (some (sign, k))

theorem memLp_two_centeredTerm (t : PositiveTheta) (ω : Omega) (sign : Bool) (k : ℕ) :
    MemLp (fun u => centeredTerm ω u sign k) 2 (seriesInputLaw t ω) := by
  have hg : MemLp (fun x : ℝ => x - 1) 2
      (Measure.map (fun u => u (some (sign, k))) (seriesInputLaw t ω)) := by
    rw [seriesInputLaw_map_eval_some]
    exact memLp_two_sub_one_gammaMeasure t.property t.property
  exact (hg.comp_of_map (measurable_pi_apply (some (sign, k))).aemeasurable).const_mul
    (if sign then ω.alphaPlus k else ω.alphaMinus k)

theorem integral_centeredTerm (t : PositiveTheta) (ω : Omega) (sign : Bool) (k : ℕ) :
    ∫ u, centeredTerm ω u sign k ∂seriesInputLaw t ω = 0 := by
  have hm : (∫ u, (u (some (sign, k)) - 1) ∂seriesInputLaw t ω) = 0 := by
    rw [← integral_map (μ := seriesInputLaw t ω)
      (φ := fun u : Option (Bool × ℕ) → ℝ => u (some (sign, k)))
      (f := fun x : ℝ => x - 1) (measurable_pi_apply (some (sign, k))).aemeasurable
      (measurable_id.sub_const 1).aestronglyMeasurable, seriesInputLaw_map_eval_some]
    exact integral_sub_one_normalized_gammaMeasure t.property
  unfold centeredTerm
  rw [integral_const_mul, hm, mul_zero]

theorem integral_sq_centeredTerm (t : PositiveTheta) (ω : Omega) (sign : Bool) (k : ℕ) :
    (∫ u, (centeredTerm ω u sign k)^2 ∂seriesInputLaw t ω) =
      (if sign then ω.alphaPlus k else ω.alphaMinus k)^2 / t.val := by
  have hm : (∫ u, (u (some (sign, k)) - 1)^2 ∂seriesInputLaw t ω) = 1 / t.val := by
    rw [← integral_map (μ := seriesInputLaw t ω)
      (φ := fun u : Option (Bool × ℕ) → ℝ => u (some (sign, k)))
      (f := fun x : ℝ => (x - 1)^2) (measurable_pi_apply (some (sign, k))).aemeasurable
      ((measurable_id.sub_const 1).pow_const 2).aestronglyMeasurable,
      seriesInputLaw_map_eval_some]
    exact integral_sub_one_sq_normalized_gammaMeasure t.property
  simp only [centeredTerm, mul_pow]
  rw [integral_const_mul, hm]
  ring

theorem centeredTerm_iIndepFun (t : PositiveTheta) (ω : Omega) (sign : Bool) :
    iIndepFun (fun k u => centeredTerm ω u sign k) (seriesInputLaw t ω) := by
  have hi : Function.Injective (fun k : ℕ => some (sign, k)) := by
    intro i j h
    exact congrArg Prod.snd (Option.some.inj h)
  have hind := iIndepFun.precomp hi (seriesInputLaw_iIndepFun t ω)
  exact hind.comp (fun k x => (if sign then ω.alphaPlus k else ω.alphaMinus k) * (x - 1))
    (fun _ => measurable_const.mul (measurable_id.sub_const 1))

theorem summable_integral_sq_centeredTerm (t : PositiveTheta) (ω : Omega) (sign : Bool) :
    Summable (fun k => ∫ u, (centeredTerm ω u sign k)^2 ∂seriesInputLaw t ω) := by
  simp only [integral_sq_centeredTerm]
  cases sign
  · exact ω.minus_sq_summable.div_const t.val
  · exact ω.plus_sq_summable.div_const t.val

theorem centeredGammaSeriesConverges (t : PositiveTheta) (ω : Omega) (sign : Bool) :
    ∀ᵐ u ∂seriesInputLaw t ω, NaturalConverges (centeredTerm ω u sign) :=
  ae_naturalConverges_of_independent_centered (measurable_centeredTerm ω sign)
    (memLp_two_centeredTerm t ω sign) (integral_centeredTerm t ω sign)
    (centeredTerm_iIndepFun t ω sign) (summable_integral_sq_centeredTerm t ω sign)

 
theorem gammaSeriesConverge (t : PositiveTheta) (ω : Omega) : GammaSeriesConverge t ω := by
  filter_upwards [centeredGammaSeriesConverges t ω true,
    centeredGammaSeriesConverges t ω false] with u hp hm
  exact ⟨hp, hm⟩

end OrbitalBeta.Foundations
