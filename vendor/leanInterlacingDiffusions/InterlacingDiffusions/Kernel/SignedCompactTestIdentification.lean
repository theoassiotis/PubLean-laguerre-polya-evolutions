module

public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMeasure
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic





@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal CompactlySupported BoundedContinuousFunction

namespace InterlacingDiffusions

private theorem finiteMeasure_withDensity_posPart {E : Type*} [MeasurableSpace E]
    (M : Measure E) (d : E → ℝ) (hd : Integrable d M) (hn : ∀ x, 0 ≤ d x) :
    IsFiniteMeasure (M.withDensity fun x => ENNReal.ofReal (d x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal hd (Filter.Eventually.of_forall hn)) ▸
    ENNReal.ofReal_lt_top

private theorem integral_density_posPart {E : Type*} [MeasurableSpace E]
    (M : Measure E) (d : E → ℝ) (hd : Integrable d M) (hn : ∀ x, 0 ≤ d x)
    (f : E → ℝ) :
    (∫ x, f x ∂M.withDensity (fun x => ENNReal.ofReal (d x))) =
      ∫ x, d x * f x ∂M := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by simp only [ENNReal.toReal_ofReal (hn x), smul_eq_mul]

/-- Compact tests determine the signed density on the full carrier. The
nonnegative measures used for extensionality are the actual positive and
negative parts and the supplied law. -/
theorem measure_identification_of_signed_compact_tests {E : Type*}
    [MetricSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (ν M : Measure E) [IsFiniteMeasure ν] (d : E → ℝ) (hd : Integrable d M)
    (htest : ∀ f : C_c(E, ℝ), (∫ x, f x ∂ν) = ∫ x, d x * f x ∂M) :
    (0 ≤ᵐ[M] d) ∧ ν = M.withDensity (fun x => ENNReal.ofReal (d x)) := by
  let p : E → ℝ := fun x => max (d x) 0
  let n : E → ℝ := fun x => max (-d x) 0
  have hp : Integrable p M := hd.pos_part
  have hn : Integrable n M := hd.neg_part
  have hp0 (x : E) : 0 ≤ p x := le_max_right _ _
  have hn0 (x : E) : 0 ≤ n x := le_max_right _ _
  let μp := M.withDensity fun x => ENNReal.ofReal (p x)
  let μn := M.withDensity fun x => ENNReal.ofReal (n x)
  letI : IsFiniteMeasure μp := finiteMeasure_withDensity_posPart M p hp hp0
  letI : IsFiniteMeasure μn := finiteMeasure_withDensity_posPart M n hn hn0
  have hp_int (f : E → ℝ) := integral_density_posPart M p hp hp0 f
  have hn_int (f : E → ℝ) := integral_density_posPart M n hn hn0 f
  have hsplit (f : E → ℝ) (hfm : Measurable f) (C : ℝ) (hf : ∀ x, ‖f x‖ ≤ C) :
      (∫ x, d x * f x ∂M) = (∫ x, f x ∂μp) - ∫ x, f x ∂μn := by
    have hpF := hp.mul_bdd hfm.aestronglyMeasurable (Filter.Eventually.of_forall hf)
    have hnF := hn.mul_bdd hfm.aestronglyMeasurable (Filter.Eventually.of_forall hf)
    rw [hp_int f, hn_int f, ← integral_sub hpF hnF]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [← sub_mul, p, n, max_zero_sub_max_neg_zero_eq_self]
  have he : μp = ν + μn := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have hf := fun x => f.toBoundedContinuousFunction.norm_coe_le_norm x
    have hEq := (htest f).trans (hsplit f f.continuous.measurable _ hf)
    have hiν : Integrable (fun x => f x) ν := f.toBoundedContinuousFunction.integrable ν
    have hiμn : Integrable (fun x => f x) μn := f.toBoundedContinuousFunction.integrable μn
    rw [integral_add_measure hiν hiμn]
    linarith only [hEq]
  have hAll (f : E → ℝ) (hfm : Measurable f)
      (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C) :
      (∫ x, f x ∂ν) = ∫ x, d x * f x ∂M := by
    obtain ⟨C, hC, hf⟩ := hb
    have hiν : Integrable f ν := (MemLp.of_bound hfm.aestronglyMeasurable C (Filter.Eventually.of_forall hf) : MemLp f 1 ν).integrable le_rfl
    have hiμn : Integrable f μn := (MemLp.of_bound hfm.aestronglyMeasurable C (Filter.Eventually.of_forall hf) : MemLp f 1 μn).integrable le_rfl
    rw [hsplit f hfm C hf, he, integral_add_measure hiν hiμn, add_sub_cancel_right]
  exact ⟨ae_nonneg_of_bounded_test_integrals ν M d hd hAll,
    measure_eq_withDensity_of_bounded_test_integrals ν M d hd hAll⟩

end InterlacingDiffusions
