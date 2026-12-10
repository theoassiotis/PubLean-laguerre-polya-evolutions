module

public import OrbitalBeta.Foundations.Omega
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Independence.InfinitePi



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

theorem tendsto_naturalSum {f : ℕ → ℝ} (hf : NaturalConverges f) :
    Tendsto (fun m => ∑ k ∈ Finset.range m, f k) atTop (𝓝 (naturalSum f)) := by
  simpa only [naturalSum, dite_eq_left hf] using Classical.choose_spec hf

theorem naturalSum_eq_zero_of_not_converges {f : ℕ → ℝ} (hf : ¬ NaturalConverges f) :
    naturalSum f = 0 := by
  simp only [naturalSum, dite_eq_right hf]

theorem naturalSum_eq_of_tendsto {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun m => ∑ k ∈ Finset.range m, f k) atTop (𝓝 s)) :
    naturalSum f = s :=
  tendsto_nhds_unique (tendsto_naturalSum ⟨s, hf⟩) hf

theorem naturalConverges_of_summable {f : ℕ → ℝ} (hf : Summable f) :
    NaturalConverges f :=
  ⟨∑' k, f k, hf.hasSum.tendsto_sum_nat⟩

theorem naturalSum_eq_tsum {f : ℕ → ℝ} (hf : Summable f) :
    naturalSum f = ∑' k, f k :=
  naturalSum_eq_of_tendsto hf.hasSum.tendsto_sum_nat

theorem measurableSet_naturalConverges {X : Type*} [MeasurableSpace X]
    {f : ℕ → X → ℝ} (hf : ∀ k, Measurable (f k)) :
    MeasurableSet {x | NaturalConverges (fun k => f k x)} := by
  apply measurableSet_exists_tendsto
  intro m
  exact Finset.measurable_fun_sum (Finset.range m) fun k _ => hf k

theorem measurable_naturalSum {X : Type*} [MeasurableSpace X]
    {f : ℕ → X → ℝ} (hf : ∀ k, Measurable (f k)) :
    Measurable (fun x => naturalSum (fun k => f k x)) := by
  let E := {x | NaturalConverges (fun k => f k x)}
  have hE : MeasurableSet E := measurableSet_naturalConverges hf
  have h0 : (Eᶜ.domRestrict fun x => naturalSum (fun k => f k x)) = fun _ => 0 :=
    funext fun ⟨x, hx⟩ => naturalSum_eq_zero_of_not_converges hx
  refine measurable_of_restrict_of_restrict_compl hE ?_ (h0 ▸ measurable_const)
  refine measurable_of_tendsto_metrizable' atTop ?_
    (tendsto_pi_nhds.mpr fun x => tendsto_naturalSum x.property)
  intro m
  exact Finset.measurable_fun_sum (Finset.range m) fun k _ =>
    (hf k).comp measurable_subtype_coe

theorem measurable_centeredTerm (ω : Omega) (sign : Bool) (k : ℕ) :
    Measurable (fun u => centeredTerm ω u sign k) := by
  unfold centeredTerm
  exact measurable_const.mul ((measurable_pi_apply (some (sign, k))).sub_const 1)

theorem measurable_seriesValue (ω : Omega) : Measurable (seriesValue ω) := by
  exact ((measurable_pi_apply none).add
    (measurable_naturalSum (measurable_centeredTerm ω true))).sub
    (measurable_naturalSum (measurable_centeredTerm ω false))

theorem measurable_centeredTerm_joint (sign : Bool) (k : ℕ) :
    Measurable (fun p : Omega × (Option (Bool × ℕ) → ℝ) =>
      centeredTerm p.1 p.2 sign k) := by
  unfold centeredTerm
  have hα : Measurable (fun ω : Omega =>
      if sign then ω.alphaPlus k else ω.alphaMinus k) := by
    cases sign <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact measurable_alphaMinus_eval k
    · exact measurable_alphaPlus_eval k
  exact (hα.comp measurable_fst).mul
    (((measurable_pi_apply (some (sign, k))).comp measurable_snd).sub_const 1)

theorem measurable_seriesValue_joint :
    Measurable (fun p : Omega × (Option (Bool × ℕ) → ℝ) => seriesValue p.1 p.2) := by
  exact (((measurable_pi_apply none).comp measurable_snd).add
    (measurable_naturalSum (measurable_centeredTerm_joint true))).sub
    (measurable_naturalSum (measurable_centeredTerm_joint false))

instance coordinateLaw_isProbabilityMeasure (t : PositiveTheta) (ω : Omega)
    (i : Option (Bool × ℕ)) : IsProbabilityMeasure (coordinateLaw t ω i) := by
  cases i with
  | none => exact instIsProbabilityMeasureGaussianReal _ _
  | some i => exact isProbabilityMeasure_gammaMeasure t.property t.property

instance seriesInputLaw_isProbabilityMeasure (t : PositiveTheta) (ω : Omega) :
    IsProbabilityMeasure (seriesInputLaw t ω) := by
  unfold seriesInputLaw
  infer_instance

theorem seriesInputLaw_iIndepFun (t : PositiveTheta) (ω : Omega) :
    iIndepFun (fun i (u : Option (Bool × ℕ) → ℝ) => u i) (seriesInputLaw t ω) :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

theorem seriesInputLaw_map_eval (t : PositiveTheta) (ω : Omega)
    (i : Option (Bool × ℕ)) :
    Measure.map (fun u => u i) (seriesInputLaw t ω) = coordinateLaw t ω i :=
  Measure.infinitePi_map_eval (coordinateLaw t ω) i

instance finiteDiagonalLaw_isProbabilityMeasure (t : PositiveTheta) (ω : Omega) :
    IsProbabilityMeasure (finiteDiagonalLaw t ω) := by
  unfold finiteDiagonalLaw
  infer_instance

end OrbitalBeta.Foundations
