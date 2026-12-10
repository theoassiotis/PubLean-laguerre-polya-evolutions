module

public import InterlacingDiffusions.Analysis.C12IntegralOn

/-! Coordinate evaluation for genuine signed terminal-integrated jets. -/

set_option maxSynthPendingDepth 4

@[expose] public section
noncomputable section
open Set MeasureTheory Function

namespace InterlacingDiffusions.Analysis.C12JetsOn

variable {A : Type*} [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Set (ℝ × (ι → ℝ))} {G : A → ℝ → (ι → ℝ) → ℝ}
variable (μ : Measure A) [IsFiniteMeasure μ] (K : ∀ a, C12JetsOn V (G a)) (hV : IsOpen V)
variable (hF : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × A => G q.2 q.1.1 q.1.2) (V ×ˢ univ))
variable (ht : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × A => (K q.2).time q.1.1 q.1.2) (V ×ˢ univ))
variable (hx : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × A => (K q.2).space q.1.1 q.1.2) (V ×ˢ univ))
variable (hxx : ContinuousOn (fun q : (ℝ × (ι → ℝ)) × A => (K q.2).hessian q.1.1 q.1.2) (V ×ˢ univ))
variable (f : A → ℝ) (hf : Continuous f)

lemma weightedIntegral_partial (i : ι) {t : ℝ} {x : ι → ℝ} (hp : (t,x) ∈ V) :
    (weightedIntegral μ K f hf hV hF ht hx hxx).partial i t x =
      ∫ z, f z * (K z).partial i t x ∂μ := by
  have h := integral_partial μ (fun z => (K z).const_mul (f z)) hV
    ((hf.comp continuous_snd).continuousOn.mul hF)
    ((hf.comp continuous_snd).continuousOn.mul ht)
    ((hf.comp continuous_snd).continuousOn.smul hx)
    ((hf.comp continuous_snd).continuousOn.smul hxx) i hp
  simpa only [weightedIntegral,const_mul,«partial»,smul_apply,smul_eq_mul] using h

lemma weightedIntegral_secondPartial (i j : ι) {t : ℝ} {x : ι → ℝ} (hp : (t,x) ∈ V) :
    (weightedIntegral μ K f hf hV hF ht hx hxx).secondPartial i j t x =
      ∫ z, f z * (K z).secondPartial i j t x ∂μ := by
  have h := integral_secondPartial μ (fun z => (K z).const_mul (f z)) hV
    ((hf.comp continuous_snd).continuousOn.mul hF)
    ((hf.comp continuous_snd).continuousOn.mul ht)
    ((hf.comp continuous_snd).continuousOn.smul hx)
    ((hf.comp continuous_snd).continuousOn.smul hxx) i j hp
  simpa only [weightedIntegral,const_mul,secondPartial,smul_apply,smul_eq_mul] using h

end InterlacingDiffusions.Analysis.C12JetsOn
