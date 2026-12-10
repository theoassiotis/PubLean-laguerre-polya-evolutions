module

public import GLNSpde.Finite.StrictOrbitalLink
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Extend the actual analytic finite intertwining to the closed Haar links. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction

namespace GLNSpde
open Draft

section KernelComposition
variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace D]

private theorem bind_map_of_kernel_preserving (μ : Measure A) (K : Kernel A B)
    (L : Kernel C D) {f : A → C} {g : B → D} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, L (f x) = (K x).map g) :
    (μ.map f).bind L = (μ.bind K).map g := by
  rw [Measure.bind_map hf.aemeasurable L.aemeasurable, Measure.map_bind K.aemeasurable hg.aemeasurable]
  exact Measure.bind_congr_right (ae_of_all _ h)

end KernelComposition

section ContinuousComposition
variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [BorelSpace A] [BorelSpace B] [BorelSpace C]

private theorem continuous_kernelComp_integral (K : Kernel A B) (L : Kernel B C)
    [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Continuous fun a => (K a).toProbabilityMeasure)
    (hL : Continuous fun b => (L b).toProbabilityMeasure) (f : C →ᵇ ℝ) :
    Continuous (fun a => ∫ z, f z ∂(L ∘ₖ K) a) := by
  let g (b : B) := ∫ z, f z ∂L b
  have hg : Continuous g := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hL
  have hbound (b : B) : ‖g b‖ ≤ ‖f‖ := by
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun z => f.norm_coe_le_norm z)).trans_eq (by simp)
  let gb := BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * ‖f‖)
    (fun x y => (dist_le_norm_add_norm (g x) (g y)).trans
      ((add_le_add (hbound x) (hbound y)).trans_eq (by ring)))
  have hc : Continuous (fun a => ∫ b, gb b ∂K a) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction gb).comp hK
  apply hc.congr
  intro a
  have hf : Integrable f ((L ∘ₖ K) a) :=
    (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun z => f.norm_coe_le_norm z)
  exact (Kernel.integral_comp hf).symm

end ContinuousComposition

/-- The source analytic identity agrees with the actual closed compositions
on strict positive starts. Weak continuity then extends it to every weakly
ordered nonnegative starting row, including all repeated and zero entries. -/
theorem glClosedOrbital_intertwining_of_strict (θ : ℝ) (k : ℕ) (t : Time)
    (P : Kernel (WPlus (k + 2)) (WPlus (k + 2)))
    (Q : Kernel (WPlus (k + 1)) (WPlus (k + 1)))
    [IsMarkovKernel P] [IsMarkovKernel Q]
    (hP : Continuous fun x => (P x).toProbabilityMeasure)
    (hQ : Continuous fun x => (Q x).toProbabilityMeasure)
    (hPs : ∀ x : StrictWPlus (k + 2), P x.val = (glStrictDoobKernel θ (k + 2) t x).map Subtype.val)
    (hQs : ∀ x : StrictWPlus (k + 1), Q x.val = (glStrictDoobKernel θ (k + 1) t x).map Subtype.val)
    (hd : DenseRange (Subtype.val : StrictWPlus (k + 2) → WPlus (k + 2))) :
    glClosedOrbitalLink k ∘ₖ P = Q ∘ₖ glClosedOrbitalLink k := by
  let L := glClosedOrbitalLink k
  let Ps := glStrictDoobKernel θ (k + 2) t
  let Qs := glStrictDoobKernel θ (k + 1) t
  let Ls := glStrictLink (k + 1)
  have hstrict (x : StrictWPlus (k + 2)) : (L ∘ₖ P) x.val = (Q ∘ₖ L) x.val := by
    have hL (a : StrictWPlus (k + 2)) : L a.val = (Ls a).map Subtype.val :=
      (glStrictLink_eq_closedOrbital k a).symm
    rw [Kernel.comp_apply, Kernel.comp_apply, hPs, hL]
    calc
      _ = ((Ps x).bind Ls).map Subtype.val :=
        bind_map_of_kernel_preserving _ Ls L measurable_subtype_coe measurable_subtype_coe hL
      _ = ((Ls x).bind Qs).map Subtype.val := by
        exact congrArg (fun K : Kernel (StrictWPlus (k + 2)) (StrictWPlus (k + 1)) =>
          (K x).map Subtype.val) (glStrictKernel_intertwining θ (k + 1) t)
      _ = _ := (bind_map_of_kernel_preserving _ Qs Q measurable_subtype_coe measurable_subtype_coe hQs).symm
  ext1 a
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hcont := continuous_glClosedOrbitalLink k
  have hf := hd.equalizer (continuous_kernelComp_integral P L hP hcont f)
    (continuous_kernelComp_integral L Q hcont hQ f)
    (funext fun x => congrArg (fun m : Measure (WPlus (k + 1)) => ∫ w, f w ∂m) (hstrict x))
  exact congrFun hf a

end GLNSpde
