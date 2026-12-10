module

public import Mathlib.Probability.Kernel.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! A measurable zero extension for kernels whose starts are confined to a
measurable carrier. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open Classical in
/-- Extend a start/time kernel by zero at real starts outside its carrier. -/
def extendStartLaw {S : Set ℝ} (K : Kernel (S × ℝ≥0) ℝ) (q : ℝ × ℝ≥0) : Measure ℝ :=
  if h : q.1 ∈ S then K (⟨q.1, h⟩, q.2) else 0

theorem extendStartLaw_measurable {S : Set ℝ} (hS : MeasurableSet S)
    (K : Kernel (S × ℝ≥0) ℝ) : Measurable (extendStartLaw K) := by
  classical
  let D : Set (ℝ × ℝ≥0) := {q | q.1 ∈ S}
  have hD : MeasurableSet D := hS.preimage measurable_fst
  let f : D → S × ℝ≥0 := fun q => (⟨q.val.1, q.property⟩, q.val.2)
  have hf : Measurable f :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk.prodMk
      (measurable_snd.comp measurable_subtype_coe)
  exact (K.measurable.comp hf).dite (g := fun _ => (0 : Measure ℝ)) measurable_const hD

/-- The real-start extension is another kernel. -/
def extendStartKernel {S : Set ℝ} (hS : MeasurableSet S) (K : Kernel (S × ℝ≥0) ℝ) :
    Kernel (ℝ × ℝ≥0) ℝ := ⟨_, extendStartLaw_measurable hS K⟩

theorem extendStartKernel_apply_of_mem {S : Set ℝ} (hS : MeasurableSet S)
    (K : Kernel (S × ℝ≥0) ℝ) (q : ℝ × ℝ≥0) (hq : q.1 ∈ S) :
    extendStartKernel hS K q = K (⟨q.1, hq⟩, q.2) := by
  change extendStartLaw K q = _
  simp only [extendStartLaw, dite_eq_left hq]

theorem extendStartKernel_apply_of_notMem {S : Set ℝ} (hS : MeasurableSet S)
    (K : Kernel (S × ℝ≥0) ℝ) (q : ℝ × ℝ≥0) (hq : q.1 ∉ S) :
    extendStartKernel hS K q = 0 := by
  change extendStartLaw K q = _
  simp only [extendStartLaw, dite_eq_right hq]

theorem extendStartKernel_mass_le_one {S : Set ℝ} (hS : MeasurableSet S)
    (K : Kernel (S × ℝ≥0) ℝ) (hK : ∀ q, K q univ ≤ 1) (q : ℝ × ℝ≥0) :
    extendStartKernel hS K q univ ≤ 1 := by
  by_cases h : q.1 ∈ S
  · exact ((congrArg (fun η : Measure ℝ => η univ)
      (extendStartKernel_apply_of_mem hS K q h)).trans_le (hK _))
  · simp [extendStartKernel_apply_of_notMem hS K q h]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
