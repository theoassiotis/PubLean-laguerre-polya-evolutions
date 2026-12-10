module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic

/-! Multiplication by a measurable indicator as a contraction on real L². -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace LaguerreGeneral.Internal

noncomputable def realL2Indicator {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Set α) (hs : MeasurableSet s) : (α →₂[μ] ℝ) →L[ℝ] (α →₂[μ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).indicator hs.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp g).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f))
            (((Lp.memLp g).indicator hs.nullMeasurableSet).toLp (s.indicator g))] with a hfg hf hg hadd hout
        simp only [Pi.add_apply] at hadd hout
        rw [hfg, hout, hf, hg]
        by_cases ha : a ∈ s
        · simpa only [indicator_of_mem ha] using hadd
        · simp only [indicator_of_notMem ha, add_zero]
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).indicator hs.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f))]
            with a hcf hf hsmul hout
        simp only [Pi.smul_apply, smul_eq_mul] at hsmul hout
        rw [hcf, hout, hf]
        by_cases ha : a ∈ s <;> simp [ha, hsmul] }
    1 (by
      intro f
      change ‖((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_indicator_le f hs.nullMeasurableSet))

lemma realL2Indicator_coeFn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Set α) (hs : MeasurableSet s) (f : α →₂[μ] ℝ) :
    (realL2Indicator s hs f : α → ℝ) =ᵐ[μ] s.indicator f :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp

lemma realL2Indicator_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Set α) (hs : MeasurableSet s) (f : α →₂[μ] ℝ) :
    ‖realL2Indicator s hs f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_indicator_le f hs.nullMeasurableSet)

lemma realL2Indicator_inter {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s r : Set α) (hs : MeasurableSet s) (hr : MeasurableSet r) (f : α →₂[μ] ℝ) :
    realL2Indicator s hs (realL2Indicator r hr f) = realL2Indicator (s ∩ r) (hs.inter hr) f := by
  apply Lp.ext
  filter_upwards [realL2Indicator_coeFn s hs (realL2Indicator r hr f),
    realL2Indicator_coeFn r hr f, realL2Indicator_coeFn (s ∩ r) (hs.inter hr) f]
      with a hs' hr' hsr
  rw [hs', hsr]
  by_cases has : a ∈ s <;> by_cases har : a ∈ r <;> simp [has, har, hr']

end LaguerreGeneral.Internal
