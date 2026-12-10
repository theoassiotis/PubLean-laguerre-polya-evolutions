module

public import LaguerreEvolution.Internal.LinearODE
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Forward-time linear ODE uniqueness. These are ordinary analytic lemmas;
they do not construct a stochastic process or assert a Dynkin formula. -/

public section

open Set MeasureTheory

namespace LaguerreGeneral.Internal

lemma continuous_linearExponentialFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (v : E) : Continuous (linearExponentialFlow A v) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_linearExponentialFlow A v t).continuousAt

lemma linearODE_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (f g : ℝ → E) (T : ℝ)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hf' : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (A (f t)) (Ici t) t)
    (hg' : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (A (g t)) (Ici t) t)
    (h0 : f 0 = g 0) : EqOn f g (Icc 0 T) := by
  exact ODE_solution_unique (v := fun _ z => A z) (fun _ => A.lipschitzWith)
    hf hf' hg hg' h0

lemma linearExponentialFlow_unique_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (v : E) (g : ℝ → E) (T : ℝ)
    (h0 : g 0 = v) (hg : ContinuousOn g (Icc 0 T))
    (hg' : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (A (g t)) (Ici t) t) :
    EqOn g (linearExponentialFlow A v) (Icc 0 T) := by
  exact linearODE_eqOn_Icc A g (linearExponentialFlow A v) T hg
    (continuous_linearExponentialFlow A v).continuousOn hg'
    (fun t _ => (hasDerivAt_linearExponentialFlow A v t).hasDerivWithinAt)
    (h0.trans (linearExponentialFlow_zero A v).symm)

lemma linearExponentialFlow_unique_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (v : E) (g : ℝ → E)
    (h0 : g 0 = v) (hg : ContinuousOn g (Ici 0))
    (hg' : ∀ t ∈ Ici 0, HasDerivWithinAt g (A (g t)) (Ici t) t) :
    EqOn g (linearExponentialFlow A v) (Ici 0) := by
  intro T hT
  exact linearExponentialFlow_unique_Icc A v g T h0 (hg.mono Icc_subset_Ici_self)
    (fun t ht => hg' t ht.1) ⟨hT, le_rfl⟩

set_option backward.isDefEq.respectTransparency false in
lemma hasDerivWithinAt_of_linear_integral_eq_Ici
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (v : E) (g : ℝ → E)
    (hg : ContinuousOn g (Ici 0))
    (heq : ∀ t ∈ Ici 0, g t = v + ∫ s in (0 : ℝ)..t, A (g s))
    (t : ℝ) (ht : t ∈ Ici 0) : HasDerivWithinAt g (A (g t)) (Ici t) t := by
  have hc : ContinuousOn (fun s => A (g s)) (Ici 0) := A.continuous.comp_continuousOn hg
  have hi : IntervalIntegrable (fun s => A (g s)) volume 0 t :=
    (hc.mono (by simpa only [uIcc_of_le ht] using Icc_subset_Ici_self)).intervalIntegrable
  have hd : HasDerivWithinAt (fun u => v + ∫ s in (0 : ℝ)..u, A (g s))
      (A (g t)) (Ici t) t := by
    have hct := hc.mono (Ici_subset_Ici.mpr ht)
    have hco := hc.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))
    exact (intervalIntegral.integral_hasDerivWithinAt_right hi
      (hco.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t) ((hct t (le_refl t)).mono Ioi_subset_Ici_self)).const_add v
  exact hd.congr (fun u hu => heq u (ht.trans hu)) (heq t ht)

lemma linearExponentialFlow_unique_of_integral_eq_Ici
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (v : E) (g : ℝ → E)
    (hg : ContinuousOn g (Ici 0))
    (heq : ∀ t ∈ Ici 0, g t = v + ∫ s in (0 : ℝ)..t, A (g s)) :
    EqOn g (linearExponentialFlow A v) (Ici 0) := by
  apply linearExponentialFlow_unique_Ici A v g
  · simpa only [intervalIntegral.integral_same, add_zero] using heq 0 (le_refl 0)
  · exact hg
  · exact hasDerivWithinAt_of_linear_integral_eq_Ici A v g hg heq

end LaguerreGeneral.Internal
