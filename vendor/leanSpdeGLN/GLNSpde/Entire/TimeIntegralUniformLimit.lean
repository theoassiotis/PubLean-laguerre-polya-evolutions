import GLNSpde.Draft.Processes
import ISDE.Characteristic.EnhancedParticleResidual

/-! The checked ISDE uniform primitive lemma on the nonnegative time paths
used by the entire-function processes. -/

open Filter Set
open scoped Topology

namespace GLNSpde
open Draft

/-- Pass uniform convergence on a compact prefix through the canonical
time integral, using the ISDE primitive lemma for the real-time integrands. -/
theorem tendstoUniformlyOn_timeIntegral_of_eventually_continuousOn (T : Time)
    {fN : ℕ → Time → ℝ} {f : Time → ℝ}
    (h : TendstoUniformlyOn fN f atTop (Icc 0 T))
    (hN : ∀ᶠ n in atTop, ContinuousOn (fN n) (Icc 0 T))
    (hf : ContinuousOn f (Icc 0 T)) :
    TendstoUniformlyOn (fun n t => timeIntegral (fN n) t) (timeIntegral f) atTop (Icc 0 T) := by
  have hMap : MapsTo Real.toNNReal (Icc (0 : ℝ) (T : ℝ)) (Icc 0 T) :=
    fun r hr => ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hU : TendstoUniformlyOn (fun n => fN n ∘ Real.toNNReal) (f ∘ Real.toNNReal)
      atTop (Icc (0 : ℝ) (T : ℝ)) :=
    (h.comp Real.toNNReal).mono hMap
  have hNC : ∀ᶠ n in atTop, ContinuousOn (fN n ∘ Real.toNNReal) (Icc (0 : ℝ) (T : ℝ)) :=
    hN.mono fun _ hn => hn.comp continuous_real_toNNReal.continuousOn hMap
  have hC : ContinuousOn (f ∘ Real.toNNReal) (Icc (0 : ℝ) (T : ℝ)) :=
    hf.comp continuous_real_toNNReal.continuousOn hMap
  exact ISDE.uniform_integralPrimitive_of_eventually_continuousOn T hU hNC hC

end GLNSpde
