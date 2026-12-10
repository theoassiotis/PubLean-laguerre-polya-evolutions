module

public import HuaPickrell.InteriorSemigroup
public import HuaPickrell.ScalarIntertwining
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! Pointwise scalar density composition from the Markov semigroup law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace HuaPickrell

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A fixed-time upper bound independent of the start and target suffices to
upgrade the scalar Chapman–Kolmogorov identity from measures to densities. -/
theorem scalarDensityComposition_of_uniform_bound
    {b : ℝ → ℝ} {S : MarkovSemigroup ℝ} {p : TransitionDensity} (hS : IsScalarDiffusion.{u} b S p)
    (hBound : ∀ t : Time, 0 < t → ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, p t x y ≤ C) :
    ScalarDensityComposition p := by
  intro t u ht hu x z
  have htu : 0 < t + u := by positivity
  obtain ⟨C, hC, hb⟩ := hBound u hu
  have htI := (transitionDensity_integrable_mass hS ht x).1
  have hNon (v : Time) (hv : 0 < v) (a b : ℝ) : 0 ≤ p v a b :=
    (hS.2.2 v hv a).1 b
  have hMeas (v : Time) (hv : 0 < v) :
      Measurable (Function.uncurry (fun a b => ENNReal.ofReal (p v a b))) :=
    (hS.2.1 v hv).measurable.ennreal_ofReal
  have hMeasP (v : Time) (hv : 0 < v) (a z : ℝ) :
      Continuous (fun y => p v a y) ∧ Continuous (fun y => p v y z) :=
    ⟨(hS.2.1 v hv).comp (continuous_const.prodMk continuous_id),
      (hS.2.1 v hv).comp (continuous_id.prodMk continuous_const)⟩
  let g := fun z : ℝ => ∫ y, p t x y * p u y z
  have hProd (z : ℝ) : Integrable (fun y => p t x y * p u y z) volume := by
    apply (htI.const_mul C).mono' (α := ℝ) (β := ℝ)
      (((hMeasP t ht x z).1.mul (hMeasP u hu x z).2).aestronglyMeasurable)
    filter_upwards [] with y
    change ‖p t x y * p u y z‖ ≤ C * p t x y
    rw [Real.norm_of_nonneg (mul_nonneg (hNon t ht x y) (hNon u hu y z))]
    exact (mul_le_mul_of_nonneg_left (hb y z) (hNon t ht x y)).trans_eq (mul_comm _ _)
  refine ⟨hProd z, ?_⟩
  have hg (z : ℝ) : 0 ≤ g z :=
    integral_nonneg fun y => mul_nonneg (hNon t ht x y) (hNon u hu y z)
  have hgCont : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro z
    change Tendsto (fun z => ∫ y, p t x y * p u y z) (𝓝 z) (𝓝 (∫ y, p t x y * p u y z))
    apply tendsto_integral_filter_of_dominated_convergence (fun y => C * p t x y)
      (Eventually.of_forall fun z => (hProd z).aestronglyMeasurable)
    · exact Eventually.of_forall fun z => Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (hNon t ht x y) (hNon u hu y z)), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hb y z) (hNon t ht x y)
    · exact htI.const_mul C
    · exact Eventually.of_forall fun y =>
        (((hMeasP u hu y z).1).const_mul (p t x y)).continuousAt.tendsto
  have hKernel (v : Time) (hv : 0 < v) :
      S.kernel v = InterlacingDiffusions.densityKernel volume
        (fun a b => ENNReal.ofReal (p v a b)) := by
    ext a : 1
    rw [InterlacingDiffusions.densityKernel_apply _ (hMeas v hv)]
    exact (hS.2.2 v hv a).2
  have hK := S.add t u
  rw [hKernel (t + u) htu, hKernel t ht, hKernel u hu,
    InterlacingDiffusions.densityKernel_comp _ _ (hMeas t ht) (hMeas u hu)] at hK
  have hLn (z : ℝ) : (∫⁻ y, ENNReal.ofReal (p t x y) * ENNReal.ofReal (p u y z)) =
      ENNReal.ofReal (g z) := by
    simp_rw [← ENNReal.ofReal_mul (hNon t ht x _)]
    exact (ofReal_integral_eq_lintegral_ofReal (hProd z)
      (Eventually.of_forall fun y => mul_nonneg (hNon t ht x y) (hNon u hu y z))).symm
  have hMm : Measurable (Function.uncurry (fun x z : ℝ => ∫⁻ y,
      ENNReal.ofReal (p t x y) * ENNReal.ofReal (p u y z))) := by
    have hpair :
        Measurable (fun q : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal (p t q.1.1 q.2) * ENNReal.ofReal (p u q.2 q.1.2)) :=
      ((hMeas t ht).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((hMeas u hu).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact hpair.lintegral_prod_right
  have hMd := congrArg (fun (K : Kernel ℝ ℝ) => K x) hK
  rw [InterlacingDiffusions.densityKernel_apply _ (hMeas (t + u) htu),
    InterlacingDiffusions.densityKernel_apply _ hMm] at hMd
  simp_rw [hLn] at hMd
  have he : (fun z => ENNReal.ofReal (p (t + u) x z)) =ᵐ[volume]
      fun z => ENNReal.ofReal (g z) :=
    (withDensity_eq_iff_of_sigmaFinite
      (hMeasP (t + u) htu x z).1.measurable.ennreal_ofReal.aemeasurable
      hgCont.measurable.ennreal_ofReal.aemeasurable).mp hMd
  have hAE : p (t + u) x =ᵐ[volume] g := by
    filter_upwards [he] with z hz
    exact (ENNReal.ofReal_eq_ofReal_iff (hNon (t + u) htu x z) (hg z)).mp hz
  exact (congrFun (Measure.eq_of_ae_eq hAE (hMeasP (t + u) htu x z).1 hgCont) z).symm

end HuaPickrell
