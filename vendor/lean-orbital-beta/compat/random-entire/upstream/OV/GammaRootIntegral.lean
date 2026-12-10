module

public import OV.GammaRootChangeVariables
public import OV.FiniteProductDensity

/-! # An exact integral formula for the actual Dixon–Anderson kernel

This is the augmented (roots,total Gamma mass) density formula. The change
of variables, normalizations and agreement with the existing kernel are proved.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

theorem integrable_gammaPDFReal (θ : ℝ) (hθ : 0 < θ) :
    Integrable (gammaPDFReal θ 1) (volume : Measure ℝ) := by
  constructor
  · exact (measurable_gammaPDFReal θ 1).aestronglyMeasurable
  · apply (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (gammaPDFReal_nonneg hθ (by norm_num)))).mpr
    change (∫⁻ u : ℝ, gammaPDF θ 1 u) < ∞
    rw [lintegral_gammaPDF_eq_one hθ (by norm_num)]
    exact ENNReal.one_lt_top

theorem gammaVector_density (N : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    gammaVector N θ = (volume : Measure (Fin (N + 1) → ℝ)).withDensity
      (fun u => ENNReal.ofReal (∏ j, gammaPDFReal θ 1 (u j))) := by
  exact OV.finiteProduct_withDensity (fun _ : Fin (N + 1) => gammaPDFReal θ 1)
    (fun _ => integrable_gammaPDFReal θ hθ) (fun _ => gammaPDFReal_nonneg hθ (by norm_num))

/-- The actual root kernel has this integral representation. The displayed test
function is Borel measurable; no boundary or consistency input is used. -/
theorem lintegral_dixonAndersonKernel_augmented {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x) (f : (Fin N → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x.x ∂dixonAndersonKernel N θ hθ y =
      ∫⁻ r in GammaRootDomain y,
        ENNReal.ofReal (r (Fin.last N) ^ N *
          |(Matrix.vandermonde (fun i : Fin N => r i.castSucc)).det| /
            |(Matrix.vandermonde y.x).det|) *
          (ENNReal.ofReal (∏ j, gammaPDFReal θ 1 (gammaRootMap y.x r j)) *
            f (fun i : Fin N => r i.castSucc)) := by
  have hm : Measurable (fun u : Fin (N + 1) → ℝ => interlacingRoots y (normalizeGammaVector u)) :=
    (measurable_interlacingRoots N).comp (measurable_const.prodMk (measurable_normalizeGammaVector N))
  have hpdf : Measurable (fun u : Fin (N + 1) → ℝ =>
      ENNReal.ofReal (∏ j, gammaPDFReal θ 1 (u j))) := by
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_prod _ (fun j _ => (measurable_gammaPDFReal θ 1).comp (measurable_pi_apply j))
  have hpos : MeasurableSet {u : Fin (N + 1) → ℝ | ∀ j, 0 < u j} := by
    simpa only [ofPred_forall] using MeasurableSet.iInter
      (fun j => measurableSet_lt measurable_const (measurable_pi_apply j))
  rw [dixonAndersonKernel_gamma_sampling]
  have htst : Measurable (fun x : Tuple N => f x.x) := hf.comp Tuple.measurable_x
  rw [lintegral_map htst hm]
  calc
    _ = ∫⁻ u in {u : Fin (N + 1) → ℝ | ∀ j, 0 < u j},
        f (interlacingRoots y (normalizeGammaVector u)).x ∂gammaVector N θ := by
      have hrest : (gammaVector N θ).restrict
          {u : Fin (N + 1) → ℝ | ∀ j, 0 < u j} = gammaVector N θ :=
        Measure.restrict_eq_self_of_ae_mem (gammaVector_ae_pos N hθ)
      exact congrArg (fun μ : Measure (Fin (N + 1) → ℝ) =>
        ∫⁻ u, f (interlacingRoots y (normalizeGammaVector u)).x ∂μ) hrest.symm
    _ = ∫⁻ u in {u : Fin (N + 1) → ℝ | ∀ j, 0 < u j},
        ENNReal.ofReal (∏ j, gammaPDFReal θ 1 (u j)) *
          f (interlacingRoots y (normalizeGammaVector u)).x := by
      rw [gammaVector_density N θ hθ]
      exact setLIntegral_withDensity_eq_setLIntegral_mul _ hpdf (hf.comp (Tuple.measurable_x.comp hm)) hpos
    _ = _ := by
      rw [lintegral_gammaRootMap y hy]
      apply setLIntegral_congr_fun (isOpen_gammaRootDomain y).measurableSet
      intro r hr
      dsimp only
      have he := gammaRootInverse_map y hy r hr
      have hx : (interlacingRoots y (normalizeGammaVector (gammaRootMap y.x r))).x =
          fun i : Fin N => r i.castSucc := by
        funext i
        have hh := congrFun he i.castSucc
        simpa only [gammaRootInverse, Fin.snoc_castSucc] using hh
      rw [hx]

end OV.Orbital
