module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Prod

/-! Tensor products of real bounded continuous tests determine a finite
measure on the plane. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal

namespace InterlacingDiffusions

/-- Equality on products of bounded continuous tests determines a finite
measure of two real variables. -/
theorem measure_ext_of_integral_product_tests
    (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (f g : ℝ →ᵇ ℝ), (∫ z, f z.1 * g z.2 ∂μ) = ∫ z, f z.1 * g z.2 ∂ν) :
    μ = ν := by
  apply Measure.ext_prod
  intro S T hS hT
  let N (θ : Measure (ℝ × ℝ)) : Measure ℝ :=
    Measure.map Prod.snd (θ.restrict (S ×ˢ (univ : Set ℝ)))
  have hNfin (θ : Measure (ℝ × ℝ)) [IsFiniteMeasure θ] : IsFiniteMeasure (N θ) := by
    dsimp only [N]
    infer_instance
  let : IsFiniteMeasure (N μ) := hNfin μ
  let : IsFiniteMeasure (N ν) := hNfin ν
  have hN : N μ = N ν := by
    apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
    intro g
    let G : ℝ →ᵇ ℝ := g.toReal.toBoundedContinuousFunction
    let d (z : ℝ × ℝ) : ℝ := G z.2
    have hd : Measurable d := G.continuous.measurable.comp measurable_snd
    have hd₀ (z : ℝ × ℝ) : 0 ≤ d z := by
      simp [d, G]
    have hdi (θ : Measure (ℝ × ℝ)) [IsFiniteMeasure θ] : Integrable d θ :=
      (G.compContinuous ⟨Prod.snd, continuous_snd⟩).integrable θ
    let M (θ : Measure (ℝ × ℝ)) : Measure ℝ :=
      Measure.map Prod.fst (θ.withDensity (fun z => ENNReal.ofReal (d z)))
    have hMfin (θ : Measure (ℝ × ℝ)) [IsFiniteMeasure θ] : IsFiniteMeasure (M θ) := by
      let : IsFiniteMeasure (θ.withDensity (fun z => ENNReal.ofReal (d z))) :=
        isFiniteMeasure_withDensity_ofReal (hdi θ).hasFiniteIntegral
      dsimp only [M]
      infer_instance
    let : IsFiniteMeasure (M μ) := hMfin μ
    let : IsFiniteMeasure (M ν) := hMfin ν
    have hMint (θ : Measure (ℝ × ℝ)) (f : C_c(ℝ, ℝ)) :
        (∫ x, f x ∂M θ) = ∫ z, f z.1 * G z.2 ∂θ := by
      dsimp only [M]
      rw [integral_map (f := fun x : ℝ => f x) measurable_fst.aemeasurable
          f.continuous.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change (ENNReal.ofReal (d z)).toReal * f z.1 = f z.1 * G z.2
        rw [ENNReal.toReal_ofReal (hd₀ z), mul_comm]
    have hM : M μ = M ν := by
      apply Measure.ext_of_integral_eq_on_compactlySupported
      intro f
      rw [hMint, hMint]
      exact h f.toBoundedContinuousFunction G
    have hMN (θ : Measure (ℝ × ℝ)) [IsFiniteMeasure θ] :
        M θ S = ENNReal.ofReal (∫ y, (g y : ℝ) ∂N θ) := by
      have hpre : Prod.fst ⁻¹' S = S ×ˢ (univ : Set ℝ) := by
        ext z
        simp
      have hcar := hS.prod (MeasurableSet.univ : MeasurableSet (univ : Set ℝ))
      dsimp only [M, N]
      rw [Measure.map_apply measurable_fst hS, hpre, withDensity_apply _ hcar,
        integral_map (f := fun y : ℝ => (g y : ℝ)) measurable_snd.aemeasurable
          ((NNReal.continuous_coe.comp g.continuous).aestronglyMeasurable)]
      have hgEq (z : ℝ × ℝ) : (g z.2 : ℝ) = d z := by simp [d, G]
      simp_rw [hgEq]
      change (∫⁻ z in S ×ˢ (univ : Set ℝ), ENNReal.ofReal (d z) ∂θ) =
        ENNReal.ofReal (∫ z in S ×ˢ (univ : Set ℝ), d z ∂θ)
      rw [ofReal_integral_eq_lintegral_ofReal (hdi _) (Eventually.of_forall hd₀)]
    have hEq := congrArg (fun θ : Measure ℝ => θ S) hM
    rw [hMN μ, hMN ν] at hEq
    have hμ : 0 ≤ ∫ y, (g y : ℝ) ∂N μ := integral_nonneg fun y => (g y).coe_nonneg
    have hν : 0 ≤ ∫ y, (g y : ℝ) ∂N ν := integral_nonneg fun y => (g y).coe_nonneg
    simpa only [ENNReal.toReal_ofReal hμ, ENNReal.toReal_ofReal hν] using
      congrArg ENNReal.toReal hEq
  have hNapply (θ : Measure (ℝ × ℝ)) : N θ T = θ (S ×ˢ T) := by
    dsimp only [N]
    rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply (measurable_snd hT)]
    congr 1
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true]
    exact and_comm
  exact (hNapply μ).symm.trans ((congrArg (fun θ : Measure ℝ => θ T) hN).trans (hNapply ν))

end InterlacingDiffusions
