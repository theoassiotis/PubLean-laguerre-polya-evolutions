import ISDE.Finite.PositiveAndreief
import ISDE.Finite.ScalarDensityContinuity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Pointwise Chapman–Kolmogorov for the scalar transition densities of
(76)–(77), and its descending Andréief determinant form. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ISDE.Finite

open LaguerreGeneral.Internal
open InterlacingDiffusions (determinantKernel)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem measurable_scalarDensity_realStart (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    Measurable (fun yz : ℝ × ℝ => scalarAffineTransitionDensity D b t ht yz.1.toNNReal yz.2) :=
  (measurable_scalarAffineTransitionDensity D b t ht).comp
    ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)

private theorem scalarDensityProduct_integrable_and_integral (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x : ℝ≥0) (z : ℝ) :
    IntegrableOn (fun y => scalarAffineTransitionDensity D b s hs x y *
      scalarAffineTransitionDensity D b t ht y.toNNReal z) (Ioi 0) ∧
    (∫ y in Ioi (0 : ℝ), scalarAffineTransitionDensity D b s hs x y *
      scalarAffineTransitionDensity D b t ht y.toNNReal z) =
      ∫ y, scalarAffineTransitionDensity D b t ht y.toNNReal z
        ∂scalarAffineTransitionKernel D b s (x : ℝ) := by
  let μ := scalarAffineTransitionKernel D b s (x : ℝ)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let p := scalarAffineTransitionDensity D b s hs x
  let f (y : ℝ) := scalarAffineTransitionDensity D b t ht y.toNNReal z
  let q (y : ℝ) := ENNReal.ofReal (p y)
  have hμ : μ = ν.withDensity q := by
    have he : μ.restrict (Ioi 0) = μ :=
      Measure.restrict_eq_self_of_ae_mem (ae_pos_scalarAffineTransitionKernel D b x.coe_nonneg hs)
    rw [← he]
    change (scalarAffineTransitionKernel D b s (x : ℝ)).restrict (Ioi 0) = _
    rw [scalarAffineTransitionKernel_eq_withDensity D b s hs x, restrict_withDensity measurableSet_Ioi]
  have hp : Measurable p := (measurable_scalarAffineTransitionDensity D b s hs).comp
    (measurable_const.prodMk measurable_id)
  have hf : Measurable f := (measurable_scalarDensity_realStart D b t ht).comp
    (measurable_id.prodMk measurable_const)
  have hq : Measurable q := hp.ennreal_ofReal
  have hqfinite : ∀ᵐ y ∂ν, q y < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hqreal (y : ℝ) : (q y).toReal = p y :=
    ENNReal.toReal_ofReal (scalarAffineTransitionDensity_nonneg D b s hs x y)
  obtain ⟨M, _, hM⟩ := bounded_scalarAffineTransitionDensity D b t ht
  have hfint : Integrable f μ := by
    apply (integrable_const M).mono' hf.aestronglyMeasurable
    filter_upwards with y
    have hy : 0 ≤ f y := scalarAffineTransitionDensity_nonneg D b t ht y.toNNReal z
    rw [Real.norm_of_nonneg hy]
    exact hM y.toNNReal z
  change Integrable (fun y => p y * f y) ν ∧
    (∫ y, p y * f y ∂ν) = ∫ y, f y ∂μ
  rw [hμ] at hfint ⊢
  refine ⟨?_, ?_⟩
  · simpa only [hqreal, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' hq hqfinite).mp hfint
  · symm
    simpa only [hqreal, smul_eq_mul] using integral_withDensity_eq_integral_toReal_smul hq hqfinite f

/-- The product of two scalar densities, integrated in the intermediate
positive state, has a finite absolute integral. -/
theorem integrableOn_scalarAffineTransitionDensity_mul (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x : ℝ≥0) (z : ℝ) :
    IntegrableOn (fun y => scalarAffineTransitionDensity D b s hs x y *
      scalarAffineTransitionDensity D b t ht y.toNNReal z) (Ioi 0) :=
  (scalarDensityProduct_integrable_and_integral D b s t hs ht x z).1

/-- The continuous positive-endpoint versions of the actual scalar
densities compose pointwise in time. -/
theorem scalarAffineTransitionDensity_comp (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x : ℝ≥0) (z : ℝ) (hz : 0 < z) :
    (∫ y in Ioi (0 : ℝ), scalarAffineTransitionDensity D b s hs x y *
      scalarAffineTransitionDensity D b t ht y.toNNReal z) =
      scalarAffineTransitionDensity D b (s + t) (add_pos hs ht) x z := by
  let μ := scalarAffineTransitionKernel D b s (x : ℝ)
  let p (y z : ℝ) := scalarAffineTransitionDensity D b t ht y.toNNReal z
  let F (z : ℝ) := ∫ y, p y z ∂μ
  let Q (z : ℝ) := ∫⁻ y, ENNReal.ofReal (p y z) ∂μ
  let G := scalarAffineTransitionDensity D b (s + t) (add_pos hs ht) x
  have hp : Measurable (fun yz : ℝ × ℝ => p yz.1 yz.2) :=
    measurable_scalarDensity_realStart D b t ht
  have hQ : Measurable Q := hp.ennreal_ofReal.lintegral_prod_left' (μ := μ)
  have hG : Measurable G :=
    (measurable_scalarAffineTransitionDensity D b (s + t) (add_pos hs ht)).comp
      (measurable_const.prodMk measurable_id)
  have hMix : scalarAffineTransitionKernel D b (s + t) (x : ℝ) = volume.withDensity Q := by
    ext A hA
    rw [scalarAffineTransitionKernel_add, Kernel.comp_apply' _ _ _ hA, withDensity_apply _ hA]
    change (∫⁻ y, scalarAffineTransitionKernel D b t y A ∂μ) = ∫⁻ z in A, Q z
    have hSection : (fun y => scalarAffineTransitionKernel D b t y A) =ᵐ[μ]
        fun y => ∫⁻ z in A, ENNReal.ofReal (p y z) := by
      filter_upwards [ae_pos_scalarAffineTransitionKernel D b x.coe_nonneg hs] with y hy
      calc
        scalarAffineTransitionKernel D b t y A =
            scalarAffineTransitionKernel D b t (y.toNNReal : ℝ) A := by
          rw [Real.coe_toNNReal y hy.le]
        _ = _ := by
          rw [scalarAffineTransitionKernel_eq_withDensity D b t ht y.toNNReal, withDensity_apply _ hA]
    rw [lintegral_congr_ae hSection]
    exact lintegral_lintegral_swap hp.ennreal_ofReal.aemeasurable
  have he₀ : Q =ᵐ[volume] fun z => ENNReal.ofReal (G z) :=
    (withDensity_eq_iff_of_sigmaFinite hQ.aemeasurable hG.ennreal_ofReal.aemeasurable).mp
      (hMix.symm.trans (scalarAffineTransitionKernel_eq_withDensity D b (s + t) (add_pos hs ht) x))
  obtain ⟨M, _, hM⟩ := bounded_scalarAffineTransitionDensity D b t ht
  have hpz (z : ℝ) : Measurable (fun y => p y z) := hp.comp (measurable_id.prodMk measurable_const)
  have hpn (y z : ℝ) : 0 ≤ p y z := scalarAffineTransitionDensity_nonneg D b t ht y.toNNReal z
  have hInt (z : ℝ) : Integrable (fun y => p y z) μ := by
    apply (integrable_const M).mono' (hpz z).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (hpn y z)]
    exact hM y.toNNReal z
  have hFR (z : ℝ) : ENNReal.ofReal (F z) = Q z :=
    ofReal_integral_eq_lintegral_ofReal (hInt z) (Eventually.of_forall fun y => hpn y z)
  have he : F =ᵐ[(volume : Measure ℝ)] G := by
    filter_upwards [he₀] with y hy
    change Q y = ENNReal.ofReal (G y) at hy
    rw [← hFR y] at hy
    have hFn : 0 ≤ F y := integral_nonneg fun u => hpn u y
    have hGn : 0 ≤ G y := scalarAffineTransitionDensity_nonneg D b (s + t) (add_pos hs ht) x y
    simpa only [ENNReal.toReal_ofReal hFn, ENNReal.toReal_ofReal hGn] using congrArg ENNReal.toReal hy
  have hFc : ContinuousOn F (Ioi 0) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun r : Ioi (0 : ℝ) => ∫ y, p y r ∂μ)
    apply continuous_of_dominated (bound := fun _ => M)
    · intro r
      exact (hpz r).aestronglyMeasurable
    · intro r
      exact Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hpn y r)]
        exact hM y.toNNReal r
    · exact integrable_const _
    · exact Eventually.of_forall fun y =>
        (continuous_scalarAffineTransitionDensity_positive D b t ht).comp
          (continuous_const.prodMk continuous_id)
  have hGc : ContinuousOn G (Ioi 0) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_scalarAffineTransitionDensity_positive D b (s + t) (add_pos hs ht)).comp
      (continuous_const.prodMk continuous_id)
  have hzEq : F z = G z :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae he) isOpen_Ioi hFc hGc hz
  exact (scalarDensityProduct_integrable_and_integral D b s t hs ht x z).2.trans hzEq

/-- Signed determinant composition on the descending positive chamber,
with integrability in the intermediate row. -/
theorem scalarAffineDeterminant_comp (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) {n : ℕ}
    (x z : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hz : ∀ j, 0 < z j) :
    let pₛ (a y : ℝ) := scalarAffineTransitionDensity D b s hs a.toNNReal y
    let pₜ (a y : ℝ) := scalarAffineTransitionDensity D b t ht a.toNNReal y
    let pSum (a y : ℝ) := scalarAffineTransitionDensity D b (s + t) (add_pos hs ht) a.toNNReal y
    Integrable (fun y => determinantKernel pₛ x y * determinantKernel pₜ y z)
      (positiveChamberLebesgue n) ∧
    (∫ y, determinantKernel pₛ x y * determinantKernel pₜ y z ∂positiveChamberLebesgue n) =
      determinantKernel pSum x z := by
  let pₛ (a y : ℝ) := scalarAffineTransitionDensity D b s hs a.toNNReal y
  let pₜ (a y : ℝ) := scalarAffineTransitionDensity D b t ht a.toNNReal y
  let pSum (a y : ℝ) := scalarAffineTransitionDensity D b (s + t) (add_pos hs ht) a.toNNReal y
  let xNonneg (i : Fin n) : ℝ≥0 := ⟨x i, hx i⟩
  let f (i : Fin n) (a : ℝ) := scalarAffineTransitionDensity D b s hs (xNonneg i) a
  let g (j : Fin n) (a : ℝ) := pₜ a (z j)
  have hxNNReal (i : Fin n) : (x i).toNNReal = xNonneg i :=
    NNReal.eq (Real.coe_toNNReal _ (hx i))
  have hfg (i j : Fin n) : Integrable (fun a => f i a * g j a) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_scalarAffineTransitionDensity_mul D b s t hs ht (xNonneg i) (z j)
  have hFirst (y : Fin n → ℝ) : determinantKernel pₛ x y =
      (Matrix.of (fun i j => f i (y j))).det := by
    simp only [determinantKernel, pₛ, f, hxNNReal]
  have hSecond (y : Fin n → ℝ) : determinantKernel pₜ y z =
      (Matrix.of (fun i j => g i (y j))).det := by
    rw [determinantKernel, ← Matrix.det_transpose]
    rfl
  change Integrable (fun y => determinantKernel pₛ x y * determinantKernel pₜ y z)
      (positiveChamberLebesgue n) ∧
    (∫ y, determinantKernel pₛ x y * determinantKernel pₜ y z ∂positiveChamberLebesgue n) =
      determinantKernel pSum x z
  simp only [hFirst, hSecond]
  refine ⟨integrable_positiveAndreief f g hfg, ?_⟩
  rw [integral_positiveAndreief f g hfg, determinantKernel]
  congr 1
  ext i j
  simp only [Matrix.of_apply, pSum, hxNNReal]
  exact scalarAffineTransitionDensity_comp D b s t hs ht (xNonneg i) (z j) (hz j)

/-- The exact Chapman–Kolmogorov integral for the signed scalar
transition determinants. -/
theorem integral_scalarAffineDeterminant_comp (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) {n : ℕ}
    (x z : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hz : ∀ j, 0 < z j) :
    let pₛ (a y : ℝ) := scalarAffineTransitionDensity D b s hs a.toNNReal y
    let pₜ (a y : ℝ) := scalarAffineTransitionDensity D b t ht a.toNNReal y
    let pSum (a y : ℝ) := scalarAffineTransitionDensity D b (s + t) (add_pos hs ht) a.toNNReal y
    (∫ y, determinantKernel pₛ x y * determinantKernel pₜ y z ∂positiveChamberLebesgue n) =
      determinantKernel pSum x z :=
  (scalarAffineDeterminant_comp D b s t hs ht x z hx hz).2

end ISDE.Finite
