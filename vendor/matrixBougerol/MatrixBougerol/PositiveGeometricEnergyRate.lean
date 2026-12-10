module

public import MatrixBougerol.PositiveGeometricEnergyMartingale

/-! Almost-sure continuous-time logarithmic rate of an actual positive
geometric energy. The martingale part and its moment estimates are derived
from the genuine source SDE; no logarithmic limit or Brownian replacement is
assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace MatrixBougerol.PositiveGeometricEnergy

/-- The exact logarithmic growth rate of a continuous positive actual scalar
SDE with drift `a R` and quadratic energy `2 R²`. -/
theorem positive_geometric_log_rate
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (a : ℝ) (R : ℝ≥0 → Ω → ℝ) (hRa : StronglyAdapted ℱ R)
    (hRc : ∀ᵐ ω ∂P, Continuous (fun t => R t ω))
    (q : α → ℝ≥0 → Ω → ℝ) (hqa : ∀ j, StronglyAdapted ℱ (q j))
    (hqc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => q j t ω))
    (hRI : ∀ T, (fun ω => R T ω-R 0 ω-
      ∫ r in Ioc (0:ℝ) (T:ℝ), a*R r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (q j) (hqa j) (hqc j) T ω)
    (hpos : ∀ᵐ ω ∂P, ∀ t, 0 < R t ω)
    (henergy : ∀ᵐ ω ∂P, ∀ t, ∑ j, q j t ω*q j t ω=2*(R t ω)^2) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => Real.log (R t ω)/(t:ℝ)) atTop (𝓝 (a-1)) := by
  obtain ⟨hLa,hLc,_hEnergy,hBound,hLog⟩ := positive_geometric_log_representation
    B hB ℱ hBa hind hcross hjoint a R hRa hRc q hqa hqc hRI hpos henergy
  let L := fun j t ω => q j t ω/R t ω
  let C : ℝ≥0 := ⟨Real.sqrt 2,Real.sqrt_nonneg 2⟩
  let U := fun t ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (L j) (hLa j) (hLc j) t ω
  obtain ⟨_hUa,hU,hUc,hU2,hUE⟩ := bounded_canonical_sum_spec B hB ℱ hBa hind L hLa hLc C hBound
  have hsub := MartingaleSublinear.martingale_sublinear_of_linear_second_moment ℱ U hU hUc hU2
    ((C:ℝ)^2*(Fintype.card α:ℝ)^2) (by positivity) hUE
  filter_upwards [hLog,hsub] with ω hlog hm
  have hconst : Tendsto (fun t : ℝ≥0 => Real.log (R 0 ω)/(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have ht : Tendsto (fun t : ℝ≥0 => (a-1)+Real.log (R 0 ω)/(t:ℝ)+U t ω/(t:ℝ))
      atTop (𝓝 ((a-1)+0+0)) := (tendsto_const_nhds.add hconst).add hm
  have heq : (fun t : ℝ≥0 => (a-1)+Real.log (R 0 ω)/(t:ℝ)+U t ω/(t:ℝ)) =ᶠ[atTop]
      (fun t : ℝ≥0 => Real.log (R t ω)/(t:ℝ)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with t ht
    have htn : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    have h := hlog t
    change Real.log (R t ω)-Real.log (R 0 ω)=(a-1)*(t:ℝ)+U t ω at h
    rw [show Real.log (R t ω) = Real.log (R 0 ω)+(a-1)*(t:ℝ)+U t ω by linarith only [h]]
    field_simp [htn]
    ring
  simpa only [add_zero] using ht.congr' heq

end MatrixBougerol.PositiveGeometricEnergy
