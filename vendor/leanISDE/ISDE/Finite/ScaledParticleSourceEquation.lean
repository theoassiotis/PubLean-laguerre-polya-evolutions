import ISDE.Finite.ClosedParticleStrongExistence
import ISDE.Finite.DyadicParticleIto
import ISDE.Finite.SymmetricGenerator
import MatrixBougerol.MultiplicativeAdjointDynamics

/-! The source-side scaled equation and its exact dyadic sums, retaining
the original filtration and the joint particle/driver path versions. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeAdjointDynamics (continuousLocalIto_const_mul)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis N Ω P} {η : ℝ} {x : WFin N}
variable (S : ClosedParticleSolution D η x) (V : Ω → Path (WFin N))

private theorem ClosedParticleSolution.ae_orderedNonnegative :
    ∀ᵐ w ∂P, ∀ t, Antitone (S.X t w) ∧ ∀ i, 0 ≤ S.X t w i := by
  filter_upwards [S.initial,S.strict] with w h₀ hs t
  rcases eq_zero_or_pos t with rfl | ht
  · rw [h₀]
    exact x.property
  · exact ⟨(hs t ht).1.antitone,fun i => ((hs t ht).2 i).le⟩

variable (hV : ∀ᵐ w ∂P, ∀ t i, (V w t).val i = S.X t w i / (N:ℝ))

include S hV

private theorem ae_scaledParticle_finiteDrift :
    ∀ᵐ w ∂P, ∀ t i, finiteDrift η i (V w t) = (N:ℝ)⁻¹ * unscaledInteractingDrift η (S.X t w) i := by
  filter_upwards [hV,S.ae_orderedNonnegative] with w hv ho t i
  let z : WFin N := ⟨S.X t w,ho t⟩
  have hz : V w t = scaleFiniteRow z := Subtype.ext (funext (hv t))
  rw [hz,finiteDrift_scaleFiniteRow,div_eq_inv_mul]

/-- The scaled particle coordinates retain the prescribed initial value
and the positive-time ordering. An initially strictly positive simple row
is strictly positive and simple at every time. -/
theorem scaledParticlePath_ae_initial_strict (hN : 0 < N) :
    ∀ᵐ w ∂P, V w 0 = scaleFiniteRow x ∧ (∀ t > 0, StrictAnti (V w t).val) ∧
      ((StrictAnti (scaleFiniteRow x).val ∧ ∀ i, 0 < (scaleFiniteRow x).val i) →
        ∀ t, StrictAnti (V w t).val ∧ ∀ i, 0 < (V w t).val i) := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  filter_upwards [hV,S.initial,S.strict] with w hv h₀ hs
  have hx : V w 0 = scaleFiniteRow x := Subtype.ext (funext fun i => by rw [hv,h₀]; rfl)
  have hStrict (t : Time) (ht : 0 < t) : StrictAnti (V w t).val ∧ ∀ i, 0 < (V w t).val i := by
    refine ⟨?_,?_⟩
    · intro i j hij
      rw [hv,hv]
      exact div_lt_div_of_pos_right ((hs t ht).1 hij) hNR
    · intro i
      rw [hv]
      exact div_pos ((hs t ht).2 i) hNR
  refine ⟨hx,fun t ht => (hStrict t ht).1,fun hStart t => ?_⟩
  rcases eq_zero_or_pos t with rfl | ht
  · simpa only [hx] using hStart
  · exact hStrict t ht

/-- The scaled drift along the nonnegative clock is absolutely integrable
on every bounded real interval, including the entrance time. -/
theorem scaledParticlePath_ae_drift_intervalIntegrable :
    ∀ᵐ w ∂P, ∀ i (a b : ℝ),
      IntervalIntegrable (fun r : ℝ => finiteDrift η i (V w r.toNNReal)) volume a b := by
  filter_upwards [ae_scaledParticle_finiteDrift S V hV,S.drift_integrable] with w hd hi i a b
  simp_rw [hd]
  exact (hi i a b).const_mul _

/-- Absolute integrability on the initial windows in the weak solution
specification. -/
theorem scaledParticlePath_ae_drift_integrable :
    ∀ᵐ w ∂P, ∀ i (t : Time),
      IntervalIntegrable (fun r : ℝ => finiteDrift η i (V w r.toNNReal)) volume 0 (t:ℝ) :=
  (scaledParticlePath_ae_drift_intervalIntegrable S V hV).mono fun _ h i t => h i 0 (t:ℝ)

set_option maxHeartbeats 1550000 in
/-- On the source space, the exact dyadic sums in the scaled specification
converge to the scaled coordinate residual after subtracting the ordinary
drift integral. -/
theorem tendstoInMeasure_scaledParticle_itoSum_residual
    (B : Fin N → Ω → Path ℝ) (hB : ∀ᵐ w ∂P, ∀ i t, B i w t = D.B i t w)
    (i : Fin N) (t : Time) :
    TendstoInMeasure P
      (fun n w => itoSum (fun u => (V w u).val i) (B i w) t n) atTop
      (fun w => (V w t).val i - (V w 0).val i -
        ∫ r in (0:ℝ)..(t:ℝ), finiteDrift η i (V w r.toNNReal)) := by
  let U (u : Time) (w : Ω) := S.X u w i
  let r : ℝ := (N:ℝ)⁻¹
  let K (u : Time) (w : Ω) := r * U u w
  have hUa : StronglyAdapted D.filtration U := fun u =>
    (continuous_apply i).comp_stronglyMeasurable (S.adapted u)
  have hUc : ∀ᵐ w ∂P, Continuous (fun u => U u w) :=
    S.continuous.mono fun _ h => (continuous_apply i).comp h
  have hKa : StronglyAdapted D.filtration K := fun u => (hUa u).const_mul r
  have hKc : ∀ᵐ w ∂P, Continuous (fun u => K u w) := hUc.mono fun _ h => continuous_const.mul h
  have h := tendstoInMeasure_itoSum_continuousLocalIto D i K hKa hKc t
  apply h.congr
  · intro n
    filter_upwards [hV,hB] with w hv hb
    have heK : (fun u => K u w) = fun u => (V w u).val i := by
      funext u
      rw [hv u i,div_eq_inv_mul]
    have heB : (fun u => D.B i u w) = (B i w : Time → ℝ) := funext fun u => (hb i u).symm
    rw [heK,heB]
  · have hJ := continuousLocalIto_const_mul (D.brownian i) D.filtration (D.adapted i) (D.independent i) r U hUa hUc
    filter_upwards [hJ,hV,S.equation,ae_scaledParticle_finiteDrift S V hV] with w hJw hv he hd
    rw [hJw t]
    simp_rw [hd]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le t.coe_nonneg,
      hv t i, hv 0 i, div_eq_inv_mul, div_eq_inv_mul]
    change r * unscaledParticleLocalIto D S.X S.adapted S.continuous i t w = _
    have hh := he t i
    linear_combination -r * hh

end ISDE.Finite
