module

public import InterlacingDiffusions.Stochastic.ScalarFullCDFCompactTail
import Mathlib.Tactic

/-! Explicit CDF-tail constants uniform over starting points with a fixed
positive compact-boundary margin. The coefficient bounds are on one fixed
interval; no density or block-kernel bounds are inputs. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.ScalarStoppedMoments
namespace InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)
  {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
  (hlx : l<x) (hxu : x<u) (hI : Icc l u ⊆ I)
  (X : ℝ≥0 → Ω → EReal)
  (hmatch : ∀ᵐω ∂P, ∀s : ℝ≥0, (s:WithTop ℝ≥0)<F.exitTime ω → X s ω=(F.path s ω:EReal))

include R hlx hxu hI hmatch

/-- An explicit constant independent of the starting point once compact
coefficient bounds and a uniform positive boundary margin are fixed. In
particular D=u−l works simultaneously for every x∈(l,u). -/
theorem full_cdf_error_le_moment_constant (hXm : ∀t, AEMeasurable (X t) P)
    (A B D : ℝ) (hA : 0≤A) (hB : 0≤B) (hD : 0≤D)
    (haA : ∀z∈Icc l u,a z≤A) (hb : ∀z∈Icc l u,|b z|≤B)
    (hz : ∀z∈Icc l u,|z-x|≤D)
    (r : ℝ) (hr : 0<r) (hmargin : r≤min (x-l) (u-x))
    (m : ℕ) (t : ℝ≥0) (v : ℝ) (hv : v≤l ∨ u≤v) :
    |fullScalarCDF P X t v-(if x≤v then 1 else 0)| ≤
      (momentConstant (generatorCoeff A B D) m/r^(2*m))*(t:ℝ)^m := by
  obtain ⟨hi,hm⟩ := F.common_moment_bound R hlx hxu hI A B D hA hB hD haA hb hz m t
  have htail := tail_of_moment (F.path t) x r _ t m hr hi hm
  have hevent : ∀ᵐω ∂P, F.exitTime ω≤(t:WithTop ℝ≥0) → r≤|F.path t ω-x| :=
    (F.common_early_exit_displacement R hlx hxu hI t).mono fun ω hh hω => hmargin.trans (hh hω)
  have hmono : P.real {ω | F.exitTime ω≤(t:WithTop ℝ≥0)} ≤ P.real {ω | r≤|F.path t ω-x|} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hevent)
  have hbound := (mul_le_mul_of_nonneg_left hmono (by positivity : 0≤r^(2*m))).trans htail
  have hCDF := F.full_cdf_error_le_exit R hlx hxu hI X hmatch hXm t v hv
  have herr := (mul_le_mul_of_nonneg_left hCDF (by positivity : 0≤r^(2*m))).trans hbound
  calc
    _ ≤ (momentConstant (generatorCoeff A B D) m*(t:ℝ)^m)/r^(2*m) :=
      (le_div_iff₀ (by positivity : 0<r^(2*m))).mpr (by nlinarith only [herr])
    _ = _ := by ring

end InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily
