module

public import InterlacingDiffusions.Analysis.ScalarRegularEndpointLimits
public import InterlacingDiffusions.Analysis.ScalarLamperti
public import Mathlib.Topology.Order.ProjIcc

/-! An exact unit-noise coordinate through a selected finite regular
endpoint under the coefficient limits from (BC+). -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace InterlacingDiffusions

/-- A positive coefficient and its continuous derivative trace on a compact
interval extend together to a globally positive C¹ function. -/
theorem exists_compact_positive_C1_extension
    {a : ℝ → ℝ} {I : Set ℝ} {l u e : ℝ}
    (hI : IsOpen I) (ha : ContDiffOn ℝ 1 a I)
    (hlu : l < u) (he : e ∈ Icc l u) (hdom : Ioo l u ⊆ I)
    (hac : ContinuousOn a (Icc l u)) (hap : ∀ z ∈ Icc l u, 0 < a z)
    {a' : ℝ → ℝ} (ha'c : ContinuousOn a' (Icc l u)) (ha'e : EqOn a' (deriv a) I) :
    ∃ A : ℝ → ℝ, ContDiff ℝ 1 A ∧ (∀ z, 0 < A z) ∧
      EqOn A a (Icc l u) ∧ EqOn (deriv A) a' (Icc l u) := by
  let g (z : ℝ) := a' z / a z
  have hgc : ContinuousOn g (Icc l u) := ha'c.div hac (fun z hz => (hap z hz).ne')
  let q (z : ℝ) := g (projIcc l u hlu.le z)
  have hq : Continuous q := (continuousOn_iff_continuous_domRestrict.mp hgc).comp continuous_projIcc
  let L (z : ℝ) := Real.log (a e) + ∫ w in e..z, q w
  have hLD (z : ℝ) : HasDerivAt L (q z) z :=
    (intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt).const_add _
  have hL : ContDiff ℝ 1 L := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun z => (hLD z).differentiableAt,
      (show deriv L = q from funext fun z => (hLD z).deriv) ▸ hq⟩
  let v (z : ℝ) := Real.log (a z)
  have hvc : ContinuousOn v (Icc l u) :=
    Real.continuousOn_log.comp hac fun z hz => (hap z hz).ne'
  have hV (z : ℝ) (hz : z ∈ Ioo l u) : HasDerivAt v (q z) z := by
    have hzI := hdom hz
    have hzc := Ioo_subset_Icc_self hz
    have h := ((ha.differentiableOn_one z hzI).differentiableAt (hI.mem_nhds hzI)).hasDerivAt
    simpa only [q, projIcc_of_mem _ hzc, g, ha'e hzI] using h.log (hap z hzc).ne'
  obtain ⟨d, hd⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq (convex_Ioo l u).isPreconnected
    (hL.differentiable (by norm_num)).differentiableOn
    (fun z hz => (hV z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hLD z).deriv.trans (hV z hz).deriv.symm)
  have hClosed : EqOn L (fun z => v z + d) (Icc l u) :=
    hd.of_subset_closure hL.continuous.continuousOn (hvc.add continuousOn_const)
      Ioo_subset_Icc_self (by rw [closure_Ioo hlu.ne])
  have hd0 : d = 0 := by
    have h := hClosed he
    simp [L, v] at h
    linarith
  let A (z : ℝ) := Real.exp (L z)
  have hA : EqOn A a (Icc l u) := by
    intro z hz
    change Real.exp (L z) = a z
    rw [hClosed hz, hd0]
    change Real.exp (Real.log (a z) + 0) = a z
    rw [add_zero, Real.exp_log (hap z hz)]
  refine ⟨A, hL.exp, fun z => Real.exp_pos (L z), hA, ?_⟩
  intro z hz
  have hD : deriv A z = Real.exp (L z) * q z := (hLD z).exp.deriv
  rw [hD, show Real.exp (L z) = a z from hA hz]
  simp only [q, projIcc_of_mem _ hz, g]
  field_simp [(hap z hz).ne']

/-- The Lamperti coordinate can be normalized on the entire closed chart
with the literal diffusion coefficient, including its actual value at the
selected reflecting endpoint. -/
theorem ScalarRegularEndpointLimits.exists_C2_unitNoise_on_compact
    {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ} (R : ScalarDiffusionRegularOn a b I)
    (isLower : Bool) (hlu : l < u)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
      ∀ z ∈ Icc l u, deriv f z * Real.sqrt (2 * a z) = 1 := by
  let e := if isLower then l else u
  have he : e ∈ Icc l u := by
    cases isLower
    · exact ⟨hlu.le, le_rfl⟩
    · exact ⟨le_rfl, hlu.le⟩
  have hI : Ioo l u ⊆ I := by
    intro z hz
    apply hdom
    refine ⟨Ioo_subset_Icc_self hz, ?_⟩
    cases isLower
    · exact ne_of_lt hz.2
    · exact ne_of_gt hz.1
  obtain ⟨a', ha'c, ha'e⟩ := D.exists_continuous_deriv_on_compact R hdom
  obtain ⟨A, hA, hAp, hEq, _⟩ := exists_compact_positive_C1_extension R.isOpen R.diffusion hlu he hI
    (D.continuousOn_compact R hdom).1 (D.positive_on_compact R hdom) ha'c ha'e
  let R' : ScalarDiffusionRegularOn A (fun _ => 0) univ :=
    ⟨isOpen_univ, ordConnected_univ, hA.contDiffOn, fun z _ => hAp z, continuousOn_const⟩
  refine ⟨scalarLampertiPrimitive A e, contDiffOn_univ.mp (R'.lampertiPrimitive_contDiffOn (mem_univ e)), ?_⟩
  intro z hz
  rw [← hEq hz]
  exact R'.lampertiPrimitive_normalizes_noise (mem_univ e) (mem_univ z)

end InterlacingDiffusions
