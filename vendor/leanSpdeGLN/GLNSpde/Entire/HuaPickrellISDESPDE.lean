import GLNSpde.Entire.HuaPickrellISDEFinite
import GLNSpde.Entire.HuaPickrellISDELimit
import GLNSpde.Entire.HuaPickrellISDEApproximation
import GLNSpde.Entire.HPLimitSPDE

/-! The actual pinned Cauchy boundary process satisfies the receiving
entire-function SPDE. Finite SDE laws and path convergence are discharged
by the checked native and ISDE declarations, with no equilibrium input. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde
open Draft

def huaPickrellISDEEnhancedPointLaw (s : ℂ) (v : Upsilon) : PathLaw Upsilon :=
  huaPickrellEnhancedPathLaw (ISDE.pointLaw (ISDE.huaPickrellCanonicalBoundaryPathFamily s)
    (signedISDEOmegaHomeomorph v))

theorem huaPickrellISDEEnhancedPointLaw_startsAt (s : ℂ) (v : Upsilon) :
    startsAt (huaPickrellISDEEnhancedPointLaw s v) v := by
  let Q := ISDE.pointLaw (ISDE.huaPickrellCanonicalBoundaryPathFamily s) (signedISDEOmegaHomeomorph v)
  have h0 : (Q : Measure (Path OrbitalBeta.Draft.Omega)).map (fun p => p 0) =
      Measure.dirac (signedISDEOmegaHomeomorph v) :=
    (ISDE.huaPickrellCanonicalBoundaryPathFamily s).starts (signedISDEOmegaHomeomorph v)
  have ha : ∀ᵐ p ∂(Q : Measure (Path OrbitalBeta.Draft.Omega)), p 0 = signedISDEOmegaHomeomorph v := by
    have hh : ∀ᵐ w ∂(Q : Measure (Path OrbitalBeta.Draft.Omega)).map (fun p => p 0),
        w = signedISDEOmegaHomeomorph v := by rw [h0]; simp
    exact (ae_map_iff (ContinuousMap.measurable_eval 0).aemeasurable
      (measurableSet_eq_fun measurable_id measurable_const)).mp hh
  change ∀ᵐ p ∂(Q : Measure (Path OrbitalBeta.Draft.Omega)).map signedISDEPathHomeomorph.symm, p 0 = v
  have hSet : MeasurableSet {p : Path Upsilon | p 0 = v} :=
    (isClosed_eq (continuous_eval_const 0) (continuous_const (y := v))).measurableSet
  rw [ae_map_iff signedISDEPathHomeomorph.symm.measurable.aemeasurable
    hSet]
  filter_upwards [ha] with p hp
  change signedISDEOmegaHomeomorph.symm (p 0) = v
  rw [hp,Homeomorph.symm_apply_apply]

/-- The imported finite canonical point laws have the exact receiving
enhanced path limit whenever their normalized signed starts converge. -/
theorem tendsto_huaPickrellISDEEnhancedPointPaths (s : ℂ)
    (a : (n : ℕ) → W (n+1)) (v : Upsilon)
    (ha : Tendsto (fun n => finiteSignedState (a n)) atTop (𝓝 v)) :
    Tendsto (fun n => finiteSignedEnhancedLaw (huaPickrellISDEFinitePointLaw s n (a n)))
      atTop (𝓝 (huaPickrellISDEEnhancedPointLaw s v)) := by
  have hStart : Tendsto (fun n => ISDE.embedOrbitalRow n (signedISDERowHomeomorph (n+1) (a n)))
      atTop (𝓝 (signedISDEOmegaHomeomorph v)) := by
    have h := signedISDEOmegaHomeomorph.continuous.continuousAt.tendsto.comp ha
    change Tendsto (fun n => signedISDEOmega (finiteSignedState (a n)))
      atTop (𝓝 (signedISDEOmegaHomeomorph v)) at h
    simpa only [signedISDEOmega_finiteSignedState] using h
  have hNative := (ISDE.tendsto_huaPickrellBoundaryPointPaths_and_cubicCoupling s
    (ISDE.Finite.huaPickrellFinite_isGeneratorCore s) (signedISDEOmegaHomeomorph v)
      (fun n => signedISDERowHomeomorph (n+1) (a n)) hStart).1
  have h := (ProbabilityMeasure.continuous_map signedISDEPathHomeomorph.symm.continuous).continuousAt.tendsto.comp hNative
  change Tendsto (fun n => huaPickrellEnhancedPathLaw
    ((ISDE.pointLaw (ISDE.huaPickrellFinitePathFamily s n) (signedISDERowHomeomorph (n+1) (a n))).map
      (ISDE.embeddedPath (ISDE.embedOrbitalRowMap n))))
      atTop (𝓝 (huaPickrellISDEEnhancedPointLaw s v)) at h
  have he (n : ℕ) : huaPickrellEnhancedPathLaw
      ((ISDE.pointLaw (ISDE.huaPickrellFinitePathFamily s n) (signedISDERowHomeomorph (n+1) (a n))).map
        (ISDE.embeddedPath (ISDE.embedOrbitalRowMap n))) =
          finiteSignedEnhancedLaw (huaPickrellISDEFinitePointLaw s n (a n)) :=
    huaPickrellEnhancedPathLaw_embedded n (huaPickrellISDEFinitePointLaw s n (a n))
  exact h.congr' (Eventually.of_forall he)




theorem huaPickrellISDEEnhancedPointLaw_solvesSPDE (s : ℂ) (v : Upsilon) :
    solvesSPDE Subtype.val (signedCanonicalPathLaw (huaPickrellISDEEnhancedPointLaw s v)) (hpDrift s) 2 := by
  obtain ⟨a, ha⟩ := exists_huaPickrellFiniteSignedApproximation v
  let μN (n : ℕ) := huaPickrellISDEFinitePointLaw s n (a n)
  let νN (n : ℕ) := finiteSignedEnhancedLaw (μN n)
  exact hpSPDE_of_enhanced_signed_path_limit_successor s μN
    (fun n => (huaPickrellISDEFinitePointLaw_solvesSDE s n (a n)).2) νN
    (huaPickrellISDEEnhancedPointLaw s v) (fun n => finiteSignedEnhancedLaw_graph (μN n))
    (tendsto_huaPickrellISDEEnhancedPointPaths s a v ha)

def huaPickrellISDEEntirePointLaw (s : ℂ) (v : Upsilon) : PathLaw (LP (1/2)) :=
  signedCanonicalPathLaw (huaPickrellISDEEnhancedPointLaw s v)

theorem huaPickrellISDEEntirePointLaw_startsAt (s : ℂ) (v : Upsilon) :
    startsAt (huaPickrellISDEEntirePointLaw s v) (signedCanonicalHomeomorph v) := by
  change ∀ᵐ p ∂(huaPickrellISDEEnhancedPointLaw s v : Measure (Path Upsilon)).map
    signedCanonicalPathHomeomorph, p 0 = signedCanonicalHomeomorph v
  have hSet : MeasurableSet {p : Path (LP (1/2)) | p 0 = signedCanonicalHomeomorph v} :=
    (isClosed_eq (continuous_eval_const 0) (continuous_const (y := signedCanonicalHomeomorph v))).measurableSet
  rw [ae_map_iff signedCanonicalPathHomeomorph.measurable.aemeasurable hSet]
  filter_upwards [huaPickrellISDEEnhancedPointLaw_startsAt s v] with p hp
  change signedCanonicalHomeomorph (p 0) = signedCanonicalHomeomorph v
  rw [hp]

theorem huaPickrellISDEEntirePointLaw_graph (s : ℂ) (v : Upsilon) :
    graphLaw (fun p q => ∀ t z, (q t).1.1 z = signedProduct (1/2) (p t) z)
      (huaPickrellISDEEnhancedPointLaw s v) (huaPickrellISDEEntirePointLaw s v) :=
  signedCanonicalPathLaw_graph _

theorem huaPickrellISDEEntirePointLaw_solvesSPDE (s : ℂ) (v : Upsilon) :
    solvesSPDE Subtype.val (huaPickrellISDEEntirePointLaw s v) (hpDrift s) 2 :=
  huaPickrellISDEEnhancedPointLaw_solvesSPDE s v

end GLNSpde
