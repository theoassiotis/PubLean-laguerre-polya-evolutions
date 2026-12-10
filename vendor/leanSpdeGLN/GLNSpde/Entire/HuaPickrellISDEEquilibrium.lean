import GLNSpde.Entire.HuaPickrellISDEFiniteUniqueness
import GLNSpde.Entire.HuaPickrellISDEPathLimit

/-! The actual Cauchy equilibrium and its canonical-product pushforward. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde
open Draft

/-- Time evaluation commutes with the path pushforward of a state homeomorphism. -/
theorem evaluationLaw_map_homeomorph {S T : Type} [TopologicalSpace S]
    [TopologicalSpace T] [MeasurableSpace S] [MeasurableSpace T] [BorelSpace S] [BorelSpace T]
    (e : S ≃ₜ T) (μ : PathLaw S) (t : Time) :
    evaluationLaw (μ.map (fun p => (⟨e, e.continuous⟩ : C(S, T)).comp p)) t =
      (evaluationLaw μ t).map e := by
  apply Subtype.ext
  let P (p : Path S) := (⟨e, e.continuous⟩ : C(S, T)).comp p
  have hp : Measurable P := (ContinuousMap.continuous_postcomp _).measurable
  change ((μ : Measure (Path S)).map P).map (fun p => p t) =
    ((μ : Measure (Path S)).map (fun p => p t)).map e
  rw [Measure.map_map (ContinuousMap.measurable_eval t) hp,
    Measure.map_map e.measurable (ContinuousMap.measurable_eval t)]
  rfl

/-- The actual signed ISDE equilibrium in the GLN state coordinates. -/
def huaPickrellISDEEnhancedEquilibrium (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ProbabilityMeasure Upsilon :=
  (ISDE.huaPickrellBoundaryEquilibrium (s : ℂ) (by simpa only [Complex.ofReal_re, neg_div] using hs)).map
    signedISDEOmegaHomeomorph.symm

/-- The exact entire-law pushforward of the imported signed equilibrium. -/
def huaPickrellISDEEntireEquilibrium (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ProbabilityMeasure (LP (1/2)) :=
  (huaPickrellISDEEnhancedEquilibrium s hs).map signedCanonicalHomeomorph

theorem huaPickrellISDEEntireEquilibrium_graph (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    graphLaw (fun v f => ∀ z, f.1.1 z = signedProduct (1/2) v z)
      (huaPickrellISDEEnhancedEquilibrium s hs) (huaPickrellISDEEntireEquilibrium s hs) :=
  ⟨signedCanonicalHomeomorph, signedCanonicalHomeomorph.measurable,
    ae_of_all _ fun v z => signedCanonicalHomeomorph_apply v z, rfl⟩

/-- All entire point-start Cauchy processes converge in law to the
actual imported equilibrium in the real range stated in Theorem 1.6. -/
theorem tendsto_huaPickrellISDEEntireEquilibrium (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (f : LP (1/2)) :
    Tendsto (evaluationLaw (huaPickrellISDEEntireFamily (s : ℂ) f)) atTop
      (𝓝 (huaPickrellISDEEntireEquilibrium s hs)) := by
  let v := signedCanonicalHomeomorph.symm f
  let x := signedISDEOmegaHomeomorph v
  let Q := ISDE.huaPickrellCanonicalBoundaryPathFamily (s : ℂ)
  have hpoint : ISDE.pathLaw Q (diracProba x) = ISDE.pointLaw Q x := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.dirac_bind Q.kernel.measurable x
  have hsC : (-1 / 2 : ℝ) < (s : ℂ).re := by simpa only [Complex.ofReal_re, neg_div] using hs
  have h := ISDE.tendsto_huaPickrellCanonicalBoundaryTimeLaw (s : ℂ) hsC (diracProba x)
  change Tendsto (fun t => ISDE.timeLaw (ISDE.pathLaw Q (diracProba x)) t) atTop
    (𝓝 (ISDE.huaPickrellBoundaryEquilibrium (s : ℂ) hsC)) at h
  rw [hpoint] at h
  have h' := (ProbabilityMeasure.continuous_map
    signedISDEOmegaHomeomorph.symm.continuous).continuousAt.tendsto.comp h
  have h'' := (ProbabilityMeasure.continuous_map
    signedCanonicalHomeomorph.continuous).continuousAt.tendsto.comp h'
  change Tendsto (fun t => ((ISDE.timeLaw (ISDE.pointLaw Q x) t).map
    signedISDEOmegaHomeomorph.symm).map signedCanonicalHomeomorph) atTop
    (𝓝 (huaPickrellISDEEntireEquilibrium s hs)) at h''
  apply h''.congr
  intro t
  change ((evaluationLaw (ISDE.pointLaw Q x) t).map signedISDEOmegaHomeomorph.symm).map
    signedCanonicalHomeomorph =
    evaluationLaw (signedCanonicalPathLaw (huaPickrellEnhancedPathLaw (ISDE.pointLaw Q x))) t
  rw [signedCanonicalPathLaw, huaPickrellEnhancedPathLaw]
  change _ = evaluationLaw (((ISDE.pointLaw Q x).map
      (fun p => (⟨signedISDEOmegaHomeomorph.symm, signedISDEOmegaHomeomorph.symm.continuous⟩ :
        C(OrbitalBeta.Draft.Omega, Upsilon)).comp p)).map
      (fun p => (⟨signedCanonicalHomeomorph, signedCanonicalHomeomorph.continuous⟩ :
        C(Upsilon, LP (1/2))).comp p)) t
  rw [evaluationLaw_map_homeomorph, evaluationLaw_map_homeomorph]

/-- Only the receiving identification of the requested signed equilibrium
law is needed to assemble the full Cauchy statement. -/
theorem theorem16Cauchy_of_equilibriumIdentification (s : ℂ) (K : ℝ → ℝ → ℝ)
    (h : s.im = 0 → ∀ hs : -(1 / 2 : ℝ) < s.re,
      huaPickrellStateLaw K (huaPickrellISDEEnhancedEquilibrium s.re hs)) :
    theorem16Cauchy s (1/2) K := by
  obtain ⟨hLimit, L, hL, hDynamics⟩ := huaPickrellISDEEntireFamily_dynamics s
  refine ⟨huaPickrellISDEFinitePointLaw s, huaPickrellISDEFinitePointLaw_specifiesFiniteLaws s,
    huaPickrellISDEFinitePointLaw_interior s, huaPickrellISDEEntireFamily s, hLimit,
    L, hL, hDynamics, ?_⟩
  intro hReal hs
  refine ⟨huaPickrellISDEEnhancedEquilibrium s.re hs, huaPickrellISDEEntireEquilibrium s.re hs,
    h hReal hs, huaPickrellISDEEntireEquilibrium_graph s.re hs, ?_⟩
  have he : (s.re : ℂ) = s := Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using hReal.symm)
  intro f
  simpa only [he] using tendsto_huaPickrellISDEEntireEquilibrium s.re hs f

end GLNSpde
