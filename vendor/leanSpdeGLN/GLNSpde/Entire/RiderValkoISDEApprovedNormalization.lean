import GLNSpde.Entire.RiderValkoISDEEquilibriumDilation

/-! The candidate scale-eight theorem cannot be satisfied by choosing
some other witness for its finite or limiting family. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace GLNSpde
open Draft

private theorem graphLaw_eq_pushforward {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {m : ProbabilityMeasure A} {μ : ProbabilityMeasure B} {R : A → B → Prop}
    (h : graphLaw R m μ) (F : A → B) (hF : ∀ a b, R a b → b = F a) :
    μ = m.map F := by
  obtain ⟨G, _, hG, hμ⟩ := h
  apply ProbabilityMeasure.toMeasure_injective
  change μ.toMeasure = m.toMeasure.map F
  rw [← hμ]
  exact Measure.map_congr (hG.mono fun a ha => hF a _ ha)

/-- The full Rider–Valkó statement at scale eight
is false in its equilibrium range, even with arbitrary witnesses. The
finite clauses fix the actual laws and the entire graph lifts are unique. -/
theorem theorem16RiderValko_scaleEight_false (ν : ℝ) (hν : -1 < ν) :
    ¬ theorem16RiderValko ν (inverseBesselKernelFromISDE ν) := by
  rintro ⟨finite, hFinite, _, R, hLimit, _, _, _, hEq⟩
  have hFin : finite = fun _ a => riderValkoISDEFiniteLaw ν a := by
    funext n a
    have hNative := (riderValkoISDEFiniteLaw_specifiesFiniteLaws ν n a (riderValkoISDEFiniteLaw ν a)).mpr rfl
    exact ((hFinite n a _).mp hNative).symm
  rw [hFin] at hLimit
  let a (n : ℕ) : WPlus (n+1) := ⟨fun _ => 0, antitone_const, fun _ => le_rfl⟩
  let f : LPPlus := finiteGLPolynomial 1 (a 0)
  have ha : polynomialConverges (fun x => x.val) a f.val := by
    have hF (n : ℕ) : reversePolynomial (scaledRow (a n).val) = f.val.val := by
      funext z
      change reversePolynomial (scaledRow (a n).val) z = reversePolynomial (scaledRow (a 0).val) z
      simp [a, reversePolynomial, scaledRow]
    simp_rw [polynomialConverges, hF]
    intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
  obtain ⟨pN, hpN, hPath⟩ := hLimit f a ha
  have hCanon := tendsto_riderValkoISDEFinitePolynomials_of_initialPolynomial ν (positiveCanonicalHomeomorph.symm f) a
    (by simpa only [Homeomorph.apply_symm_apply] using (riderValko_initialPolynomial_tendsto_iff f a).mp ha)
  have hPolys (n : ℕ) : pN n = finiteGLPolynomialLaw (riderValkoISDEFiniteLaw ν (a n)) := by
    apply graphLaw_eq_pushforward (hpN n) (fun p => (finiteGLPolynomial (n+1)).comp p)
    intro p q hq
    ext t z
    exact hq t z
  have hAt : R f = riderValkoISDEEntireFamily ν f := by
    exact tendsto_nhds_unique hPath (hCanon.congr fun n => (hPolys n).symm)
  obtain ⟨m, μ, hDPP, hGraph, hAttract⟩ := hEq hν
  have hEqμ : μ = riderValkoISDEEntireEquilibrium ν hν := by
    have hActual := tendsto_riderValkoISDEEntireEquilibrium ν hν f
    have hCandidate := hAttract f
    rw [hAt] at hCandidate
    exact tendsto_nhds_unique hCandidate hActual
  have hPush : μ = m.map positiveCanonicalHomeomorph := by
    apply graphLaw_eq_pushforward hGraph
    intro v g hg
    ext z
    rw [positiveCanonicalHomeomorph_apply]
    exact hg z
  have hMaps : (m : Measure UpsilonPlus).map positiveCanonicalHomeomorph =
      (riderValkoISDENativeHalfGramStateLaw ν hν).toMeasure.map positiveCanonicalHomeomorph :=
    congrArg ProbabilityMeasure.toMeasure (hPush.symm.trans hEqμ)
  have hm : m = riderValkoISDENativeHalfGramStateLaw ν hν :=
    ProbabilityMeasure.toMeasure_injective (positiveCanonicalHomeomorph.measurableEmbedding.map_injective hMaps)
  apply riderValkoISDEEquilibriumKernelBridge_scaleEight_false ν hν
  change inverseBesselStateLaw (inverseBesselKernelFromISDE ν) (riderValkoISDENativeHalfGramStateLaw ν hν)
  rwa [← hm]

/-- The old conjunction fails throughout the same equilibrium range. -/
theorem theorem16Proposed_scaleEight_false (ν : ℝ) (hν : -1 < ν) (s : ℂ) :
    ¬ theorem16Proposed ν s :=
  fun h => theorem16RiderValko_scaleEight_false ν hν h.1

end GLNSpde
