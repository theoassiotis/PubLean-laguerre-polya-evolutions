import ISDE.Intertwiners.ApproximatePathContainment
import ISDE.Intertwiners.PathTestTightness
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Tightness of embedded continuous paths from the initial weak
convergence and the uniform semigroup approximation. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace ISDE

variable {S : Type*} {E : ℕ → Type*}
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
  [PolishSpace S] [SigmaCompactSpace S]
  [∀ n, TopologicalSpace (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
  [∀ n, LocallyCompactSpace (E n)] [∀ n, PolishSpace (E n)]
  {P : MarkovSemigroup S} {Pₙ : ∀ n, MarkovSemigroup (E n)}
  (F : IsFeller P) (Fn : ∀ n, IsFeller (Pₙ n)) (Q : ∀ n, PathFamily (Pₙ n))
  (e : ∀ n, C(E n, S)) (π : ∀ n, C₀(S, ℝ) →L[ℝ] C₀(E n, ℝ))
  (hπ : ∀ n f x, π n f x = f (e n x)) (hApprox : UniformSemigroupApproximation F Fn π)
  (ν : ∀ n, ProbabilityMeasure (E n)) {m : ProbabilityMeasure S}
  (hν : Tendsto (fun n => (ν n).map (e n)) atTop (𝓝 m))

include hπ hApprox hν in
private theorem compact_containment_of_semigroupApproximation (T : Time) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ K : Set S, IsCompact K ∧ ∀ n,
      (embeddedFinitePathLaw Q e ν n).toMeasure (pathRangeExit T K) ≤ r := by
  let _ := polishSpace_path S
  obtain ⟨b,hb,hSum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hr.ne'
    (fun _ : Unit => (1 : ℝ≥0∞)) (by simp)
  let ε : ℝ≥0 := b ()
  have hε : 0 < ε := hb ()
  have hεr : (ε : ℝ≥0∞) < r := by simpa [ε] using hSum
  obtain ⟨K,hK,hTail⟩ := eventually_isCompact_containment_of_semigroupApproximation F Fn Q e π hπ hApprox
    ν hν T (NNReal.coe_pos.mpr hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hTail
  let M (n : ℕ) := (embeddedFinitePathLaw Q e ν n).toMeasure
  have hPrefix (i : Fin N) : ∃ A : Set (Path S), IsCompact A ∧ M i.val Aᶜ ≤ r := by
    have hh : IsTightMeasureSet {M i.val} := isTightMeasureSet_singleton
    obtain ⟨A,hA,hAm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hh r hr
    exact ⟨A,hA,hAm _ (mem_singleton _)⟩
  choose A hA hAm using hPrefix
  let U (i : Fin N) := (fun z : Path S × Time => z.1 z.2) '' (A i ×ˢ Icc 0 T)
  have hU (i : Fin N) : IsCompact (U i) :=
    ((hA i).prod isCompact_Icc).image continuous_eval
  let G := K ∪ ⋃ i, U i
  have hG : IsCompact G := hK.union (isCompact_iUnion hU)
  refine ⟨G,hG,fun n => ?_⟩
  by_cases hn : N ≤ n
  · have hInc : pathRangeExit T G ⊆ pathRangeExit T K := by
      rintro p ⟨t,ht,hpt⟩
      exact ⟨t,ht,fun hk => hpt (Or.inl hk)⟩
    apply (measure_mono hInc).trans
    have h := ENNReal.ofReal_le_ofReal (hN n hn)
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_coe_nnreal] at h
    exact h.trans hεr.le
  · let i : Fin N := ⟨n,lt_of_not_ge hn⟩
    have hInc : pathRangeExit T G ⊆ (A i)ᶜ := by
      rintro p ⟨t,ht,hpt⟩ hp
      apply hpt
      exact Or.inr (mem_iUnion.mpr ⟨i, ⟨(p,t),⟨hp,bot_le,ht⟩,rfl⟩⟩)
    exact (measure_mono hInc).trans (hAm i)

include hπ hApprox hν in
/-- Tightness in the compact-open topology under the precise Feller
semigroup approximation. No trace or initial-moment condition is used. -/
theorem isTightMeasureSet_embeddedFinitePaths_of_semigroupApproximation :
    IsTightMeasureSet (range fun n => (embeddedFinitePathLaw Q e ν n).toMeasure) := by
  let _ : MetricSpace S := metrizableSpaceMetric S
  have hπnorm (n : ℕ) (f : C₀(S, ℝ)) : ‖π n f‖ ≤ ‖f‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f.toBCF)).mpr
    intro x
    change ‖π n f x‖ ≤ ‖f‖
    rw [hπ]
    exact f.toBCF.norm_coe_le_norm _
  have hπsq (n : ℕ) (f : C₀(S, ℝ)) : π n (f * f) = π n f * π n f := by
    ext x
    simp only [ZeroAtInftyContinuousMap.mul_apply, hπ]
  apply isTightMeasureSet_of_pathTestBounds
  · intro T r hr
    obtain ⟨K,hK,hBound⟩ := compact_containment_of_semigroupApproximation F Fn Q e π hπ hApprox ν hν T hr
    exact ⟨K,hK,by rintro _ ⟨n,rfl⟩; exact hBound n⟩
  · intro f hf T ε r hε hr
    obtain ⟨δ,hδ,hBound⟩ := exists_uniform_test_modulus_of_semigroupApproximation F Fn π hπnorm
      hApprox Q hπsq f hf T hε hr
    refine ⟨δ,hδ,?_⟩
    rintro _ ⟨n,rfl⟩
    let A := pathOscillationEvent f.toContinuousMap T δ ε
    have hA : MeasurableSet A := by
      simpa only [compl_compl] using
        (isClosed_compl_pathOscillationEvent f.toContinuousMap T δ ε).measurableSet.compl
    change ((pathLaw (Q n) (ν n)).map (embeddedPath (e n))).toMeasure A ≤ r
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (continuous_embeddedPath (e n)).measurable hA]
    have hPre : embeddedPath (e n) ⁻¹' A =
        pathOscillationEvent (π n f).toContinuousMap T δ ε := by
      ext p
      simp only [Set.mem_preimage, A, pathOscillationEvent, Set.mem_ofPred_eq,
        ZeroAtInftyContinuousMap.coe_toContinuousMap, hπ]
      rfl
    rw [hPre]
    exact hBound n (ν n)

end ISDE
