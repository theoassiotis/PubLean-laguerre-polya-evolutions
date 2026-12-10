module

public import LaguerrePolyaEvolutions.CanonicalCoordinates
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Topology.Metrizable.ContinuousMap

/-! The normalization and compact-open path comparison in equations (9)–(10)
and Corollary 1.4 of Assiotis–Li, arXiv:2611.08073v1. -/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open GLNSpde.Draft
open scoped Topology

namespace LaguerrePolyaEvolutions

/-- Exponentiating (9) yields the finite normalized reciprocal-root coordinate. -/
theorem exp_ahnScale (n : ℕ) (t : Time) {σSq : ℝ} (hn : 0 < n) (hσ : 0 < σSq) :
    Real.exp (ahnScale n t σSq) = σSq * Real.exp (-(n : ℝ) * (t : ℝ) / 2) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [ahnScale, Real.exp_sub, Real.exp_log hσ, Real.exp_log hn', neg_mul,
    Real.exp_neg, div_eq_mul_inv]

section CoordinateMaps

variable {A I : Type*} [TopologicalSpace A]

private noncomputable def coordinateExp (I : Type*) : C(I → ℝ, I → ℝ) :=
  ⟨fun x i => Real.exp (x i), continuous_pi fun i => Real.continuous_exp.comp (continuous_apply i)⟩

/-- Coordinatewise exponentiation on compact-open path space. -/
noncomputable def expCoordinates (p : C(A, I → ℝ)) : C(A, I → ℝ) :=
  ⟨fun t i => Real.exp (p t i), continuous_pi fun i =>
    Real.continuous_exp.comp ((continuous_apply i).comp p.continuous)⟩

@[simp] theorem expCoordinates_apply (p : C(A, I → ℝ)) (t : A) (i : I) :
    expCoordinates p t i = Real.exp (p t i) := rfl

theorem continuous_expCoordinates : Continuous (expCoordinates (A := A) (I := I)) :=
  ContinuousMap.continuous_postcomp (coordinateExp I)

/-- Paths whose real coordinates are positive at every time. -/
abbrev PositiveCoordinatePath (A I : Type*) [TopologicalSpace A] :=
  {p : C(A, I → ℝ) // ∀ t i, 0 < p t i}

private def positiveCoordinateInclusion (I : Type*) : C(I → Ioi (0 : ℝ), I → ℝ) :=
  ⟨fun x i => (x i : ℝ), continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)⟩

private def positiveCoordinateLift (p : PositiveCoordinatePath A I) : C(A, I → Ioi (0 : ℝ)) :=
  ⟨fun t i => ⟨p.val t i, p.property t i⟩, continuous_pi fun i =>
    ((continuous_apply i).comp p.val.continuous).subtype_mk _⟩

private theorem continuous_positiveCoordinateLift :
    Continuous (positiveCoordinateLift (A := A) (I := I)) := by
  have hi : Topology.IsInducing (positiveCoordinateInclusion I) :=
    Topology.IsInducing.piMap (fun _ => Topology.IsInducing.subtypeVal)
  exact ((positiveCoordinateInclusion I).isInducing_postcomp hi).continuous_iff.mpr
    continuous_subtype_val

private noncomputable def coordinateLog (I : Type*) : C(I → Ioi (0 : ℝ), I → ℝ) :=
  ⟨fun x i => Real.log (x i), continuous_pi fun i => Real.continuous_log'.comp (continuous_apply i)⟩

/-- Coordinatewise logarithm on the subspace of everywhere-positive paths. -/
noncomputable def logCoordinates (p : PositiveCoordinatePath A I) : C(A, I → ℝ) :=
  ⟨fun t i => Real.log (p.val t i), continuous_pi fun i =>
    Real.continuous_log'.comp
      (((continuous_apply i).comp p.val.continuous).subtype_mk (fun t => p.property t i))⟩

@[simp] theorem logCoordinates_apply (p : PositiveCoordinatePath A I) (t : A) (i : I) :
    logCoordinates p t i = Real.log (p.val t i) := rfl

theorem continuous_logCoordinates : Continuous (logCoordinates (A := A) (I := I)) :=
  (ContinuousMap.continuous_postcomp (coordinateLog I)).comp continuous_positiveCoordinateLift

end CoordinateMaps

/-- Positivity simultaneously at every positive time and in every line is a
Borel event in the compact-open line-path space. -/
theorem measurableSet_positiveLinePaths : MeasurableSet {p : LinePath | ∀ t i, 0 < p t i} := by
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let U (i : ℕ) : Set (ℕ → ℝ) := (fun x => x i) ⁻¹' Ioi 0
  have he : {p : LinePath | ∀ t i, 0 < p t i} =
      ⋂ n : ℕ, ⋂ i : ℕ, {p : LinePath | MapsTo p (compactCovering PositiveTime n) (U i)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hp n i t _ => hp t i, fun hp t i => ?_⟩
    obtain ⟨n, hn⟩ := exists_mem_compactCovering t
    exact hp n i hn
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun i =>
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_compactCovering PositiveTime n)
      (isOpen_Ioi.preimage (continuous_apply i))).measurableSet

/-- A line law equal to the exponentiated ensemble is concentrated on the
simultaneous positivity event. -/
theorem ae_lineCoordinates_pos_of_eq_exp {P Q : ProbabilityMeasure LinePath}
    (h : P = Q.map expCoordinates) : ∀ᵐ p ∂(P : Measure LinePath), ∀ t i, 0 < p t i := by
  rw [h, ProbabilityMeasure.toMeasure_map,
    ae_map_iff continuous_expCoordinates.measurable.aemeasurable measurableSet_positiveLinePaths]
  exact ae_of_all _ fun p t i => Real.exp_pos (p t i)

/-- The coordinatewise logarithm on positive line paths, extended by the zero
path on the complement of the simultaneous positivity event. -/
noncomputable def logLineCoordinates (p : LinePath) : LinePath := by
  classical
  exact if hp : ∀ t i, 0 < p t i then logCoordinates ⟨p, hp⟩ else 0

theorem logLineCoordinates_apply_of_pos {p : LinePath} (hp : ∀ t i, 0 < p t i)
    (t : PositiveTime) (i : ℕ) : logLineCoordinates p t i = Real.log (p t i) := by
  simp only [logLineCoordinates, dite_eq_left hp, logCoordinates_apply]

theorem measurable_logLineCoordinates : Measurable logLineCoordinates := by
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  classical
  refine ContinuousMap.measurable_iff_eval.mpr fun t => Measurable.of_eval fun i => ?_
  have he : (fun p => logLineCoordinates p t i) =
      fun p => if ∀ t i, 0 < p t i then Real.log (p t i) else 0 := by
    funext p
    by_cases hp : ∀ t i, 0 < p t i
    · rw [ite_eq_left hp, logLineCoordinates_apply_of_pos hp]
    · simp only [logLineCoordinates, dite_eq_right hp, ite_eq_right hp, ContinuousMap.zero_apply,
        Pi.zero_apply]
  rw [he]
  exact Measurable.ite measurableSet_positiveLinePaths
    (Real.measurable_log.comp ((measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)))
    measurable_const

@[simp] theorem logLineCoordinates_expCoordinates (p : LinePath) :
    logLineCoordinates (expCoordinates p) = p := by
  ext t i
  rw [logLineCoordinates_apply_of_pos (fun s j => Real.exp_pos (p s j)),
    expCoordinates_apply, Real.log_exp]

/-- The exponentiated finite Ahn law is the corresponding time-changed and
normalized squared singular-value graph law. -/
theorem IsAhnFiniteLaw.exists_normalizedGraph {n : ℕ} {μ : PathLaw (Fin (n + 1) → ℝ)}
    (hμ : IsAhnFiniteLaw n μ) :
    ∃ matrixLaw : PathLaw (ComplexMatrix (n + 1)),
      startsAt matrixLaw 1 ∧ solvesGLMatrix 0 matrixLaw ∧
        graphLaw
          (fun (Y : Path (ComplexMatrix (n + 1))) (p : FiniteLinePath (n + 1)) =>
            ∀ t : Time, ∃ x : WPlus (n + 1),
              squaredSingularValues (Y (t / 4)) x ∧ (∀ i, 0 < x.1 i) ∧
                ∀ i, p t i = x.1 i * Real.exp (-(n + 1 : ℝ) * (t : ℝ) / 2) / (n + 1))
          matrixLaw (μ.map expCoordinates) := by
  obtain ⟨matrixLaw, hstart, hsolve, f, hf, hgraph, hmap⟩ := hμ
  refine ⟨matrixLaw, hstart, hsolve, expCoordinates ∘ f,
    continuous_expCoordinates.measurable.comp hf, ?_, ?_⟩
  · filter_upwards [hgraph] with Y hY
    intro t
    obtain ⟨x, hx, hpos, hrow⟩ := hY t
    refine ⟨x, hx, hpos, fun i => ?_⟩
    change Real.exp (f Y t i) = _
    rw [hrow i, exp_ahnScale (n + 1) t (Nat.succ_pos n) (hpos i)]
    simp only [Nat.cast_add, Nat.cast_one]
  · change _ = (μ : Measure (FiniteLinePath (n + 1))).map expCoordinates
    rw [← Measure.map_map continuous_expCoordinates.measurable hf, hmap]

theorem continuous_restrictFinite (ε T : Time) {k n : ℕ} (hkn : k ≤ n) :
    Continuous (restrictFinite ε T hkn) := by
  let coordinates : C(Fin n → ℝ, Fin k → ℝ) :=
    ⟨fun x i => x (Fin.castLE hkn i), continuous_pi fun i => continuous_apply (Fin.castLE hkn i)⟩
  let window : C(Icc ε T, Time) := ⟨Subtype.val, continuous_subtype_val⟩
  change Continuous (fun p : FiniteLinePath n => coordinates.comp (p.comp window))
  exact (ContinuousMap.continuous_postcomp coordinates).comp (ContinuousMap.continuous_precomp window)

theorem continuous_restrictInfinite {ε T : Time} (hε : 0 < ε) (k : ℕ) :
    Continuous (restrictInfinite (k := k) (T := T) hε) := by
  let coordinates : C(ℕ → ℝ, Fin k → ℝ) :=
    ⟨fun x i => x i, continuous_pi fun i => continuous_apply (i : ℕ)⟩
  let window : C(Icc ε T, PositiveTime) :=
    ⟨fun t => ⟨t.1, hε.trans_le t.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  change Continuous (fun p : LinePath => coordinates.comp (p.comp window))
  exact (ContinuousMap.continuous_postcomp coordinates).comp (ContinuousMap.continuous_precomp window)

private theorem probabilityMap_comp {U V W : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace W] (μ : ProbabilityMeasure U) {f : U → V} {g : V → W}
    (hf : Measurable f) (hg : Measurable g) : (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map hg hf

/-- Applying the measurable logarithm recovers the original Ahn law from its
exponentiated version. -/
theorem map_logLineCoordinates_of_eq_exp {P Q : ProbabilityMeasure LinePath}
    (h : P = Q.map expCoordinates) : P.map logLineCoordinates = Q := by
  rw [h, probabilityMap_comp _ continuous_expCoordinates.measurable measurable_logLineCoordinates]
  have hcomp : logLineCoordinates ∘ expCoordinates = id := funext logLineCoordinates_expCoordinates
  rw [hcomp]
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_id

private theorem probabilityMap_exp_restrictFinite (ε T : Time) {k n : ℕ} (hkn : k ≤ n)
    (μ : PathLaw (Fin n → ℝ)) :
    (μ.map expCoordinates).map (restrictFinite ε T hkn) =
      (μ.map (restrictFinite ε T hkn)).map expCoordinates := by
  rw [probabilityMap_comp _ continuous_expCoordinates.measurable
      (continuous_restrictFinite ε T hkn).measurable,
    probabilityMap_comp _ (continuous_restrictFinite ε T hkn).measurable
      continuous_expCoordinates.measurable]
  rfl

private theorem probabilityMap_exp_restrictInfinite {ε T : Time} (hε : 0 < ε) (k : ℕ)
    (ξ : ProbabilityMeasure LinePath) :
    (ξ.map expCoordinates).map (restrictInfinite (k := k) (T := T) hε) =
      (ξ.map (restrictInfinite (k := k) (T := T) hε)).map expCoordinates := by
  rw [probabilityMap_comp _ continuous_expCoordinates.measurable
      (continuous_restrictInfinite (T := T) hε k).measurable,
    probabilityMap_comp _ (continuous_restrictInfinite (T := T) hε k).measurable
      continuous_expCoordinates.measurable]
  rfl

/-- The convergences from Definition 1.3 for a specified finite-rank family. -/
def AhnPrefixConvergence (μ : (n : ℕ) → PathLaw (Fin (n + 1) → ℝ))
    (ξ : ProbabilityMeasure LinePath) : Prop :=
  ∀ (k : ℕ) (ε T : Time) (hε : 0 < ε), ε < T →
    Tendsto (fun n : ℕ => (μ (k + n)).map (restrictFinite ε T (k := k + 1) (by omega)))
      atTop (𝓝 (ξ.map (restrictInfinite (k := k + 1) hε)))

/-- Ahn's compact-window convergence passes to the exponentiated finite prefixes. -/
theorem AhnPrefixConvergence.tendsto_exp {μ : (n : ℕ) → PathLaw (Fin (n + 1) → ℝ)}
    {ξ : ProbabilityMeasure LinePath} (h : AhnPrefixConvergence μ ξ)
    (k : ℕ) (ε T : Time) (hε : 0 < ε) (hεT : ε < T) :
    Tendsto (fun n : ℕ => ((μ (k + n)).map expCoordinates).map
      (restrictFinite ε T (k := k + 1) (by omega)))
      atTop (𝓝 ((ξ.map expCoordinates).map (restrictInfinite (k := k + 1) hε))) := by
  simp_rw [probabilityMap_exp_restrictFinite, probabilityMap_exp_restrictInfinite]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h k ε T hε hεT)
    continuous_expCoordinates

/-- The Ahn ensemble hypothesis supplies the same finite-rank family for all
exponentiated compact-window prefixes. -/
theorem IsAhnEnsembleLaw.exists_expPrefixConvergence {ξ : ProbabilityMeasure LinePath}
    (hξ : IsAhnEnsembleLaw ξ) :
    ∃ μ : (n : ℕ) → PathLaw (Fin (n + 1) → ℝ), (∀ n, IsAhnFiniteLaw n (μ n)) ∧
      ∀ (k : ℕ) (ε T : Time) (hε : 0 < ε), ε < T →
        Tendsto (fun n : ℕ => ((μ (k + n)).map expCoordinates).map
          (restrictFinite ε T (k := k + 1) (by omega)))
          atTop (𝓝 ((ξ.map expCoordinates).map (restrictInfinite (k := k + 1) hε))) := by
  obtain ⟨μ, hfinite, hconv⟩ := hξ
  exact ⟨μ, hfinite, AhnPrefixConvergence.tendsto_exp hconv⟩

/-- The canonical reciprocal-root coordinates of a positive entire-function path
restricted to the strictly positive times in Corollary 1.4. -/
noncomputable def positiveRootPath (p : Path EPlus) : LinePath :=
  let coordinates : C(EPlus, ℕ → ℝ) := ⟨positiveRoot, continuous_pi continuous_positiveRoot⟩
  let positiveTimes : C(PositiveTime, Time) := ⟨Subtype.val, continuous_subtype_val⟩
  coordinates.comp (p.comp positiveTimes)

@[simp] theorem positiveRootPath_apply (p : Path EPlus) (t : PositiveTime) (i : ℕ) :
    positiveRootPath p t i = positiveRoot (p t.val) i := rfl

theorem continuous_positiveRootPath : Continuous positiveRootPath := by
  exact (ContinuousMap.continuous_postcomp ⟨positiveRoot, continuous_pi continuous_positiveRoot⟩).comp
    (ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtype_val⟩)

/-- The law of the full continuous line ensemble is determined by its first
`k + 1` lines on each compact positive time window. -/
theorem linePathLaw_ext_of_windowPrefixes {P Q : ProbabilityMeasure LinePath}
    (h : ∀ (k : ℕ) (ε T : Time) (hε : 0 < ε), ε < T →
      P.map (restrictInfinite (k := k + 1) (T := T) hε) =
        Q.map (restrictInfinite (k := k + 1) (T := T) hε)) : P = Q := by
  classical
  let V (p : LinePath) (q : PositiveTime × ℕ) := p q.1 q.2
  have hV : Measurable V := Measurable.of_eval fun q =>
    (measurable_pi_apply q.2).comp (ContinuousMap.measurable_eval q.1)
  have hπ : IsPiSystem (squareCylinders (fun _ : PositiveTime × ℕ => {B : Set ℝ | MeasurableSet B})) :=
    isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)))
  have hmap : (P : Measure LinePath).map V = (Q : Measure LinePath).map V := by
    apply ext_of_generate_finite _ generateFrom_squareCylinders.symm hπ
    · rintro B ⟨ts, U, hU, rfl⟩
      have hU' (q : PositiveTime × ℕ) : MeasurableSet (U q) := mem_univ_pi.mp hU q
      have hrect : MeasurableSet ((ts : Set (PositiveTime × ℕ)).pi U) :=
        MeasurableSet.pi ts.countable_toSet (fun q _ => hU' q)
      rw [Measure.map_apply hV hrect, Measure.map_apply hV hrect]
      rcases ts.eq_empty_or_nonempty with rfl | hts
      · simp
      let firstTime := (ts.image Prod.fst).min' (hts.image Prod.fst)
      let ε : Time := firstTime.val
      let T : Time := ts.sup (fun q => q.1.val) + 1
      let k := ts.sup Prod.snd
      have hε : 0 < ε := firstTime.property
      have hlo (q : PositiveTime × ℕ) (hq : q ∈ ts) : ε ≤ q.1.val :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hq)
      have hhi (q : PositiveTime × ℕ) (hq : q ∈ ts) : q.1.val < T :=
        (Finset.le_sup (f := fun q => q.1.val) hq).trans_lt (lt_add_of_pos_right _ zero_lt_one)
      obtain ⟨q₀, hq₀⟩ := hts
      have hεT : ε < T := (hlo q₀ hq₀).trans_lt (hhi q₀ hq₀)
      let W := C(Icc ε T, Fin (k + 1) → ℝ)
      let τ (q : {q // q ∈ ts}) : Icc ε T :=
        ⟨q.val.1.val, hlo q.val q.property, (hhi q.val q.property).le⟩
      let j (q : {q // q ∈ ts}) : Fin (k + 1) :=
        ⟨q.val.2, Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) q.property)⟩
      let D : Set W := ⋂ q : {q // q ∈ ts}, (fun p : W => p (τ q) (j q)) ⁻¹' U q.val
      have hD : MeasurableSet D := MeasurableSet.iInter fun q =>
        ((measurable_pi_apply (j q)).comp (ContinuousMap.measurable_eval (τ q))) (hU' q.val)
      have hpre : restrictInfinite (k := k + 1) (T := T) hε ⁻¹' D =
          V ⁻¹' ((ts : Set (PositiveTime × ℕ)).pi U) := by
        ext p
        simp only [mem_preimage, D, mem_iInter, Set.mem_pi, Finset.mem_coe]
        exact ⟨fun hp q hq => hp ⟨q, hq⟩, fun hp q => hp q.val q.property⟩
      have hR := (continuous_restrictInfinite (T := T) hε (k + 1)).measurable
      rw [← hpre, ← Measure.map_apply hR hD, ← Measure.map_apply hR hD]
      exact congrArg (fun μ : ProbabilityMeasure W => (μ : Measure W) D) (h k ε T hε hεT)
    · simp only [Measure.map_apply hV MeasurableSet.univ, preimage_univ, measure_univ]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro D hD
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  have hC : (inferInstance : MeasurableSpace LinePath) =
      MeasurableSpace.comap V MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      iSup_prod, Function.comp_def, V]
  obtain ⟨D', hD', rfl⟩ : MeasurableSet[MeasurableSpace.comap V MeasurableSpace.pi] D := hC ▸ hD
  rw [← Measure.map_apply hV hD', hmap, Measure.map_apply hV hD']

/-- If the exponentiated finite prefixes also converge to the prefixes of a
continuous line law, that full law is the exponentiated Ahn ensemble. -/
theorem linePathLaw_eq_ahnExp_of_prefixConvergence
    {μ : (n : ℕ) → PathLaw (Fin (n + 1) → ℝ)} {ξ ν : ProbabilityMeasure LinePath}
    (hAhn : AhnPrefixConvergence μ ξ)
    (hν : ∀ (k : ℕ) (ε T : Time) (hε : 0 < ε), ε < T →
      Tendsto (fun n : ℕ => ((μ (k + n)).map expCoordinates).map
        (restrictFinite ε T (k := k + 1) (by omega)))
        atTop (𝓝 (ν.map (restrictInfinite (k := k + 1) hε)))) :
    ν = ξ.map expCoordinates := by
  apply linePathLaw_ext_of_windowPrefixes
  intro k ε T hε hεT
  exact tendsto_nhds_unique (hν k ε T hε hεT) (hAhn.tendsto_exp k ε T hε hεT)

/-- The common normalized finite sequence identifies the full positive-time
canonical reciprocal-root law with the exponentiated Ahn ensemble. -/
theorem positiveRootPathLaw_eq_ahnExp_of_prefixConvergence
    {μ : (n : ℕ) → PathLaw (Fin (n + 1) → ℝ)} {ξ : ProbabilityMeasure LinePath} {ν : PathLaw EPlus}
    (hAhn : AhnPrefixConvergence μ ξ)
    (hν : ∀ (k : ℕ) (ε T : Time) (hε : 0 < ε), ε < T →
      Tendsto (fun n : ℕ => ((μ (k + n)).map expCoordinates).map
        (restrictFinite ε T (k := k + 1) (by omega)))
        atTop (𝓝 ((ν.map positiveRootPath).map (restrictInfinite (k := k + 1) hε)))) :
    ν.map positiveRootPath = ξ.map expCoordinates :=
  linePathLaw_eq_ahnExp_of_prefixConvergence hAhn hν

end LaguerrePolyaEvolutions
