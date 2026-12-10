module

public import GLNSpde.Boundary.PositiveOrbitalLinks
public import OrbitalBeta.Foundations.OmegaChart
public import Mathlib.Probability.Kernel.Composition.CompMap

/-! Weak continuity of the actual positive boundary links. The proof is
adapted from the native-row continuity argument in the pinned published
HuaPickrell.OrbitalBoundary, importing only compatible OrbitalBeta leaves. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace GLNSpde
open Draft OrbitalBeta
open OrbitalBeta.Draft OrbitalBeta.Foundations

def glOrbitalRows (w : Omega) : RowMarginals := lawRowMarginals (glOrbitalBoundary.pure w)

private theorem glOrbitalPure_scalar (w : Omega) (k : ℕ) :
    Measure.map (fun a : Array => diagonal a k) (glOrbitalBoundary.pure w : Measure Array) =
      finiteDiagonalLaw glOrbitalTheta w :=
  (glOrbitalBoundary.classification.2.2.2.2 w).2.2 k

private theorem glOrbitalPure_diagonal (w : Omega) :
    diagonalLaw (glOrbitalBoundary.pure w) = iidDiagonalLaw glOrbitalTheta w := by
  have hi := (glOrbitalBoundary.classification.2.2.2.1 w).1
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_diagonal] at hi
  simpa only [diagonalLaw, iidDiagonalLaw, glOrbitalPure_scalar] using hi

private theorem bottomKernel_comp_glSignedOrbitalBoundaryLink (n : ℕ) :
    (finiteBottomKernel (.finite glOrbitalTheta) n) ∘ₖ (glSignedOrbitalBoundaryLink n) =
      (finiteBottomKernel (.finite glOrbitalTheta) 0) ∘ₖ (glSignedOrbitalBoundaryLink 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finiteBottomKernel_succ, Kernel.comp_assoc]
    change _ ∘ₖ (((OrbitalBeta.dixonAnderson (.finite glOrbitalTheta)) n) ∘ₖ glSignedOrbitalBoundaryLink (n + 1)) = _
    rw [glSignedOrbitalBoundaryLink_coherent, ih]

private theorem glOrbitalRows_bottom (w : Omega) (n : ℕ) :
    dirichletTraceKernel glOrbitalTheta n ∘ₘ (glOrbitalRows w n : Measure (Row (n + 1))) =
      finiteDiagonalLaw glOrbitalTheta w := by
  have h : dirichletTraceKernel glOrbitalTheta n = finiteBottomKernel (.finite glOrbitalTheta) n := by
    ext b S hS
    exact congrArg (fun ν : Measure ℝ => ν S) (finiteBottomKernel_dirichlet glOrbitalTheta n b).symm
  rw [h]
  change (finiteBottomKernel (.finite glOrbitalTheta) n) ∘ₘ
    (lawRowMarginals (glOrbitalBoundary.pure w) n : Measure _) = _
  rw [← glSignedOrbitalBoundaryLink_apply, ← Kernel.comp_apply, bottomKernel_comp_glSignedOrbitalBoundaryLink,
    glSignedOrbitalBoundaryLink]
  have hm : PureMeasurable glOrbitalBoundary.pure := glOrbitalBoundary.mixture.1
  change (finiteBottomKernel (.finite glOrbitalTheta) 0 ∘ₖ
    (pureKernel glOrbitalBoundary.pure hm).map
      (fun a : Array => a 0)) w = _
  erw [Kernel.comp_map (pureKernel glOrbitalBoundary.pure hm)
    (finiteBottomKernel (.finite glOrbitalTheta) 0) (measurable_pi_apply 0)]
  have hzero : (finiteBottomKernel (.finite glOrbitalTheta) 0).comap
      (fun a : Array => a 0) (measurable_pi_apply 0) =
      Kernel.deterministic (fun a : Array => diagonal a 0) (measurable_diagonal 0) := by
    ext a S hS
    rw [Kernel.comap_apply, finiteBottomKernel_zero, Kernel.deterministic_apply]
    congr 2
    simp [OrbitalBeta.Draft.diagonal, rowSum]
  rw [hzero, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ (measurable_diagonal 0)]
  exact glOrbitalPure_scalar w 0

def glOrbitalDiagonalProduct (k : ℕ) (w : Omega) : ProbabilityMeasure (Fin (k + 1) → ℝ) :=
  (Measure.pi (fun _ : Fin (k + 1) => finiteDiagonalLaw glOrbitalTheta w)).toProbabilityMeasure

private theorem tendsto_glOrbitalDiagonalProduct (k : ℕ) {u : ℕ → Omega} {w : Omega}
    (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun j => glOrbitalDiagonalProduct k (u j)) atTop (𝓝 (glOrbitalDiagonalProduct k w)) := by
  let ι := Fin (k + 1)
  let to₂ : (ι → ℝ) → PiLp 2 (fun _ : ι => ℝ) := WithLp.toLp 2
  let from₂ : PiLp 2 (fun _ : ι => ℝ) → (ι → ℝ) := WithLp.ofLp
  have hmap : Tendsto (fun j => (glOrbitalDiagonalProduct k (u j)).map to₂) atTop
      (𝓝 ((glOrbitalDiagonalProduct k w).map to₂)) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    change Tendsto (fun j => charFun ((Measure.pi
      (fun _ : ι => finiteDiagonalLaw glOrbitalTheta (u j))).map (WithLp.toLp 2)) t) atTop
      (𝓝 (charFun ((Measure.pi (fun _ : ι => finiteDiagonalLaw glOrbitalTheta w)).map
        (WithLp.toLp 2)) t))
    simp_rw [charFun_pi, charFun_finiteDiagonalLaw]
    exact tendsto_finsetProd _ fun i _ =>
      ((continuous_characteristic_finite glOrbitalTheta (t i)).tendsto w).comp hu
  have hfrom : Continuous from₂ := PiLp.continuous_ofLp 2 _
  have hcomp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmap hfrom
  have hcancel (v : Omega) : ((glOrbitalDiagonalProduct k v).map to₂).map from₂ = glOrbitalDiagonalProduct k v := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hto : Continuous to₂ := PiLp.continuous_toLp 2 _
    rw [Measure.map_map hfrom.measurable hto.measurable]
    simp [from₂, to₂, Function.comp_def]
  simpa only [hcancel] using hcomp

theorem glOrbitalPure_prefix_diagonal (w : Omega) (k : ℕ) :
    prefixJointDiagonalLaw (glOrbitalBoundary.pure w) k = glOrbitalDiagonalProduct k w := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [prefixJointDiagonalLaw_eq_map, ← map_initialCoordinates_diagonalLaw, glOrbitalPure_diagonal,
    map_initialCoordinates_iidDiagonalLaw]
  rfl

private theorem glOrbitalRows_tight {u : ℕ → Omega} {w : Omega} (hu : Tendsto u atTop (𝓝 w)) (k : ℕ) :
    IsTightMeasureSet (Set.range (fun j => (glOrbitalRows (u j) k : Measure (Row (k + 1))))) := by
  let μ : ℕ → ProbabilityMeasure ℝ := fun j => (finiteDiagonalLaw glOrbitalTheta (u j)).toProbabilityMeasure
  have hμ : Tendsto μ atTop (𝓝 (finiteDiagonalLaw glOrbitalTheta w).toProbabilityMeasure) :=
    ((continuous_finiteDiagonalLaw glOrbitalTheta).tendsto w).comp hu
  have ht := isTightMeasureSet_range_of_probabilityMeasure_tendsto hμ
  refine isTightMeasureSet_rows_of_dirichletTrace_mixtures glOrbitalTheta k
    (fun j => (glOrbitalRows (u j) k : Measure (Row (k + 1)))) (ht.subset ?_)
  rintro ρ ⟨j, rfl⟩
  exact ⟨j, (Measure.coe_toProbabilityMeasure _).trans (glOrbitalRows_bottom (u j) k).symm⟩

theorem continuous_glOrbitalRows (k : ℕ) : Continuous (fun w : Omega => glOrbitalRows w k) := by
  apply SeqContinuous.continuous
  intro u w hu
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have huₙ : Tendsto (u ∘ ns) atTop (𝓝 w) := hu.comp hns
  obtain ⟨ν, φ, hφ, hlimit⟩ :=
    exists_rowMarginals_subsequence (fun i => glOrbitalRows (u (ns i)))
      (glOrbitalRows_tight huₙ)
  have hcoh : BackwardMarginals (OrbitalBeta.dixonAnderson (.finite glOrbitalTheta)) ν := by
    intro j
    exact dixonAnderson_comp_eq_of_tendsto (.finite glOrbitalTheta) j (hlimit (j + 1)) (hlimit j)
      (Eventually.of_forall fun i =>
        coherent_backwardMarginals (OrbitalBeta.dixonAnderson (.finite glOrbitalTheta)) _ (glOrbitalPure_coherent (u (ns (φ i)))) j)
  let M := orbitalBetaExtension (.finite glOrbitalTheta) ν
  have hM := orbitalBetaExtension_coherent (.finite glOrbitalTheta) ν hcoh
  have hMr : lawRowMarginals M = ν := lawRowMarginals_orbitalBetaExtension (.finite glOrbitalTheta) ν hcoh
  have hPrefix (j : ℕ) :
      Tendsto (fun i => arrayPrefixLaw (glOrbitalBoundary.pure (u (ns (φ i)))) j) atTop
        (𝓝 (arrayPrefixLaw M j)) := by
    rw [arrayPrefixLaw_eq_orbitalBetaPrefixMeasure (.finite glOrbitalTheta) M hM j, hMr]
    have hp (v : Omega) := arrayPrefixLaw_eq_orbitalBetaPrefixMeasure (.finite glOrbitalTheta)
      (glOrbitalBoundary.pure v) (glOrbitalPure_coherent v) j
    simp_rw [hp]
    exact tendsto_orbitalBetaPrefixMeasure_probabilityMeasure (.finite glOrbitalTheta) j (hlimit j)
  have hdiag : diagonalLaw M = iidDiagonalLaw glOrbitalTheta w := by
    apply measure_eq_of_initialCoordinates
    intro j
    rw [map_initialCoordinates_diagonalLaw, map_initialCoordinates_iidDiagonalLaw,
      ← prefixJointDiagonalLaw_eq_map]
    have hprob : prefixJointDiagonalLaw M j = glOrbitalDiagonalProduct j w := by
      apply tendsto_nhds_unique
        (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
          (hPrefix j) (continuous_prefixDiagonalVector j))
      change Tendsto (fun i => prefixJointDiagonalLaw (glOrbitalBoundary.pure (u (ns (φ i)))) j)
        atTop (𝓝 (glOrbitalDiagonalProduct j w))
      simp only [glOrbitalPure_prefix_diagonal]
      exact tendsto_glOrbitalDiagonalProduct j (huₙ.comp hφ.tendsto_atTop)
    exact congrArg (fun ρ : ProbabilityMeasure (Fin (j + 1) → ℝ) =>
      (ρ : Measure (Fin (j + 1) → ℝ))) hprob
  have hMeq := OrbitalBeta.coherentIIDDiagonalUnique glOrbitalTheta w M (glOrbitalBoundary.pure w)
    hM (glOrbitalPure_coherent w) hdiag (glOrbitalPure_diagonal w)
  have hν : ν = glOrbitalRows w := hMr.symm.trans (congrArg lawRowMarginals hMeq)
  refine ⟨φ, ?_⟩
  simpa only [hν, Function.comp_apply] using hlimit k

/-- The actual positive boundary-to-finite links are weakly continuous in
exactly the enhanced coordinate-plus-mass topology. -/
theorem continuous_glPositiveOrbitalBoundaryLink (k : ℕ) :
    Continuous (fun v : UpsilonPlus => (glPositiveOrbitalBoundaryLink k v).toProbabilityMeasure) := by
  have heq : (fun v : UpsilonPlus => (glPositiveOrbitalBoundaryLink k v).toProbabilityMeasure) =
      (fun v : UpsilonPlus => (glOrbitalRows (positiveOrbitalParameter v) k).map glOrbitalPositivePart) := by
    funext v
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Measure.coe_toProbabilityMeasure, ProbabilityMeasure.toMeasure_map]
    rw [glPositiveOrbitalBoundaryLink, Kernel.map_apply _ continuous_glOrbitalPositivePart.measurable,
      Kernel.comap_apply, glSignedOrbitalBoundaryLink_apply]
    rfl
  rw [heq]
  exact (ProbabilityMeasure.continuous_map continuous_glOrbitalPositivePart).comp
    ((continuous_glOrbitalRows k).comp continuous_positiveOrbitalParameter)

end GLNSpde
