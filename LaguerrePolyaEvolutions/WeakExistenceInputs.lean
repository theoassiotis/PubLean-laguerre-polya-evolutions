module

public import LaguerrePolyaEvolutions.CompletedMartingales
public import GLNSpde.Boundary.PositiveGLPathTightLimit
public import GLNSpde.Entire.RiderValkoLimitSPDE
public import GLNSpde.Entire.HPLimitSPDE
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Weak existence from the enhanced finite path limits for the three
branches of Theorem 1.2 of Assiotis–Li, arXiv:2611.08073v1. -/

@[expose] public section

open Filter MeasureTheory TopologicalSpace
open GLNSpde GLNSpde.Draft
open scoped Topology

namespace LaguerrePolyaEvolutions

private instance : PseudoMetrizableSpace UpsilonPlus :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : UpsilonPlus → PositiveData)).isInducing.pseudoMetrizableSpace

private instance : PseudoMetrizableSpace Upsilon :=
  (Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (Subtype.val : Upsilon → SignedData)).isInducing.pseudoMetrizableSpace

private theorem startsAt_of_graph {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    [MeasurableSpace T] [BorelSpace T] [MeasurableSingletonClass T]
    {μ : PathLaw S} {ν : PathLaw T} {x : S} {y : T}
    {R : Path S → Path T → Prop} (hR : graphLaw R μ ν) (hμ : startsAt μ x)
    (hEval : ∀ p q, R p q → p 0 = x → q 0 = y) : startsAt ν y := by
  obtain ⟨f, hf, hgraph, hmap⟩ := hR
  have hA : MeasurableSet {q : Path T | q 0 = y} :=
    (ContinuousMap.measurable_eval (0 : Time)) (measurableSet_singleton y)
  change ∀ᵐ q ∂(ν : Measure (Path T)), q 0 = y
  rw [← hmap, ae_map_iff hf.aemeasurable hA]
  filter_upwards [hgraph, hμ] with p hp hp0
  exact hEval p (f p) hp hp0

private theorem startsAt_map_of_eval {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    [MeasurableSpace T] [BorelSpace T] [MeasurableSingletonClass T] {μ : PathLaw S} {x : S}
    {f : Path S → Path T} (hf : Measurable f) (e : S → T)
    (hEval : ∀ p, f p 0 = e (p 0)) (hμ : startsAt μ x) : startsAt (μ.map f) (e x) := by
  apply startsAt_of_graph (R := fun p q => q = f p) ⟨f, hf, ae_of_all _ (fun _ => rfl), rfl⟩ hμ
  intro p q hq hp
  rw [hq, hEval, hp]

private theorem startsAt_of_enhanced_weakLimit {S : Type} [TopologicalSpace S] [T2Space S]
    [PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    {νN : ℕ → PathLaw S} {ν : PathLaw S} {vN : ℕ → S} {v : S}
    (hν : Tendsto νN atTop (𝓝 ν)) (hv : Tendsto vN atTop (𝓝 v))
    (hstarts : ∀ n, startsAt (νN n) (vN n)) : startsAt ν v := by
  have hEval (n : ℕ) : evaluationLaw (νN n) 0 = diracProba (vN n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((νN n : Measure (Path S)).map (fun p => p 0)) = Measure.dirac (vN n)
    rw [Measure.map_congr (hstarts n), Measure.map_const, measure_univ, one_smul]
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous νN ν hν
    (continuous_eval_const (0 : Time))
  change Tendsto (fun n => evaluationLaw (νN n) 0) atTop (𝓝 (evaluationLaw ν 0)) at h
  simp_rw [hEval] at h
  have he := tendsto_nhds_unique h ((continuous_diracProba.tendsto v).comp hv)
  have hmap := congrArg ProbabilityMeasure.toMeasure he
  change (ν : Measure (Path S)).map (fun p => p 0) = Measure.dirac v at hmap
  have h0 : ∀ᵐ w ∂(ν : Measure (Path S)).map (fun p => p 0), w = v := by
    rw [hmap]
    exact ae_eq_dirac id
  exact ae_of_ae_map (ContinuousMap.measurable_eval 0).aemeasurable h0

/-- The enhanced path limit of the checked closed finite GL laws yields a
weak law at every prescribed positive entire function. -/
theorem gl_admitsLaw_of_enhancedPathLimit (θ : ℝ) {X : PathFamily UpsilonPlus}
    (hX : glEnhancedPathLimit (fun _ x => closedGLFiniteLaw θ x) X) (g : EPlus) :
    AdmitsLaw Subtype.val (positiveDrift θ .gl) Q g
      (positiveCanonicalPathLaw (X (positiveCanonicalHomeomorph.symm g))) := by
  let v := positiveCanonicalHomeomorph.symm g
  obtain ⟨νN, hgraph, hν⟩ := hX v (positiveApproximation v) (tendsto_positiveApproximation v)
  have hν' := hν.congr (fun n => (glFiniteEnhancedLaw_graph_iff _ _).mp (hgraph n))
  have hstart := glFiniteEnhancedWeakLimit_startsAt θ (positiveApproximation v) v
    (tendsto_positiveApproximation v) (X v) hν'
  have hstart' := startsAt_map_of_eval positiveCanonicalPathHomeomorph.continuous.measurable
    positiveCanonicalHomeomorph (fun _ => rfl) hstart
  exact gl_admitsLaw_of_solvesSPDE θ
    (glSPDE_of_glEnhancedPathLimit θ (closedGLFiniteFamily_specifiesFiniteLaws θ) hX v)
    (by simpa only [positiveCanonicalPathLaw, v, Homeomorph.apply_symm_apply] using hstart')

/-- The checked GL tightness-to-limit theorem reduces positive GL existence
to tightness for the enhanced laws of the closed finite family. -/
theorem gl_exists_admitsLaw_of_finiteEnhancedPathTight (θ : ℝ)
    (hT : glFiniteEnhancedPathTight θ) (g : EPlus) :
    ∃ μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift θ .gl) Q g μ := by
  obtain ⟨X, hX, _⟩ := glEnhancedPathLimit_existsUnique_of_tight θ hT
  exact ⟨_, gl_admitsLaw_of_enhancedPathLimit θ hX.2 g⟩

/-- A supplied enhanced Rider–Valkó limit, with its exact raw finite SDE
and deterministic finite starts, realizes the weak law at the limiting start. -/
theorem riderValko_admitsLaw_of_enhancedPathLimit (νpar : ℝ)
    (a : (n : ℕ) → WPlus (n + 1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val))
    (μN : (n : ℕ) → PathLaw (WPlus (n + 1)))
    (hSDE : ∀ n, startsAt (μN n) (a n) ∧
      solvesSDE (μN n) (fun x i => x.val i) (fun x i => rvItoDiffusion x.val i)
        (fun x i => rvFiniteDrift νpar x.val i))
    (νN : ℕ → PathLaw UpsilonPlus) (ν : PathLaw UpsilonPlus)
    (hGraph : ∀ n, graphLaw (fun p q => ∀ t, (q t).val = positiveEmbedding (p t).val) (μN n) (νN n))
    (hν : Tendsto νN atTop (𝓝 ν)) :
    AdmitsLaw Subtype.val (positiveDrift (-νpar) .riderValko) Q
      (positiveCanonicalHomeomorph v) (positiveCanonicalPathLaw ν) := by
  have hstartN (n : ℕ) : startsAt (νN n) (glFiniteEnhancedRow (a n)) :=
    startsAt_of_graph (hGraph n) (hSDE n).1 (fun p q hq hp => by
      apply Subtype.ext
      change (q 0).val = positiveEmbedding (a n).val
      simpa only [hp] using hq 0)
  have hv : Tendsto (fun n => glFiniteEnhancedRow (a n)) atTop (𝓝 v) :=
    tendsto_subtype_rng.mpr ha
  have hstart := startsAt_of_enhanced_weakLimit hν hv hstartN
  have hstart' := startsAt_map_of_eval positiveCanonicalPathHomeomorph.continuous.measurable
    positiveCanonicalHomeomorph (fun _ => rfl) hstart
  exact riderValko_admitsLaw_of_solvesSPDE νpar
    (rvLimitSPDE_of_enhanced_positive_path_limit_successor νpar μN
      (fun n => (hSDE n).2) νN ν hGraph hν) hstart'

/-- A supplied enhanced Cauchy limit, with the exact raw finite Hua–Pickrell
SDE and deterministic finite starts, realizes the weak law at the limiting start. -/
theorem huaPickrell_admitsLaw_of_enhancedPathLimit (s : ℂ)
    (a : (n : ℕ) → W (n + 1)) (v : Upsilon)
    (ha : Tendsto (fun n => signedEmbedding (a n).val) atTop (𝓝 v.val))
    (μN : (n : ℕ) → PathLaw (W (n + 1)))
    (hSDE : ∀ n, startsAt (μN n) (a n) ∧
      solvesSDE (μN n) (fun x i => x.val i) (fun x i => hpFiniteDiffusion x.val i)
        (fun x i => hpFiniteDrift s x.val i))
    (νN : ℕ → PathLaw Upsilon) (ν : PathLaw Upsilon)
    (hGraph : ∀ n, graphLaw (fun p q => ∀ t, (q t).val = signedEmbedding (p t).val) (μN n) (νN n))
    (hν : Tendsto νN atTop (𝓝 ν)) :
    AdmitsLaw Subtype.val (signedDrift s.re s.im) QHP
      (signedCanonicalHomeomorph v) (signedCanonicalPathLaw ν) := by
  have hstartN (n : ℕ) : startsAt (νN n) (finiteSignedState (a n)) :=
    startsAt_of_graph (hGraph n) (hSDE n).1 (fun p q hq hp =>
      Subtype.ext (by simpa only [finiteSignedState_data, hp] using hq 0))
  have hv : Tendsto (fun n => finiteSignedState (a n)) atTop (𝓝 v) :=
    tendsto_subtype_rng.mpr (by simpa only [finiteSignedState_data] using ha)
  have hstart := startsAt_of_enhanced_weakLimit hν hv hstartN
  have hstart' := startsAt_map_of_eval signedCanonicalPathHomeomorph.continuous.measurable
    signedCanonicalHomeomorph (fun _ => rfl) hstart
  exact huaPickrell_admitsLaw_of_solvesSPDE s
    (hpSPDE_of_enhanced_signed_path_limit_successor s μN (fun n => (hSDE n).2) νN ν hGraph hν) hstart'

/-- The GL path-limit input for all real parameters. -/
def GLEnhancedPathLimitInput : Prop :=
  ∀ θ : ℝ, ∃ X : PathFamily UpsilonPlus, glEnhancedPathLimit (fun _ x => closedGLFiniteLaw θ x) X

/-- The exact Rider–Valkó enhanced limits needed at every enhanced start. -/
def RiderValkoEnhancedPathLimitInput : Prop :=
  ∀ (νpar : ℝ) (v : UpsilonPlus),
    ∃ (a : (n : ℕ) → WPlus (n + 1)) (μN : (n : ℕ) → PathLaw (WPlus (n + 1)))
      (νN : ℕ → PathLaw UpsilonPlus) (ν : PathLaw UpsilonPlus),
      Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val) ∧
      (∀ n, startsAt (μN n) (a n) ∧
        solvesSDE (μN n) (fun x i => x.val i) (fun x i => rvItoDiffusion x.val i)
          (fun x i => rvFiniteDrift νpar x.val i)) ∧
      (∀ n, graphLaw (fun p q => ∀ t, (q t).val = positiveEmbedding (p t).val) (μN n) (νN n)) ∧
      Tendsto νN atTop (𝓝 ν)

/-- The exact Hua–Pickrell enhanced limits needed at every enhanced start. -/
def HuaPickrellEnhancedPathLimitInput : Prop :=
  ∀ (s : ℂ) (v : Upsilon),
    ∃ (a : (n : ℕ) → W (n + 1)) (μN : (n : ℕ) → PathLaw (W (n + 1)))
      (νN : ℕ → PathLaw Upsilon) (ν : PathLaw Upsilon),
      Tendsto (fun n => signedEmbedding (a n).val) atTop (𝓝 v.val) ∧
      (∀ n, startsAt (μN n) (a n) ∧
        solvesSDE (μN n) (fun x i => x.val i) (fun x i => hpFiniteDiffusion x.val i)
          (fun x i => hpFiniteDrift s x.val i)) ∧
      (∀ n, graphLaw (fun p q => ∀ t, (q t).val = signedEmbedding (p t).val) (μN n) (νN n)) ∧
      Tendsto νN atTop (𝓝 ν)

/-- The checked compact-open GL tightness route supplies the GL path-limit input. -/
theorem glEnhancedPathLimitInput_of_finiteEnhancedPathTight
    (hT : ∀ θ : ℝ, glFiniteEnhancedPathTight θ) : GLEnhancedPathLimitInput := by
  intro θ
  obtain ⟨X, hX, _⟩ := glEnhancedPathLimit_existsUnique_of_tight θ (hT θ)
  exact ⟨X, hX.2⟩

theorem positive_weakExistence_of_enhancedPathLimits (hGL : GLEnhancedPathLimitInput)
    (hRV : RiderValkoEnhancedPathLimitInput) :
    ∀ (θ : ℝ) (branch : PositiveBranch) (g : EPlus),
      ∃ μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift θ branch) Q g μ := by
  intro θ branch g
  cases branch with
  | gl =>
    obtain ⟨X, hX⟩ := hGL θ
    exact ⟨_, gl_admitsLaw_of_enhancedPathLimit θ hX g⟩
  | riderValko =>
    let v := positiveCanonicalHomeomorph.symm g
    obtain ⟨a, μN, νN, ν, ha, hSDE, hGraph, hν⟩ := hRV (-θ) v
    exact ⟨_, by simpa only [neg_neg, v, Homeomorph.apply_symm_apply] using
      riderValko_admitsLaw_of_enhancedPathLimit (-θ) a v ha μN hSDE νN ν hGraph hν⟩

theorem signed_weakExistence_of_enhancedPathLimits (hHP : HuaPickrellEnhancedPathLimitInput) :
    ∀ (a b : ℝ) (g : E), ∃ μ : PathLaw E, AdmitsLaw Subtype.val (signedDrift a b) QHP g μ := by
  intro a b g
  let v := signedCanonicalHomeomorph.symm g
  obtain ⟨x, μN, νN, ν, hx, hSDE, hGraph, hν⟩ := hHP ⟨a, b⟩ v
  exact ⟨_, by simpa only [v, Homeomorph.apply_symm_apply] using
    huaPickrell_admitsLaw_of_enhancedPathLimit ⟨a, b⟩ x v hx μN hSDE νN ν hGraph hν⟩

end LaguerrePolyaEvolutions
