module

public import OrbitalBeta.Boundary.ExtremalOrbitalLimit
public import OrbitalBeta.Foundations.FiniteBottomLaw
public import OrbitalBeta.Foundations.WeightedTraceNecessity
public import OrbitalBeta.Boundary.TailBoundaryMap

/-! Precise finite-theta O-V reduction. The all-level bottom Dirichlet
identification remains an explicit OPEN input; only its first two levels
are currently proved in `FiniteBottomLaw`. No principal finite-theta
classification or unconditional finite-theta a.s. O-V theorem is asserted. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta
open Draft Foundations

/-- The exact remaining all-level bottom-law identity. Array index n is
paper level n+1; the Dirichlet law has n+1 weights and preserves multiplicities. -/
def BottomDirichletLaw (t : PositiveTheta) : Prop :=
  ∀ (n : ℕ) (b : Row (n+1)), finiteBottomKernel (.finite t) n b =
    Measure.map (weightedTrace b.val) (dirichletWeights (n+1) t)

theorem continuous_bottomValue : ∀ n, Continuous (bottomValue n)
  | 0 => (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
  | n+1 => (continuous_bottomValue n).comp continuous_fst

theorem bottomValue_eq_prefixRows : ∀ (n : ℕ) (p : OrbitalPrefix (n+1)),
    bottomValue n p = (prefixRows (n+1) p 0).val 0 := by
  intro n
  induction n with
  | zero =>
      intro p
      change p.2.val 0 = (prefixRows 1 p (Fin.last 0)).val 0
      simp only [prefixRows, Fin.lastCases_last]
  | succ n ih =>
      intro p
      change bottomValue n p.1 = (prefixRows (n+2) p (0 : Fin (n+1)).castSucc).val 0
      rw [prefixRows_castSucc]
      exact ih p.1

theorem bottomValue_prefixProjection (n : ℕ) (p : OrbitalPrefix (n+1)) :
    bottomValue 0 (prefixProjection 0 n (Nat.zero_le n) p) = bottomValue n p := by
  rw [bottomValue_eq_prefixRows, prefixProjection, prefixRows_rowsPrefix]
  change (prefixRows (n+1) p 0).val 0 = bottomValue n p
  exact (bottomValue_eq_prefixRows n p).symm

theorem finiteOrbitalProjection_bottom (θ : Theta) (n : ℕ) (b : Row (n+1)) :
    Measure.map (bottomValue 0)
      (finiteOrbitalProjection (dixonAnderson θ) 0 n (Nat.zero_le n) b) =
        finiteBottomKernel θ n b := by
  rw [finiteOrbitalProjection, Kernel.map_apply _ (measurable_prefixProjection 0 n _),
    Measure.map_map (measurable_bottomValue 0) (measurable_prefixProjection 0 n _),
    finiteBottomKernel_apply]
  congr 1
  funext p
  exact bottomValue_prefixProjection n p

def arrayBottomLaw (M : Draft.Law) : ProbabilityMeasure ℝ :=
  (Measure.map (fun a : Draft.Array => (a 0).val 0) (M : Measure Draft.Array)).toProbabilityMeasure

theorem arrayPrefixLaw_bottom (M : Draft.Law) :
    (arrayPrefixLaw M 0).map (bottomValue 0) = arrayBottomLaw M := by
  apply Subtype.ext
  change Measure.map (bottomValue 0) (Measure.map (arrayPrefix 0) (M : Measure Draft.Array)) = _
  rw [Measure.map_map (measurable_bottomValue 0) (measurable_arrayPrefix 0)]
  congr 1

theorem orbitalPrefixLaw_bottom (θ : Theta) (n : ℕ) (a : Draft.Array) :
    (orbitalPrefixLaw θ 0 n a).map (bottomValue 0) =
      (finiteBottomKernel θ n (a n)).toProbabilityMeasure := by
  have h : (orbitalPrefixLaw θ 0 n a).map (bottomValue 0) =
      (finiteBottomKernel θ (0+n) (a (0+n))).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map (bottomValue 0)
      (finiteOrbitalProjection (dixonAnderson θ) 0 (0+n) (Nat.zero_le (0+n)) (a (0+n))) =
        finiteBottomKernel θ (0+n) (a (0+n))
    exact finiteOrbitalProjection_bottom θ (0+n) (a (0+n))
  exact h.trans (congrArg (fun N => (finiteBottomKernel θ N (a N)).toProbabilityMeasure) (Nat.zero_add n))

/-- Unconditional scalar bottom-law weak convergence from the actual full
finite-prefix orbital approximation, using a proved continuous real projection. -/
theorem extremal_bottomLaw_ae_tendsto (θ : Theta) (M : Draft.Law)
    (hM : Draft.Extremal (dixonAnderson θ) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      Tendsto (fun n => (finiteBottomKernel θ n (a n)).toProbabilityMeasure)
        atTop (𝓝 (arrayBottomLaw M)) := by
  filter_upwards [extremal_orbitalPrefixLaw_ae_tendsto θ M hM] with a ha
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => orbitalPrefixLaw θ 0 n a) (arrayPrefixLaw M 0) (ha 0) (continuous_bottomValue 0)
  have hseq : (fun n => (orbitalPrefixLaw θ 0 n a).map (bottomValue 0)) =
      (fun n => (finiteBottomKernel θ n (a n)).toProbabilityMeasure) :=
    funext fun n => orbitalPrefixLaw_bottom θ n a
  rw [hseq, arrayPrefixLaw_bottom M] at h
  exact h

/-- Conditional only on the displayed all-level bottom Dirichlet identity. -/
theorem extremal_dirichletTraceLaw_ae_tendsto_of_bottomDirichletLaw
    (t : PositiveTheta) (hbottom : BottomDirichletLaw t) (M : Draft.Law)
    (hM : Draft.Extremal (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      Tendsto (fun n => ((dirichletWeights (n+1) t).map (weightedTrace (a n).val)).toProbabilityMeasure)
        atTop (𝓝 (arrayBottomLaw M)) := by
  change ∀ n b, finiteBottomKernel (.finite t) n b =
    Measure.map (weightedTrace b.val) (dirichletWeights (n+1) t) at hbottom
  filter_upwards [extremal_bottomLaw_ae_tendsto (.finite t) M hM] with a ha
  simpa only [hbottom] using ha

/-- Exact remaining-input reduction: the scalar Dirichlet-trace necessity
theorem is supplied unconditionally; only `BottomDirichletLaw t` remains open. -/
theorem extremal_finite_ae_hasOVLimit_of_bottomDirichletLaw
    (t : PositiveTheta) (hbottom : BottomDirichletLaw t) (M : Draft.Law)
    (hM : Draft.Extremal (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array), HasOVLimit a := by
  filter_upwards [extremal_dirichletTraceLaw_ae_tendsto_of_bottomDirichletLaw t hbottom M hM]
    with a ha
  obtain ⟨ω,hω,_⟩ := exists_ovLimit_of_weightedTraceLaw_convergence t a (arrayBottomLaw M) ha
  exact ⟨ω,hω⟩

/-- A unique deterministic O-V parameter conditional on the explicit
all-level bottom-law identity. No unconditional finite-theta recovery claim. -/
theorem extremal_finite_unique_ov_parameter_of_bottomDirichletLaw
    (t : PositiveTheta) (hbottom : BottomDirichletLaw t) (M : Draft.Law)
    (hM : Draft.Extremal (dixonAnderson (.finite t)) M) :
    ∃! ω : Omega, ∀ᵐ a ∂(M : Measure Draft.Array), OVLimit a ω :=
  extremal_unique_ov_parameter_of_ae_hasOVLimit hM
    (extremal_finite_ae_hasOVLimit_of_bottomDirichletLaw t hbottom M hM)

end OrbitalBeta
