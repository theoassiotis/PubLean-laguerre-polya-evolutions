module

public import GLNSpde.Boundary.PositiveGLFixedTimeProjected
public import GLNSpde.Entire.PositiveCompact

/-! Compact-local uniform approximation of pure positive boundary
projections by the genuine finite Haar corners, with normalized mass bounded.
The proof splices violating ranks into the canonical positive approximation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology BigOperators Classical BoundedContinuousFunction
namespace GLNSpde
open Draft

private instance : PseudoMetrizableSpace UpsilonPlus :=
  (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : UpsilonPlus → PositiveData)).isInducing.pseudoMetrizableSpace

private def glPositiveSplice (N : ℕ → ℕ) (x : (i : ℕ) → WPlus (N i+1)) (v : UpsilonPlus)
    (n : ℕ) : WPlus (n+1) := by
  classical
  exact if h : ∃ i, N i = n then h.choose_spec ▸ x h.choose else positiveApproximation v n

private theorem glPositiveSplice_at (N : ℕ → ℕ) (hN : Function.Injective N)
    (x : (i : ℕ) → WPlus (N i+1)) (v : UpsilonPlus) (i : ℕ) :
    glPositiveSplice N x v (N i) = x i := by
  unfold glPositiveSplice
  split
  · rename_i h
    have hi : h.choose = i := hN h.choose_spec
    apply eq_of_heq
    apply (eqRec_heq (φ := fun n => WPlus (n+1)) h.choose_spec (x h.choose)).trans
    exact (Sigma.mk.inj (congrArg (fun j => (⟨N j, x j⟩ : Sigma fun n => WPlus (n+1))) hi)).2
  · rename_i h
    exact False.elim (h ⟨i, rfl⟩)

private theorem glPositiveSplice_tendsto (N : ℕ → ℕ) (hN : StrictMono N)
    (x : (i : ℕ) → WPlus (N i+1)) (v : UpsilonPlus)
    (hx : Tendsto (fun i => positiveEmbedding (x i).val) atTop (𝓝 v.val)) :
    Tendsto (fun n => positiveEmbedding (glPositiveSplice N x v n).val) atTop (𝓝 v.val) := by
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨I, hI⟩ := eventually_atTop.mp (hx.eventually hU)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((tendsto_positiveApproximation v).eventually hU)
  filter_upwards [eventually_ge_atTop (max (N I) J)] with n hn
  change positiveEmbedding (glPositiveSplice N x v n).val ∈ U
  by_cases h : ∃ i, N i = n
  · obtain ⟨i, rfl⟩ := h
    rw [glPositiveSplice_at N hN.injective]
    exact hI i (hN.le_iff_le.mp ((le_max_left _ _).trans hn))
  · rw [glPositiveSplice, dite_eq_right h]
    exact hJ n ((le_max_right _ _).trans hn)

/-- Pure projection convergence along any strictly increasing sequence of
source ranks, for arbitrary enhanced-converging rows at those ranks. -/
theorem glPositiveFiniteOrbitalLaw_tendsto_subsequence (k : ℕ) (M : ℕ → ℕ) (hM : StrictMono M)
    (x : (i : ℕ) → WPlus (k+M i+1)) (v : UpsilonPlus)
    (hx : Tendsto (fun i => positiveEmbedding (x i).val) atTop (𝓝 v.val)) :
    Tendsto (fun i => glPositiveFiniteOrbitalLaw k (M i) (x i)) atTop
      (𝓝 (glPositiveOrbitalBoundaryLink k v).toProbabilityMeasure) := by
  let N (i : ℕ) := k + M i
  have hN : StrictMono N := fun i j hij => Nat.add_lt_add_left (hM hij) k
  let a := glPositiveSplice N x v
  have ha := glPositiveSplice_tendsto N hN x v hx
  have h := (glPositiveFiniteOrbitalLaw_tendsto a v ha k).comp hM.tendsto_atTop
  have he (i : ℕ) : a (k+M i) = x i := glPositiveSplice_at N hN.injective x v i
  simpa only [Function.comp_def, he] using h

/-- The true finite corner expectation approximates the boundary-link
expectation uniformly over every normalized-trace sublevel. -/
theorem glPositiveFiniteOrbitalLaw_uniform_mass (k : ℕ) (f : WPlus (k+1) →ᵇ ℝ) (C : ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ x : WPlus (k+m+1), (glFiniteEnhancedRow x).val.2 ≤ C →
      |(∫ y, f y ∂(glPositiveFiniteOrbitalLaw k m x : Measure (WPlus (k+1)))) -
        (∫ y, f y ∂glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x))| < ε := by
  classical
  rw [eventually_atTop]
  by_contra! hbad
  have hbad' : ∀ N : ℕ, ∃ m > N, ∃ x : WPlus (k+m+1),
      (glFiniteEnhancedRow x).val.2 ≤ C ∧ ε ≤
        |(∫ y, f y ∂(glPositiveFiniteOrbitalLaw k m x : Measure (WPlus (k+1)))) -
          (∫ y, f y ∂glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x))| := by
    intro N
    obtain ⟨m, hm, x, hx, he⟩ := hbad (N+1)
    exact ⟨m, by omega, x, hx, he⟩
  obtain ⟨M, hM, hrows⟩ := Nat.exists_strictMono_subsequence hbad'
  choose x hx he using hrows
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_positiveMassSublevel C).tendsto_subseq hx
  have hi := glPositiveFiniteOrbitalLaw_tendsto_subsequence k (M ∘ φ) (hM.comp hφ)
    (fun i => x (φ i)) v ((continuous_subtype_val.tendsto v).comp hlim)
  have hL := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hi f
  have hR := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
    (continuous_glPositiveOrbitalBoundaryLink k)).tendsto v |>.comp hlim
  have hz : Tendsto (fun i =>
      |(∫ y, f y ∂(glPositiveFiniteOrbitalLaw k (M (φ i)) (x (φ i)) : Measure (WPlus (k+1)))) -
        (∫ y, f y ∂glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow (x (φ i))))|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Measure.coe_toProbabilityMeasure, sub_self, abs_zero] using (hL.sub hR).abs
  exact (not_le_of_gt hε) (ge_of_tendsto hz (Eventually.of_forall fun i => he (φ i)))

end GLNSpde
