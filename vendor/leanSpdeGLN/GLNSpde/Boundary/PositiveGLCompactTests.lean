module

public import GLNSpde.Boundary.PositiveGLLinkedTests
public import GLNSpde.Boundary.PositiveGLBoundaryFeller
import Mathlib.Order.Filter.Finite
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Compact sets of finite-level tests and properness of the finite embeddings. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ZeroAtInfty BoundedContinuousFunction BigOperators

namespace GLNSpde
open Draft OrbitalBeta.Foundations

/-- Pullback by the enhanced embedding takes finite-level starts escaping to
infinity to enhanced starts escaping to infinity. The rank is held fixed. -/
theorem glFiniteEnhancedRow_tendsto_cocompact (n : ℕ) :
    Tendsto (glFiniteEnhancedRow (n := n+1)) (cocompact (WPlus (n+1))) (cocompact UpsilonPlus) := by
  rw [Filter.tendsto_def]
  intro S hS
  obtain ⟨K, hK, hKS⟩ := mem_cocompact.mp hS
  obtain ⟨R, hR⟩ := (hK.image (continuous_snd.comp continuous_subtype_val)).bddAbove
  refine mem_cocompact.mpr ⟨{x : WPlus (n+1) | x.val 0 ≤ (n+1 : ℕ) * R},
    compact_GL_largestSublevel _, ?_⟩
  intro x hx
  apply hKS
  intro hxK
  have hm : (glFiniteEnhancedRow x).val.2 ≤ R := hR (mem_image_of_mem _ hxK)
  have htop : scaledRow x.val 0 ≤ (glFiniteEnhancedRow x).val.2 :=
    Finset.single_le_sum (fun i _ => div_nonneg (x.property.2 i) (by positivity))
      (Finset.mem_univ (0 : Fin (n+1)))
  apply hx
  change x.val 0 ≤ ((n+1 : ℕ) : ℝ) * R
  have h := (div_le_iff₀ (by positivity : 0 < ((n+1 : ℕ) : ℝ))).mp (htop.trans hm)
  simpa only [mul_comm] using h

private theorem norm_integral_test_sub {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (f g : C₀(E, ℝ)) :
    ‖(∫ x, f x ∂μ) - ∫ x, g x ∂μ‖ ≤ ‖f - g‖ := by
  have hf : Integrable (fun x => f x) μ := f.toBCF.integrable μ
  have hg : Integrable (fun x => g x) μ := g.toBCF.integrable μ
  rw [← integral_sub hf hg]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun x =>
    (f - g).toBCF.norm_coe_le_norm x)).trans_eq (by simp)

/-- The all-start link approximation is uniform on compact subsets of
the lower-rank test space in its supremum norm. -/
theorem glFiniteLinkedTest_uniform_compact (k : ℕ) {K : Set C₀(WPlus (k+1), ℝ)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ f ∈ K, ∀ x : WPlus (k+m+1),
      ‖glFiniteLinkedTest k m f.toBCF x -
        glBoundaryLinkedTest k f.toBCF (glFiniteEnhancedRow x)‖ < ε := by
  obtain ⟨S, _, hS, hcover⟩ := hK.finite_cover_balls (show 0 < ε / 4 by positivity)
  have h := hS.eventually_all.mpr (fun g _ => glFiniteLinkedTest_uniform_C0 k g (half_pos hε))
  filter_upwards [h] with m hm
  intro f hf x
  obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.mp (hcover hf)
  have hnear : ‖f - g‖ < ε / 4 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hfg
  let μ := glPositiveDownRowKernel k m x
  let ν := glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x)
  let U (a : C₀(WPlus (k+1), ℝ)) := ∫ y, a y ∂μ
  let V (a : C₀(WPlus (k+1), ℝ)) := ∫ y, a y ∂ν
  have hmid : ‖U g - V g‖ < ε / 2 := hm g hg x
  change ‖U f - V f‖ < ε
  rw [show U f - V f = (U f - U g) + (U g - V g) + (V g - V f) by ring]
  have hleft : ‖U f - U g‖ ≤ ‖f - g‖ := norm_integral_test_sub μ f g
  have hright : ‖V g - V f‖ ≤ ‖f - g‖ := by
    rw [norm_sub_rev (V g) (V f)]
    exact norm_integral_test_sub ν f g
  calc
    _ ≤ ‖U f - U g‖ + ‖U g - V g‖ + ‖V g - V f‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith only [hnear, hmid, hleft, hright]

/-- The boundary orbital link as an action on functions vanishing at infinity. -/
def glBoundaryLinkedC0 (k : ℕ) (f : C₀(WPlus (k+1), ℝ)) : C₀(UpsilonPlus, ℝ) :=
  (glPositiveOrbitalBoundaryLink_mapsC0 k f).choose

theorem glBoundaryLinkedC0_apply (k : ℕ) (f : C₀(WPlus (k+1), ℝ)) (v : UpsilonPlus) :
    glBoundaryLinkedC0 k f v = ∫ y, f y ∂glPositiveOrbitalBoundaryLink k v :=
  (glPositiveOrbitalBoundaryLink_mapsC0 k f).choose_spec v

private theorem boundaryLinkedC0_transition (θ : ℝ) (t : Time) (k : ℕ)
    (f : C₀(WPlus (k+1), ℝ)) (v : UpsilonPlus) :
    (∫ w, glBoundaryLinkedC0 k f w ∂glPositiveBoundaryKernel θ t v) =
      ∫ y, closedGLTransitionAction θ t f.toBCF y ∂glPositiveOrbitalBoundaryLink k v := by
  simp_rw [glBoundaryLinkedC0_apply]
  change (∫ w, (∫ y, f.toBCF y ∂glPositiveOrbitalBoundaryLink k w) ∂glPositiveBoundaryKernel θ t v) = _
  rw [← Kernel.integral_comp (f.toBCF.integrable _), glPositiveBoundaryKernel_intertwines,
    Kernel.integral_comp (f.toBCF.integrable _)]
  simp_rw [closedGLTransitionKernel_integral]

/-- On every linked lower-level test, the finite-to-boundary transition
error is uniform in all upper-row starts and over a bounded time window. -/
theorem glLinkedC0_semigroupApprox (θ : ℝ) (k : ℕ) (f : C₀(WPlus (k+1), ℝ))
    (g : Time → C₀(WPlus (k+1), ℝ)) (hg : Continuous g)
    (hg_apply : ∀ t y, g t y = closedGLTransitionAction θ t f.toBCF y)
    (T : Time) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ t ≤ T, ∀ x : WPlus (k+m+1),
      ‖(∫ y, glBoundaryLinkedC0 k f (glFiniteEnhancedRow y) ∂closedGLTransitionKernel θ t x) -
        ∫ v, glBoundaryLinkedC0 k f v ∂glPositiveBoundaryKernel θ t (glFiniteEnhancedRow x)‖ < ε := by
  let K := g '' Iic T
  have hK : IsCompact K := by
    apply IsCompact.image _ hg
    rw [← Icc_bot]
    exact isCompact_Icc
  filter_upwards [glFiniteLinkedTest_uniform_C0 k f (half_pos hε),
    glFiniteLinkedTest_uniform_compact k hK (half_pos hε)] with m hf htime
  intro t ht x
  let h := glBoundaryLinkedC0 k f
  let L := glFiniteLinkedTest k m f.toBCF
  let μ := closedGLTransitionKernel θ t x
  have hlink (y : WPlus (k+m+1)) : ‖h (glFiniteEnhancedRow y) - L y‖ < ε/2 := by
    rw [norm_sub_rev, show h (glFiniteEnhancedRow y) =
      glBoundaryLinkedTest k f.toBCF (glFiniteEnhancedRow y) from glBoundaryLinkedC0_apply k f _]
    exact hf y
  have hi : Integrable (fun y => h (glFiniteEnhancedRow y)) μ :=
    (h.toBCF.compContinuous ⟨_, continuous_glFiniteEnhancedRow⟩).integrable μ
  have hL : Integrable (fun y => L y) μ := L.integrable μ
  have hleft : ‖(∫ y, h (glFiniteEnhancedRow y) ∂μ) - ∫ y, L y ∂μ‖ ≤ ε/2 := by
    rw [← integral_sub hi hL]
    exact (norm_integral_le_of_norm_le_const (ae_of_all μ fun y => (hlink y).le)).trans_eq (by simp [μ])
  have hffin : (∫ y, L y ∂μ) = glFiniteLinkedTest k m (g t).toBCF x := by
    change (∫ y, glFiniteLinkedTest k m f.toBCF y ∂closedGLTransitionKernel θ t x) = _
    rw [closedGLTransitionKernel_integral, glFiniteLinkedTest_transition]
    change (∫ y, closedGLTransitionAction θ t f.toBCF y ∂glPositiveDownRowKernel k m x) =
      ∫ y, (g t) y ∂glPositiveDownRowKernel k m x
    simp_rw [hg_apply]
  have hbin : (∫ v, h v ∂glPositiveBoundaryKernel θ t (glFiniteEnhancedRow x)) =
      glBoundaryLinkedTest k (g t).toBCF (glFiniteEnhancedRow x) := by
    change (∫ v, glBoundaryLinkedC0 k f v ∂glPositiveBoundaryKernel θ t (glFiniteEnhancedRow x)) = _
    rw [boundaryLinkedC0_transition]
    change (∫ y, closedGLTransitionAction θ t f.toBCF y ∂glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x)) =
      ∫ y, (g t) y ∂glPositiveOrbitalBoundaryLink k (glFiniteEnhancedRow x)
    simp_rw [hg_apply]
  have hright : ‖(∫ y, L y ∂μ) -
      ∫ v, h v ∂glPositiveBoundaryKernel θ t (glFiniteEnhancedRow x)‖ < ε/2 := by
    rw [hffin, hbin]
    exact htime (g t) (mem_image_of_mem g ht) x
  change ‖(∫ y, h (glFiniteEnhancedRow y) ∂μ) -
    ∫ v, h v ∂glPositiveBoundaryKernel θ t (glFiniteEnhancedRow x)‖ < ε
  apply (norm_sub_le_norm_sub_add_norm_sub (∫ y, h (glFiniteEnhancedRow y) ∂μ)
    (∫ y, L y ∂μ) _).trans_lt
  linarith only [hleft, hright]

instance positiveGL_weaklyLocallyCompact : WeaklyLocallyCompactSpace UpsilonPlus where
  exists_compact_mem_nhds v := by
    let M := v.val.2 + 1
    refine ⟨{w : UpsilonPlus | w.val.2 ≤ M}, isCompact_positiveMassSublevel M, ?_⟩
    have hc : Continuous (fun w : UpsilonPlus => w.val.2) := continuous_snd.comp continuous_subtype_val
    exact hc.continuousAt.preimage_mem_nhds (Iic_mem_nhds (lt_add_one _))

instance finiteGL_polishSpace (n : ℕ) : PolishSpace (WPlus n) :=
  isClosed_wPlusCarrier.polishSpace

instance finiteGL_locallyCompact (n : ℕ) : LocallyCompactSpace (WPlus n) :=
  isClosed_wPlusCarrier.locallyCompactSpace

/-- The actual finite enhanced embedding, bundled with its properness at
infinity so that every boundary test has an exact finite pullback. -/
def glFiniteEnhancedMap (n : ℕ) : CocompactMap (WPlus (n+1)) UpsilonPlus where
  toFun := glFiniteEnhancedRow
  continuous_toFun := continuous_glFiniteEnhancedRow
  cocompact_tendsto' := glFiniteEnhancedRow_tendsto_cocompact n

/-- Pullback of C₀ tests by the exact rank-normalized positive embedding. -/
def glFiniteEnhancedPullback (n : ℕ) : C₀(UpsilonPlus, ℝ) →L[ℝ] C₀(WPlus (n+1), ℝ) :=
  (ZeroAtInftyContinuousMap.compLinearMap (glFiniteEnhancedMap n)).mkContinuous 1 (fun f => by
    rw [one_mul]
    change ‖(f.comp (glFiniteEnhancedMap n)).toBCF‖ ≤ ‖f.toBCF‖
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
      f.toBCF.norm_coe_le_norm (glFiniteEnhancedRow x))

theorem glFiniteEnhancedPullback_apply (n : ℕ) (f : C₀(UpsilonPlus, ℝ)) (x : WPlus (n+1)) :
    glFiniteEnhancedPullback n f x = f (glFiniteEnhancedRow x) := rfl

theorem norm_glFiniteEnhancedPullback_le (n : ℕ) (f : C₀(UpsilonPlus, ℝ)) :
    ‖glFiniteEnhancedPullback n f‖ ≤ ‖f‖ := by
  change ‖(glFiniteEnhancedPullback n f).toBCF‖ ≤ ‖f.toBCF‖
  exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
    f.toBCF.norm_coe_le_norm (glFiniteEnhancedRow x)

end GLNSpde
