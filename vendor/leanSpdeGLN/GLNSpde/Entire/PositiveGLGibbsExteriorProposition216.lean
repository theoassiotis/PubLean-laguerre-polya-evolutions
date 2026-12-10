import GLNSpde.Entire.PositiveGLGibbsExterior
import GLNSpde.Entire.PositiveGLGibbsFinite

/-! Proposition 2.16 for the actual strict-start GL boundary law. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction

namespace GLNSpde
open Draft

/-- The logarithms of the positive GL boundary coordinates satisfy
exponential Brownian Gibbs resampling, with the strict-start hypothesis
and the exterior sigma-algebra of Proposition 2.16. -/
theorem proposition216_exponentialBrownianGibbs (θ : ℝ) (v : UpsilonPlus)
    (hv : strictPositive v.val.1) :
    exponentialBrownianGibbs (glBoundaryPathFamily θ v) := by
  obtain ⟨x, hx⟩ := exists_strictGLApproximation v
  obtain ⟨μN, hgraph, hμ⟩ := (glBoundaryPathFamily_spec θ).2 v (fun n => (x n).val) hx
  have ht := hμ.congr fun n => (glFiniteEnhancedLaw_graph_iff _ _).mp (hgraph n)
  apply exponentialBrownianGibbs_of_weak ht (proposition25_strict θ v hv)
  intro l k a b _ hab f G _ hG hGb
  filter_upwards [eventually_ge_atTop (l+k)] with n hn
  have hrank : l+k < n+1 := Nat.lt_succ_of_le hn
  have hGB : ∀ p, ‖G p‖ ≤ 1 := fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hGb p).1]
    exact (hGb p).2
  have hh := glFiniteEnhancedLaw_gibbs_test θ (x n) hrank hab f f.continuous.measurable
    ⟨‖f‖, f.norm_coe_le_norm⟩ G hG ⟨1, hGB⟩
  refine hh.trans (integral_congr_ae ?_)
  filter_upwards [glFiniteEnhancedLaw_pos_ae θ (x n)] with p hp
  have hs : glGibbsLoggedAvoiding p l k a b = avoiding p l k a b := by
    ext q
    exact glGibbsStrictAvoidance_iff_of_walls_pos p l k a b
      (fun t => hp t.val (l+k) hrank) (fun hl t => hp t.val (l-1) (by omega)) q
  rw [glGibbsConditionalKernel_apply, hs]

end GLNSpde
