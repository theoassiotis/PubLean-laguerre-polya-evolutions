module

public import GLNSpde.Finite.ClosedGLFeller
public import GLNSpde.Finite.GLSymmetricTransitionDynkin
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! The generator on restrictions of compactly supported symmetric tests. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ZeroAtInfty BoundedContinuousFunction

namespace GLNSpde
open Draft

variable {n : ℕ}

/-- Every compactly supported symmetric test solves the finite martingale
problem at all closed starts, including repeated positive and zero coordinates. -/
theorem closedGLFiniteLaw_glSymmetricResidual_martingale (θ : ℝ) (x : WPlus n)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : ∀ y (e : Equiv.Perm (Fin n)), f (fun k => y (e k)) = f y) :
    Martingale (fun t p => glSymmetricResidual θ f hf p t) pathFiltration
      (closedGLFiniteLaw θ x : Measure (Path (WPlus n))) :=
  glSymmetricResidual_martingale_of_local θ f hf hc hs _
    (finiteGL_glSymmetricResidual_isLocalMartingale θ _ (closedGLFiniteLaw_solvesSDE θ x) f hf hc hs)

/-- The full closed-chamber Dynkin formula, integrated along the actual
finite Markov dynamics. -/
theorem closedGLFiniteLaw_dynkin (θ : ℝ) (x : WPlus n)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : ∀ y (e : Equiv.Perm (Fin n)), f (fun k => y (e k)) = f y) (T : Time) :
    (∫ p : Path (WPlus n), f (p T).val ∂(closedGLFiniteLaw θ x : Measure _)) =
      f x.val + timeIntegral (fun r => ∫ p : Path (WPlus n), glSymmetricGenerator θ f (p r).val
        ∂(closedGLFiniteLaw θ x : Measure _)) T :=
  finitePathLaw_glSymmetricDynkin_of_martingale θ x (closedGLFiniteLaw θ x) (closedGLFiniteLaw_start θ x)
    f hf hc hs (closedGLFiniteLaw_glSymmetricResidual_martingale θ x f hf hc hs) T

theorem isClosed_wPlusCarrier : IsClosed {x : Fin n → ℝ | Antitone x ∧ ∀ i, 0 ≤ x i} := by
  rw [ofPred_and, ofPred_forall]
  exact isClosed_antitone.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))

/-- Restrict a compactly supported continuous ambient test to the closed
positive chamber as a function vanishing at infinity. -/
def glRestrictionC0 (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    C₀(WPlus n, ℝ) :=
  ⟨⟨f ∘ Subtype.val, hf.comp continuous_subtype_val⟩,
    (hc.comp_isClosedEmbedding (IsClosed.isClosedEmbedding_subtypeVal isClosed_wPlusCarrier)).is_zero_at_infty⟩

set_option maxHeartbeats 800000 in
/-- Uniform right-generator limit for a symmetric compactly supported
test. This checks inclusion in the generator domain and identifies its value. -/
theorem closedGLTransitionAction_symm_generator (θ : ℝ) (f : (Fin (n + 1) → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : ∀ y (e : Equiv.Perm (Fin (n + 1))), f (fun k => y (e k)) = f y) :
    ∃ F : Time → C₀(WPlus (n + 1), ℝ), ∃ G : C₀(WPlus (n + 1), ℝ),
      (∀ t x, F t x = closedGLTransitionAction θ t (glRestrictionC0 f hf.continuous hc).toBCF x) ∧
      (∀ x, G x = glSymmetricGenerator θ f x.val) ∧
      Tendsto (fun t : Time => (t : ℝ)⁻¹ • (F t - glRestrictionC0 f hf.continuous hc))
        (𝓝[>] 0) (𝓝 G) := by
  let F₀ := glRestrictionC0 f hf.continuous hc
  have hg := continuous_glSymmetricGenerator θ f hf
  have hgc : HasCompactSupport (glSymmetricGenerator θ f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_glSymmetricGenerator_subset θ f hf hs)
  let G₀ := glRestrictionC0 (glSymmetricGenerator θ f) hg hgc
  obtain ⟨F, hF, _⟩ := glFiniteC0Action θ F₀
  obtain ⟨G, hG, hlim⟩ := glFiniteC0Action θ G₀
  refine ⟨F, G₀, hF, fun _ => rfl, ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (Metric.tendstoUniformly_iff.mpr ?_)⟩
  intro ε hε
  have hn := Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hδG⟩ := Metric.eventually_nhds_iff.mp hn
  have hδ₀ : (0 : Time) < δ.toNNReal := Real.toNNReal_pos.mpr hδ
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ₀)] with t ht htδ
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show (0 : Time) < t from ht)
  intro x
  have hDyn := closedGLFiniteLaw_dynkin θ x f hf hc hs t
  change closedGLTransitionAction θ t F₀.toBCF x = F₀ x +
    timeIntegral (fun s => closedGLTransitionAction θ s G₀.toBCF x) t at hDyn
  let ψ (r : ℝ) := closedGLTransitionAction θ r.toNNReal G₀.toBCF x
  have hψ : Continuous ψ := (closedGLTransitionAction_joint θ G₀.toBCF).comp
    (continuous_real_toNNReal.prodMk continuous_const)
  have hInt : (∫ r in (0 : ℝ)..(t : ℝ), ψ r - G₀ x) =
      F t x - F₀ x - (t : ℝ) * G₀ x := by
    rw [intervalIntegral.integral_sub (hψ.intervalIntegrable _ _) (intervalIntegrable_const),
      intervalIntegral.integral_const, hF t x, hDyn]
    simp only [timeIntegral, ψ, sub_zero, smul_eq_mul, add_sub_cancel_left]
  have hbound (r : ℝ) (hr : r ∈ uIoc (0 : ℝ) (t : ℝ)) : ‖ψ r - G₀ x‖ ≤ ε / 2 := by
    rw [uIoc_of_le ht0.le] at hr
    have hrδ : dist r.toNNReal 0 < δ := by
      change dist (r.toNNReal : ℝ) 0 < δ
      rw [Real.coe_toNNReal _ hr.1.le, Real.dist_eq, sub_zero, abs_of_nonneg hr.1.le]
      have htδ' : (t : ℝ) < (δ.toNNReal : ℝ) := by
        exact_mod_cast (show t < δ.toNNReal from htδ)
      rw [Real.coe_toNNReal _ hδ.le] at htδ'
      exact hr.2.trans_lt htδ'
    have hh := hδG hrδ
    rw [dist_eq_norm] at hh
    dsimp only [ψ]
    rw [← hG]
    exact (BoundedContinuousFunction.norm_coe_le_norm (G r.toNNReal - G₀).toBCF x).trans hh.le
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hInt, sub_zero, abs_of_pos ht0] at hi
  rw [dist_comm, dist_eq_norm]
  change ‖(t : ℝ)⁻¹ * (F t x - F₀ x) - G₀ x‖ < ε
  have hRewrite : (t : ℝ)⁻¹ * (F t x - F₀ x) - G₀ x =
      (t : ℝ)⁻¹ * (F t x - F₀ x - (t : ℝ) * G₀ x) := by field_simp
  rw [hRewrite, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
  have hb := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr ht0.le)
  have he : (t : ℝ)⁻¹ * (ε / 2 * (t : ℝ)) = ε / 2 := by field_simp
  rw [he] at hb
  exact hb.trans_lt (half_lt_self hε)

end GLNSpde
