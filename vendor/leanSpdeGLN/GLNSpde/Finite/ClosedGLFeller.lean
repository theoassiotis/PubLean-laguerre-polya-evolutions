module

public import GLNSpde.Finite.ClosedGLMarkov
public import GLNSpde.Finite.StrictGLInfinity
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! The finite closed action on functions vanishing at infinity. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ZeroAtInfty BoundedContinuousFunction

namespace GLNSpde
open Draft

variable {n : ℕ}

theorem closedGLTransitionAction_joint (θ : ℝ) (f : WPlus n →ᵇ ℝ) :
    Continuous (fun z : Time × WPlus n => closedGLTransitionAction θ z.1 f z.2) := by
  let g : Time × Path (WPlus n) →ᵇ ℝ :=
    f.compContinuous ⟨fun q => q.2 q.1, continuous_eval.comp (continuous_snd.prodMk continuous_fst)⟩
  let M (z : Time × WPlus n) := (diracProba z.1).prod (closedGLFiniteLaw θ z.2)
  have hm : Continuous M := ProbabilityMeasure.continuous_prod.comp
    ((continuous_diracProba.comp continuous_fst).prodMk ((continuous_closedGLFiniteLaw θ n).comp continuous_snd))
  apply ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hm).congr
  intro z
  change (∫ p, g p ∂(M z : Measure (Time × Path (WPlus n)))) = _
  change (∫ p, g p ∂(Measure.dirac z.1).prod (closedGLFiniteLaw θ z.2 : Measure (Path (WPlus n)))) = _
  rw [Measure.dirac_prod]
  have hmk : Measurable (Prod.mk z.1 : Path (WPlus n) → Time × Path (WPlus n)) :=
    measurable_const.prodMk measurable_id
  exact integral_map hmk.aemeasurable g.continuous.measurable.aestronglyMeasurable

@[simp] theorem closedGLTransitionAction_zero (θ : ℝ) (f : WPlus n →ᵇ ℝ) (x : WPlus n) :
    closedGLTransitionAction θ 0 f x = f x := by
  unfold closedGLTransitionAction
  rw [integral_congr_ae ((closedGLFiniteLaw_start θ x).mono (fun p hp => congrArg f hp)), integral_const]
  simp

theorem compact_GL_largestSublevel (R : ℝ) :
    IsCompact {x : WPlus (n + 1) | x.val 0 ≤ R} := by
  let S : Set (Fin (n + 1) → ℝ) := {x | Antitone x ∧ ∀ i, 0 ≤ x i}
  have hc : IsClosed S := by
    change IsClosed {x : Fin (n + 1) → ℝ | Antitone x ∧ ∀ i, 0 ≤ x i}
    rw [ofPred_and, ofPred_forall]
    exact isClosed_antitone.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
  let K : Set (Fin (n + 1) → ℝ) := S ∩ {x | x 0 ≤ R}
  have hK : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := R))
      (hc.inter (isClosed_le (continuous_apply 0) continuous_const)) ?_
    intro x hx
    apply mem_univ_pi.mpr
    intro i
    exact ⟨hx.1.2 i, (hx.1.1 (Fin.zero_le i)).trans hx.2⟩
  refine (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr ?_
  have he : (Subtype.val : WPlus (n + 1) → Fin (n + 1) → ℝ) ''
      {x : WPlus (n + 1) | x.val 0 ≤ R} = K := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.property, ha⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  rwa [he]

private theorem glC0_tail (f : C₀(WPlus (n + 1), ℝ)) :
    ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ y : WPlus (n + 1), R < y.val 0 → ‖f y‖ < ε := by
  intro ε hε
  have he := (Metric.tendsto_nhds.mp (zero_at_infty f)) ε hε
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp he
  have h := (hK.image (show Continuous (fun x : WPlus (n + 1) => x.val 0) from
    (continuous_apply 0).comp continuous_subtype_val)).bddAbove
  obtain ⟨R, hR⟩ := h
  refine ⟨R, fun y hy => ?_⟩
  have hyn : y ∈ Kᶜ := fun hyK => (not_lt_of_ge (hR (mem_image_of_mem _ hyK))) hy
  have hdist := hsub hyn
  change dist (f y) 0 < ε at hdist
  rwa [dist_zero_right] at hdist

/-- Uniform vanishing of the finite actions as the largest coordinate grows,
over any bounded time window and all closed initial rows. -/
theorem closedGLTransitionAction_uniformTail (θ : ℝ) (f : WPlus (n + 1) →ᵇ ℝ) (T : Time)
    (hdense : DenseRange (Subtype.val : StrictWPlus (n + 1) → WPlus (n + 1)))
    (hf : ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ y : WPlus (n + 1), R < y.val 0 → ‖f y‖ < ε) :
    ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ (x : WPlus (n + 1)) (t : Time),
      t ≤ T → R < x.val 0 → ‖closedGLTransitionAction θ t f x‖ < ε := by
  intro ε hε
  by_contra! h
  choose x t ht hx hbad using fun k : ℕ => h (k : ℝ)
  have hex (k : ℕ) : ∃ a : StrictWPlus (n + 1),
      (k : ℝ) < a.val.val 0 ∧
      dist (closedGLTransitionAction θ (t k) f a.val) (closedGLTransitionAction θ (t k) f (x k)) < ε / 2 := by
    have hc : Continuous (closedGLTransitionAction θ (t k) f) :=
      (closedGLTransitionAction_joint θ f).comp (continuous_const.prodMk continuous_id)
    let U : Set (WPlus (n + 1)) := {y | (k : ℝ) < y.val 0} ∩
      (closedGLTransitionAction θ (t k) f) ⁻¹' Metric.ball (closedGLTransitionAction θ (t k) f (x k)) (ε / 2)
    have hU : IsOpen U := (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)).inter
      (Metric.isOpen_ball.preimage hc)
    obtain ⟨a, ha⟩ := hdense.exists_mem_open hU
      ⟨x k, hx k, Metric.mem_ball_self (half_pos hε)⟩
    exact ⟨a, ha⟩
  choose a ha hb using hex
  let e := positiveLogChamberHomeomorph (n + 1)
  let b (k : ℕ) := e.symm (a k)
  have htop : Tendsto (fun k => (expReverseRow (b k)).val.val 0) atTop atTop := by
    have he (k : ℕ) : expReverseRow (b k) = a k := e.apply_symm_apply _
    simp_rw [he]
    exact tendsto_atTop_mono (fun k => (ha k).le) tendsto_natCast_atTop_atTop
  have hr := strictPhysicalTest_tendsto_zero_atInfinity_of_tail θ b t T ht htop f hf
  have hEq (k : ℕ) : closedGLFiniteLaw θ (a k).val = strictCanonicalPhysicalLaw θ (b k) := by
    exact (closedGLFiniteLaw_unique θ (a k).val (strictGLFiniteLaw θ (a k))
      (strictGLFiniteLaw_start θ (a k)) (strictGLFiniteLaw_solvesSDE θ (a k))).symm
  have hlim : Tendsto (fun k => closedGLTransitionAction θ (t k) f (a k).val) atTop (𝓝 0) := by
    simpa only [closedGLTransitionAction, hEq] using hr
  have hev := (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)
  obtain ⟨k, hk⟩ := hev.exists
  have htri := norm_le_norm_add_norm_sub (closedGLTransitionAction θ (t k) f (a k).val)
    (closedGLTransitionAction θ (t k) f (x k))
  rw [dist_zero_right] at hk
  have hdif := hb k
  rw [dist_eq_norm] at hdif
  linarith only [htri, hk, hdif, hbad k]

set_option maxHeartbeats 800000 in
/-- The full closed finite (C_0) action, including strong continuity at
time zero in uniform norm. The actual Markov kernel is its path marginal. -/
theorem glFiniteC0Action (θ : ℝ) (f : C₀(WPlus (n + 1), ℝ)) :
    ∃ g : Time → C₀(WPlus (n + 1), ℝ),
      (∀ t x, g t x = closedGLTransitionAction θ t f.toBCF x) ∧ Tendsto g (𝓝 0) (𝓝 f) := by
  have hU := closedGLTransitionAction_uniformTail θ f.toBCF
  have htail : ∀ T : Time, ∀ ε > (0 : ℝ), ∃ R : ℝ,
      ∀ (x : WPlus (n + 1)) (t : Time), t ≤ T → R < x.val 0 →
        ‖closedGLTransitionAction θ t f.toBCF x‖ < ε :=
    fun T => hU T (denseRange_strictWPlus_val _) (glC0_tail f)
  let g (t : Time) : C₀(WPlus (n + 1), ℝ) :=
    ⟨⟨closedGLTransitionAction θ t f.toBCF,
        (closedGLTransitionAction_joint θ f.toBCF).comp (continuous_const.prodMk continuous_id)⟩, by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨R, hR⟩ := htail t ε hε
      filter_upwards [(compact_GL_largestSublevel (n := n) R).compl_mem_cocompact] with x hx
      rw [dist_zero_right]
      exact hR x t le_rfl (lt_of_not_ge hx)⟩
  refine ⟨g, fun _ _ => rfl, ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (Metric.tendstoUniformly_iff.mpr ?_)⟩
  intro ε hε
  obtain ⟨R, hR⟩ := htail 1 (ε / 4) (by positivity)
  obtain ⟨S, hS⟩ := glC0_tail f (ε / 4) (by positivity)
  let K : Set (WPlus (n + 1)) := {x | x.val 0 ≤ max R S}
  have hK : IsCompact K := compact_GL_largestSublevel _
  have hc : Continuous (fun p : Time × WPlus (n + 1) =>
      closedGLTransitionAction θ p.1 f.toBCF p.2 - f p.2) :=
    (closedGLTransitionAction_joint θ f.toBCF).sub (f.continuous.comp continuous_snd)
  have he : ∀ᶠ t : Time in 𝓝 0, ∀ x ∈ K, ‖closedGLTransitionAction θ t f.toBCF x - f x‖ < ε / 2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro y _
    have hy : ‖closedGLTransitionAction θ 0 f.toBCF y - f y‖ < ε / 2 := by
      rw [closedGLTransitionAction_zero]
      change ‖f y - f y‖ < ε / 2
      simpa only [sub_self, norm_zero] using half_pos hε
    exact hc.norm.continuousAt.tendsto.eventually (Iio_mem_nhds hy)
  filter_upwards [he, Iio_mem_nhds (by norm_num : (0 : Time) < 1)] with t ht ht1
  intro x
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change ‖closedGLTransitionAction θ t f.toBCF x - f x‖ ≤ ε / 2
  by_cases h : x ∈ K
  · exact (ht x h).le
  · have hm : max R S < x.val 0 := lt_of_not_ge h
    exact (norm_sub_le _ _).trans (by
      have h1 := hR x t ht1.le ((le_max_left _ _).trans_lt hm)
      have h2 := hS x ((le_max_right _ _).trans_lt hm)
      linarith only [h1, h2])

/-- The actual closed family is a Feller diffusion on the paper's positive
finite chamber. The generator core remains a separate assertion. -/
theorem closedGLFiniteLaw_isFellerDiffusion (θ : ℝ) (n : ℕ) :
    isFellerDiffusion (closedGLFiniteLaw (n := n + 1) θ) := by
  refine ⟨closedGLFiniteLaw_start θ, closedGLTransitionKernel θ, inferInstance,
    closedGLFiniteLaw_isStrongMarkov θ, ?_⟩
  intro f
  obtain ⟨g, hg, hlim⟩ := glFiniteC0Action θ f
  refine ⟨g, ?_, hlim⟩
  intro t x
  rw [hg t x, ← closedGLTransitionKernel_integral]
  rfl

end GLNSpde
