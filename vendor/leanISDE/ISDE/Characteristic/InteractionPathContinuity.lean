import ISDE.Characteristic.CanonicalLogDerivative
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of the enhanced interaction at a marked isolated positive
particle, before taking the stochastic limits in §4.2. -/

open Filter MeasureTheory Set Topology
open scoped Topology

namespace ISDE

private noncomputable def entireSlopeMap (a : OmegaPlus) : C(ℂ,ℂ) :=
  ⟨deriv (positiveEntire a), continuous_iff_continuousAt.mpr fun z =>
    ((differentiable_positiveEntire a).analyticAt z).deriv.continuousAt⟩

private theorem continuous_entireSlopeMap : Continuous entireSlopeMap := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr
  have h := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    (continuous_positiveEntireContinuousMap.tendsto a)
  have h' : TendstoLocallyUniformlyOn (fun a => positiveEntire a) (positiveEntire a) (𝓝 a) univ :=
    h.tendstoLocallyUniformlyOn
  have hD := h'.deriv (.of_forall fun a => (differentiable_positiveEntire a).differentiableOn) isOpen_univ
  exact tendstoLocallyUniformlyOn_univ.mp hD

private theorem continuous_entireSlope_evaluation :
    Continuous (fun p : OmegaPlus × ℂ => deriv (positiveEntire p.1) p.2) :=
  continuous_eval.comp ((continuous_entireSlopeMap.comp continuous_fst).prodMk continuous_snd)

/-- The pointwise enhanced interaction is continuous where the marked
particle is strictly positive and distinct from all others. -/
theorem continuousOn_enhancedInteraction (i : ℕ) :
    ContinuousOn (fun a : OmegaPlus =>
      (gamma a : ℝ) - mass (particles a) + ∑' j, interaction (particles a).val i j)
      {a | 0 < (particles a).val i ∧
        ∀ j ≠ i, (particles a).val j ≠ (particles a).val i} := by
  let S : Set OmegaPlus := {a | 0 < (particles a).val i ∧
    ∀ j ≠ i, (particles a).val j ≠ (particles a).val i}
  let z (a : OmegaPlus) : ℂ := ((particles a).val i : ℂ)⁻¹
  let g (a : OmegaPlus) := positiveEntire (omitParticle i a)
  have hc : Continuous (fun a : OmegaPlus => (particles a).val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)
  have hz : ContinuousOn z S :=
    (Complex.continuous_ofReal.comp hc).continuousOn.inv₀ fun a ha =>
      Complex.ofReal_ne_zero.mpr ha.1.ne'
  have hArg : ContinuousOn (fun a => (omitParticle i a,z a)) S :=
    (continuous_omitParticle i).continuousOn.prodMk hz
  have hg := continuous_positiveEntire_evaluation.comp_continuousOn hArg
  change ContinuousOn (fun a => g a (z a)) S at hg
  have hd := continuous_entireSlope_evaluation.comp_continuousOn hArg
  change ContinuousOn (fun a => deriv (g a) (z a)) S at hd
  have hNonzero (a : OmegaPlus) (ha : a ∈ S) : g a (z a) ≠ 0 :=
    positiveEntire_omitParticle_ne_zero_of_isolated a i ha.1 ha.2
  have hG : ContinuousOn (fun a => deriv (g a) (z a) / g a (z a)) S := hd.div hg hNonzero
  have hR : ContinuousOn (fun a => (-(deriv (g a) (z a) / g a (z a))).re) S :=
    Complex.continuous_re.comp_continuousOn hG.neg
  refine hR.congr ?_
  intro a ha
  have he := neg_half_omittedSquare_logDerivative_of_isolated a i ha.1 ha.2
  dsimp only at he
  have hg₀ : g a (z a) ≠ 0 := positiveEntire_omitParticle_ne_zero_of_isolated a i ha.1 ha.2
  have hDeriv : HasDerivAt (g a) (deriv (g a) (z a)) (z a) :=
    ((differentiable_positiveEntire _) _).hasDerivAt
  change -(1/2:ℂ) * (deriv (fun w => g a w ^ 2) (z a) / g a (z a) ^ 2) = _ at he
  have hD := (hDeriv.pow 2).deriv
  change deriv (fun w => g a w ^ 2) (z a) = _ at hD
  rw [hD] at he
  have hRatio : -(1/2:ℂ) * ((2:ℂ) * g a (z a) ^ (2-1) * deriv (g a) (z a) / g a (z a) ^ 2) =
      -(deriv (g a) (z a) / g a (z a)) := by
    norm_num only [Nat.reduceSub, pow_one]
    field_simp [hg₀]
  change -(1/2:ℂ) * ((2:ℂ) * g a (z a) ^ (2-1) * deriv (g a) (z a) / g a (z a) ^ 2) = _ at he
  rw [hRatio] at he
  exact (congrArg Complex.re he).symm

/-- Uniform convergence of the enhanced interaction on a compact time set
where the limiting and eventually approximating marked particles are
positive and isolated. -/
theorem tendstoUniformlyOn_enhancedInteraction (i : ℕ) (p : Path OmegaPlus)
    (pN : ℕ → Path OmegaPlus) (hp : Tendsto pN atTop (𝓝 p)) {K : Set Time} (hK : IsCompact K)
    (hStrict : ∀ t ∈ K, IsStrict (particles (p t)))
    (hFin : ∀ᶠ n in atTop, ∀ t ∈ K, 0 < (particles (pN n t)).val i ∧
      ∀ j ≠ i, (particles (pN n t)).val j ≠ (particles (pN n t)).val i) :
    let H (a : OmegaPlus) := (gamma a : ℝ) - mass (particles a) +
      ∑' j, interaction (particles a).val i j
    TendstoUniformlyOn (fun n t => H (pN n t)) (fun t => H (p t)) atTop K := by
  let H (a : OmegaPlus) := (gamma a : ℝ) - mass (particles a) +
    ∑' j, interaction (particles a).val i j
  let S : Set OmegaPlus := {a | 0 < (particles a).val i ∧
    ∀ j ≠ i, (particles a).val j ≠ (particles a).val i}
  change TendstoUniformlyOn (fun n t => H (pN n t)) (fun t => H (p t)) atTop K
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hf
  have hFreq := not_eventually.mp hf
  have hBad (j : ℕ) : ∃ n ≥ j, ∃ t ∈ K, ε ≤ dist (H (p t)) (H (pN n t)) := by
    obtain ⟨n, hn, hv⟩ := frequently_atTop.mp hFreq j
    push Not at hv
    exact ⟨n, hn, hv⟩
  choose n hn t ht hd using hBad
  obtain ⟨s, hs, φ, hφ, hTime⟩ := hK.isSeqCompact ht
  have hnTop : Tendsto (n ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hn tendsto_id).comp hφ.tendsto_atTop
  have hpMem (r : Time) (hr : r ∈ K) : p r ∈ S := by
    have hx := hStrict r hr
    exact ⟨hx.2 i, fun j hji he => hji (hx.1.injective he)⟩
  have hEval : Tendsto (fun m => pN (n (φ m)) (t (φ m))) atTop (𝓝 (p s)) :=
    (continuous_eval.tendsto (p,s)).comp ((hp.comp hnTop).prodMk_nhds hTime)
  have hFirst : Tendsto (fun m => H (pN (n (φ m)) (t (φ m)))) atTop (𝓝 (H (p s))) := by
    apply ((continuousOn_enhancedInteraction i) (p s) (hpMem s hs)).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hEval, ?_⟩
    exact (hnTop.eventually hFin).mono fun m hm => hm _ (ht _)
  have hSecond : Tendsto (fun m => H (p (t (φ m)))) atTop (𝓝 (H (p s))) := by
    apply ((continuousOn_enhancedInteraction i) (p s) (hpMem s hs)).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr
      ⟨(p.continuous.tendsto s).comp hTime, .of_forall fun m => hpMem _ (ht _)⟩
  have hNear := (hSecond.dist hFirst).eventually_lt_const (by simpa using hε)
  obtain ⟨m, hm⟩ := hNear.exists
  exact (not_lt_of_ge (hd (φ m))) hm

/-- Deterministic time-integral passage after the nonintersection and
isolated-prefix hypotheses have been supplied. -/
theorem tendsto_intervalIntegral_enhancedInteraction (i : ℕ) (p : Path OmegaPlus)
    (pN : ℕ → Path OmegaPlus) (hp : Tendsto pN atTop (𝓝 p)) (T : Time)
    (hStrict : ∀ t ≤ T, IsStrict (particles (p t)))
    (hFin : ∀ᶠ n in atTop, ∀ t ≤ T, 0 < (particles (pN n t)).val i ∧
      ∀ j ≠ i, (particles (pN n t)).val j ≠ (particles (pN n t)).val i) :
    let H (a : OmegaPlus) := (gamma a : ℝ) - mass (particles a) +
      ∑' j, interaction (particles a).val i j
    Tendsto (fun n => ∫ r in (0:ℝ)..(T:ℝ), H (pN n r.toNNReal)) atTop
      (𝓝 (∫ r in (0:ℝ)..(T:ℝ), H (p r.toNNReal))) := by
  let H (a : OmegaPlus) := (gamma a : ℝ) - mass (particles a) +
    ∑' j, interaction (particles a).val i j
  let K := Icc (0:Time) T
  have hK : IsCompact K := isCompact_Icc
  have hFin' : ∀ᶠ n in atTop, ∀ t ∈ K, 0 < (particles (pN n t)).val i ∧
      ∀ j ≠ i, (particles (pN n t)).val j ≠ (particles (pN n t)).val i :=
    hFin.mono fun n hn t ht => hn t ht.2
  have hU := tendstoUniformlyOn_enhancedInteraction i p pN hp hK
    (fun t ht => hStrict t ht.2) hFin'
  have hSub : uIcc (0:ℝ) (T:ℝ) ⊆ Real.toNNReal ⁻¹' K := by
    rw [uIcc_of_le T.coe_nonneg]
    intro r hr
    exact ⟨by positivity, (Real.toNNReal_le_iff_le_coe).mpr hr.2⟩
  have hR : TendstoUniformlyOn (fun n r => H (pN n r.toNNReal)) (fun r => H (p r.toNNReal))
      atTop (uIcc (0:ℝ) (T:ℝ)) :=
    (hU.comp Real.toNNReal).mono hSub
  apply hR.tendsto_intervalIntegral_of_continuousOn (μ := volume)
  filter_upwards [hFin'] with n hn
  apply (continuousOn_enhancedInteraction i).comp
    ((pN n).continuous.comp continuous_real_toNNReal).continuousOn
  intro r hr
  exact hn _ (hSub hr)

/-- The time-integrated singular forces of the actual scaled finite rows
converge on prefixes with an everywhere-strict limit. -/
theorem tendsto_intervalIntegral_finiteInteraction_to_enhanced
    {N : ℕ → ℕ} (i : ℕ) (hi : ∀ n, i < N n+1)
    (pN : (n : ℕ) → Path (WFin (N n+1))) (p : Path OmegaPlus)
    (hp : Tendsto (fun n => embedPath (pN n)) atTop (𝓝 p)) (T : Time)
    (hStrict : ∀ t ≤ T, IsStrict (particles (p t)))
    (hFin : ∀ᶠ n in atTop, ∀ t ≤ T, StrictAnti (pN n t).val ∧
      0 < (pN n t).val ⟨i,hi n⟩) :
    Tendsto (fun n => ∫ r in (0:ℝ)..(T:ℝ),
      ∑ j, interaction (pN n r.toNNReal).val ⟨i,hi n⟩ j)
      atTop (𝓝 (∫ r in (0:ℝ)..(T:ℝ),
        (gamma (p r.toNNReal) : ℝ) - mass (particles (p r.toNNReal)) +
        ∑' j, interaction (particles (p r.toNNReal)).val i j)) := by
  have hiFin : ∀ᶠ n in atTop, ∀ t ≤ T, 0 < (particles (embedPath (pN n) t)).val i ∧
      ∀ j ≠ i, (particles (embedPath (pN n) t)).val j ≠
        (particles (embedPath (pN n) t)).val i := by
    filter_upwards [hFin] with n hn t ht
    obtain ⟨hs,hp⟩ := hn t ht
    exact isolatedParticle_embedScaled (pN n t) ⟨i,hi n⟩ hs hp
  have hConv := tendsto_intervalIntegral_enhancedInteraction i p
    (fun n => embedPath (pN n)) hp T hStrict hiFin
  have hEq (n : ℕ) (t : Time) :
      (gamma (embedPath (pN n) t) : ℝ) - mass (particles (embedPath (pN n) t)) +
        (∑' j, interaction (particles (embedPath (pN n) t)).val i j) =
      ∑ j, interaction (pN n t).val ⟨i,hi n⟩ j := by
    have hMass : mass (particles (embedPath (pN n) t)) = (gamma (embedPath (pN n) t) : ℝ) :=
      massIsExact_embedScaled (pN n t)
    rw [hMass, sub_self, zero_add]
    exact tsum_interaction_pad_eq_sum (pN n t) ⟨i,hi n⟩
  simp only [hEq] at hConv
  exact hConv

end ISDE
