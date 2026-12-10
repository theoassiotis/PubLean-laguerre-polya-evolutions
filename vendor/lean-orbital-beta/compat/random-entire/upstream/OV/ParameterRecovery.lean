module

public import OV.ParameterFunctions

/-!
# Continuous recovery of the canonical-product parameters

The inverse continuity in Proposition 5.6. Derivatives recover gamma1 and delta;
a compact coordinate box and injectivity recover the ordered root coordinates.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace OV

/-- The first two derivatives at zero recover the two continuous scalar coordinates. -/
theorem E_locallyUniform_moments {ω : ℕ → Parameters} {ν : Parameters}
    (h : TendstoLocallyUniformlyOn (fun n => E (ω n)) (E ν) atTop univ) :
    Tendsto (fun n => (ω n).gamma1) atTop (𝓝 ν.gamma1) ∧
      Tendsto (fun n => (ω n).delta) atTop (𝓝 ν.delta) := by
  have h₁ := h.deriv (.of_forall fun n => (E_entire (ω n)).differentiableOn) isOpen_univ
  have h₂ := h₁.deriv
    (.of_forall fun n => (E_entire (ω n)).deriv.differentiableOn) isOpen_univ
  have hd : Tendsto (fun n => -((ω n).gamma1 : ℂ)) atTop (𝓝 (-(ν.gamma1 : ℂ))) := by
    simpa only [Function.comp_apply, (E_jet (ω _)).first.deriv, (E_jet ν).first.deriv]
      using h₁.tendsto_at (mem_univ 0)
  have hq : Tendsto (fun n => ((ω n).gamma1 : ℂ) ^ 2 - ((ω n).delta : ℂ)) atTop
      (𝓝 ((ν.gamma1 : ℂ) ^ 2 - (ν.delta : ℂ))) := by
    simpa only [Function.comp_apply, (E_jet (ω _)).second.deriv, (E_jet ν).second.deriv]
      using h₂.tendsto_at (mem_univ 0)
  have hs : Tendsto (fun n => ((ω n).gamma1 : ℂ)) atTop (𝓝 (ν.gamma1 : ℂ)) := by
    simpa only [neg_neg] using hd.neg
  refine ⟨?_, ?_⟩
  · simpa only [Complex.ofReal_re, Function.comp_def] using (Complex.continuous_re.tendsto _).comp hs
  · have ht := (Complex.continuous_re.tendsto _).comp ((hs.pow 2).sub hq)
    simpa only [Function.comp_def, sub_sub_cancel, Complex.ofReal_re] using ht

/-- Compact-open convergence of the explicit functions forces convergence of all
parameters, including zero limits and coordinates repeated with multiplicity. -/
theorem tendsto_parameters_of_EContinuous {ω : ℕ → Parameters} {ν : Parameters}
    (h : Tendsto (fun n => EContinuous (ω n)) atTop (𝓝 (EContinuous ν))) :
    Tendsto ω atTop (𝓝 ν) := by
  have hl : TendstoLocallyUniformlyOn (fun n => E (ω n)) (E ν) atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h K hK
  obtain ⟨hg, hd⟩ := E_locallyUniform_moments hl
  let B := ν.delta + 2
  let S : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
    {p | (∀ i, p.1 i ∈ Icc 0 B) ∧ (∀ i, p.2 i ∈ Icc 0 B)}
  have hS : IsCompact S :=
    (isCompact_pi_infinite (fun _ : ℕ => isCompact_Icc)).prod
      (isCompact_pi_infinite (fun _ : ℕ => isCompact_Icc))
  let Box := S ×ˢ (Icc (ν.gamma1 - 1) (ν.gamma1 + 1) ×ˢ Icc 0 (ν.delta + 1))
  have hBox : IsCompact Box := hS.prod (isCompact_Icc.prod isCompact_Icc)
  have hK : IsCompact (Parameters.coordinates ⁻¹' Box) :=
    Parameters.isClosedEmbedding_coordinates.isCompact_preimage hBox
  have hb : ∀ᶠ n in atTop, ω n ∈ Parameters.coordinates ⁻¹' Box := by
    filter_upwards [(tendsto_order.mp hg).1 _ (sub_one_lt _),
      hg.eventually_le_const (lt_add_one _), hd.eventually_le_const (lt_add_one _)] with n hlo hhi hδ
    change ((∀ i, (ω n).pos i ∈ Icc 0 B) ∧ (∀ i, (ω n).neg i ∈ Icc 0 B)) ∧
      ((ω n).gamma1 ∈ Icc (ν.gamma1 - 1) (ν.gamma1 + 1)) ∧
      ((ω n).delta ∈ Icc 0 (ν.delta + 1))
    refine ⟨⟨?_, ?_⟩, ⟨hlo.le, hhi⟩, ⟨(ω n).delta_nonneg, hδ⟩⟩
    · intro i
      refine ⟨(ω n).pos_nonneg i, ?_⟩
      have hi := (ω n).pos_rank_sq_le i
      dsimp [B]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sq_nonneg ((ω n).pos i)),
        sq_nonneg ((ω n).pos i - 1), ν.delta_nonneg]
    · intro i
      refine ⟨(ω n).neg_nonneg i, ?_⟩
      have hi := (ω n).neg_rank_sq_le i
      dsimp [B]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sq_nonneg ((ω n).neg i)),
        sq_nonneg ((ω n).neg i - 1), ν.delta_nonneg]
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  have hb' : ∀ᶠ n in atTop, ω (ns n) ∈ Parameters.coordinates ⁻¹' Box := hns.eventually hb
  obtain ⟨v, _, ms, hms, hv⟩ := hK.tendsto_subseq' hb'.frequently
  have he : EContinuous v = EContinuous ν := tendsto_nhds_unique
    ((continuous_EContinuous.tendsto v).comp hv) (h.comp (hns.comp hms.tendsto_atTop))
  have he' := EContinuous_injective he
  exact ⟨ms, he' ▸ hv⟩

/-- Sequential compact-open convergence is exactly coordinate convergence. -/
theorem tendsto_EContinuous_iff {ω : ℕ → Parameters} {ν : Parameters} :
    Tendsto (fun n => EContinuous (ω n)) atTop (𝓝 (EContinuous ν)) ↔
      Tendsto ω atTop (𝓝 ν) :=
  ⟨tendsto_parameters_of_EContinuous, fun h => (continuous_EContinuous.tendsto ν).comp h⟩

end OV
