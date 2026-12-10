module

public import InverseWishart.SpectralRecovery
public import Mathlib.Order.Filter.ENNReal

/-! The small-particle and Fatou arguments in Sections 6 and 7. -/

@[expose] public section

open scoped BigOperators Classical ENNReal Topology
open Filter Finset MeasureTheory Set

namespace InverseWishart

private noncomputable def cutoffPowerSum (p N : ℕ) (d : ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, if u i < d then (u i) ^ p else 0

/-- A cutoff controls the defect between the limiting mass and the recovered coordinates. -/
private theorem powerDefect_le_liminf (p : ℕ) {u : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {L d : ℝ}
    (hd : 0 < d) (hu : ∀ N, Antitone (u N)) (hu₀ : ∀ N i, 0 ≤ u N i)
    (ha : ∀ i, 0 ≤ a i) (ha₀ : Tendsto a atTop (𝓝 0))
    (hrec : ∀ i, Tendsto (fun N => u N i) atTop (𝓝 (a i)))
    (hL : Tendsto (fun N => ∑ i ∈ range N, (u N i)^p) atTop (𝓝 L))
    (hs : Summable (fun i => (a i)^p)) :
    ENNReal.ofReal (L - ∑' i, (a i)^p) ≤
      liminf (fun N => ENNReal.ofReal (cutoffPowerSum p N d (u N))) atTop := by
  obtain ⟨k, hk⟩ := ((tendsto_order.mp ha₀).2 d hd).exists
  have hpre : Tendsto (fun N => ∑ i ∈ range k, (u N i)^p) atTop
      (𝓝 (∑ i ∈ range k, (a i)^p)) :=
    tendsto_finsetSum _ fun i _ => (hrec i).pow p
  have he : ∀ᶠ N in atTop, u N k < d := (tendsto_order.mp (hrec k)).2 d hk
  have hle : ∀ᶠ N in atTop,
      (∑ i ∈ range N, (u N i)^p) - (∑ i ∈ range k, (u N i)^p) ≤
        cutoffPowerSum p N d (u N) := by
    filter_upwards [he, eventually_ge_atTop k] with N hNk hN
    have hsub := range_subset_range.mpr hN
    have heq : (∑ i ∈ range N, (u N i)^p) - (∑ i ∈ range k, (u N i)^p) =
        ∑ i ∈ range N \ range k, (u N i)^p := by
      have hsplit : (∑ i ∈ range N \ range k, (u N i)^p) +
          (∑ i ∈ range k, (u N i)^p) = ∑ i ∈ range N, (u N i)^p :=
        sum_sdiff hsub
      linarith
    rw [heq, cutoffPowerSum]
    calc
      _ = ∑ i ∈ range N \ range k, if u N i < d then (u N i)^p else 0 := by
        apply sum_congr rfl
        intro i hi
        have hik : k ≤ i := Nat.le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_range.mpr h))
        rw [ite_eq_left ((hu N hik).trans_lt hNk)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => by
        split
        · exact pow_nonneg (hu₀ _ _) _
        · exact le_rfl)
  have hlim : Tendsto (fun N => ENNReal.ofReal
      ((∑ i ∈ range N, (u N i)^p) - (∑ i ∈ range k, (u N i)^p))) atTop
        (𝓝 (ENNReal.ofReal (L - ∑ i ∈ range k, (a i)^p))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL.sub hpre)
  calc
    _ ≤ ENNReal.ofReal (L - ∑ i ∈ range k, (a i)^p) :=
      ENNReal.ofReal_le_ofReal (sub_le_sub_left (hs.sum_le_tsum _ (fun i _ => pow_nonneg (ha i) _)) _)
    _ = liminf (fun N => ENNReal.ofReal
        ((∑ i ∈ range N, (u N i)^p) - (∑ i ∈ range k, (u N i)^p))) atTop := hlim.liminf_eq.symm
    _ ≤ _ := liminf_le_liminf (hle.mono fun _ h => ENNReal.ofReal_le_ofReal h)

private theorem ae_zero_of_uniform_cutoff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : X → ℝ≥0∞} (hD : Measurable D)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ → X → ℝ≥0∞, (∀ N, Measurable (Y N)) ∧
      (∀ᵐ x ∂μ, D x ≤ liminf (fun N => Y N x) atTop) ∧
      ∀ N, (∫⁻ x, Y N x ∂μ) ≤ ENNReal.ofReal ε) : D =ᵐ[μ] 0 := by
  apply (lintegral_eq_zero_iff hD).mp
  apply le_antisymm _ bot_le
  by_contra! hpos
  obtain ⟨ε, hε, hε'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  change (0 : ℝ≥0∞) < (ε : ℝ≥0∞) at hε
  have he : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨Y, hYm, hY, hYb⟩ := h (ε : ℝ) he
  apply (not_le_of_gt hε')
  calc
    _ ≤ ∫⁻ x, liminf (fun N => Y N x) atTop ∂μ := lintegral_mono_ae hY
    _ ≤ liminf (fun N => ∫⁻ x, Y N x ∂μ) atTop := lintegral_liminf_le hYm
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal ε) atTop :=
      liminf_le_liminf (Eventually.of_forall hYb)
    _ = ENNReal.ofReal ε := liminf_const _
    _ = ε := ENNReal.ofReal_coe_nnreal

private theorem smallParticleTrace_scaledCorner_eq {A : InfiniteHermitian}
    (hA : A ∈ positiveInfiniteHermitian) (N : ℕ) (d : ℝ) :
    smallParticleTrace d (scaledCornerEigenvalues N A) = cutoffPowerSum 1 N d (alphaPlusAt N A) := by
  unfold smallParticleTrace finiteParticleSum cutoffPowerSum
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => if alphaPlusAt N A i < d then
      (alphaPlusAt N A i)^1 else 0)]
  apply sum_congr rfl
  intro i _
  have hNi : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hN : (0 : ℝ) < N := by exact_mod_cast hNi
  have hp : 0 < scaledCornerEigenvalues N A i := by
    unfold scaledCornerEigenvalues
    apply div_pos _ hN
    cases N with
    | zero => exact Fin.elim0 i
    | succ n => exact hA n i
  rw [dite_eq_left hp, alphaPlusAt_eq_scaledCorner_of_positive hA i]
  simp

private theorem cutoffPowerSum_two_le (d : ℝ) (N : ℕ) {u : ℕ → ℝ}
    (hu : ∀ i, 0 ≤ u i) : cutoffPowerSum 2 N d u ≤ d * cutoffPowerSum 1 N d u := by
  unfold cutoffPowerSum
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : u i < d
  · rw [ite_eq_left hi, ite_eq_left hi, pow_one, pow_two]
    exact mul_le_mul_of_nonneg_right hi.le (hu i)
  · simp [hi]

private theorem measurable_alphaPlus (i : ℕ) : Measurable (fun ω : Omega => alphaPlus ω i) :=
  (measurable_pi_apply i).comp <| measurable_fst.comp <| measurable_fst.comp measurable_subtype_coe

private theorem measurable_alphaMinus (i : ℕ) : Measurable (fun ω : Omega => alphaMinus ω i) :=
  (measurable_pi_apply i).comp <| measurable_snd.comp <| measurable_fst.comp measurable_subtype_coe

private theorem measurable_gamma1 : Measurable gamma1 :=
  measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)

private theorem measurable_gamma2 : Measurable gamma2 := by
  have hδ : Measurable delta :=
    measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)
  exact (hδ.sub (Measurable.tsum fun i => (measurable_alphaPlus i).pow_const 2)).sub
    (Measurable.tsum fun i => (measurable_alphaMinus i).pow_const 2)

private theorem gamma2_nonneg (ω : Omega) : 0 ≤ gamma2 ω := by
  have h : (∑' i, (alphaPlus ω i)^2) + (∑' i, (alphaMinus ω i)^2) ≤ delta ω :=
    ω.property.2.2.2.2.2.2.2
  unfold gamma2
  linarith

private theorem lintegral_smallParticleTrace_scaledCorner (hW : FiniteWeylFormula) {ν : ℝ}
    (hν : -1 < ν) {M : ProbabilityMeasure InfiniteHermitian} (hM : IsInverseWishart ν M)
    {d : ℝ} (hd : 0 < d) {ε : ℝ}
    (hsmall : ∀ N, 0 < N →
      (∫ t in {t : Positive | t.val < d}, t.val * Draft.scaledInverseLaguerreKernel ν N t t
        ∂positiveLebesgue) < ε) (N : ℕ) :
    (∫⁻ A, ENNReal.ofReal (smallParticleTrace d (scaledCornerEigenvalues N A))
      ∂(M : Measure InfiniteHermitian)) ≤ ENNReal.ofReal ε := by
  cases N with
  | zero =>
    simp [smallParticleTrace, finiteParticleSum]
  | succ n =>
    have hm := measurable_smallParticleTrace (n + 1) d
    rw [← lintegral_map hm.ennreal_ofReal (measurable_scaledCornerEigenvalues hW (n + 1)),
      map_scaledCornerEigenvalues_of_weyl hW hν hM n]
    obtain ⟨hI, hE⟩ := integral_smallParticleTrace ν hν (Nat.succ_pos n) hd
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun x => smallParticleTrace_nonneg d x), hE]
    exact ENNReal.ofReal_le_ofReal (hsmall (n + 1) (Nat.succ_pos n)).le

/-- The mass assertions of Propositions 6.2 and 7.1 on the actual recovered parameters,
conditional on finite matrix Weyl integration, Proposition 5.1 and measurable recovery. -/
theorem recovered_massDefects_eq_zero (hW : FiniteWeylFormula)
    (hS : Draft.UniformSmallParticles) {ν : ℝ} (hν : -1 < ν)
    {M : ProbabilityMeasure InfiniteHermitian} (hM : IsInverseWishart ν M)
    {r : InfiniteHermitian → Omega} (hr : Measurable r)
    (hrec : ∀ᵐ A ∂(M : Measure InfiniteHermitian), Recovers A (r A)) :
    ∀ᵐ A ∂(M : Measure InfiniteHermitian),
      (∀ i, alphaMinus (r A) i = 0) ∧ gamma2 (r A) = 0 ∧
      Summable (alphaPlus (r A)) ∧ gamma1 (r A) = ∑' i, alphaPlus (r A) i := by
  have hpos := inverseWishart_ae_positiveInfinite hW hM
  let D₁ (A : InfiniteHermitian) :=
    ENNReal.ofReal (gamma1 (r A) - ∑' i, alphaPlus (r A) i)
  let D₂ (A : InfiniteHermitian) := ENNReal.ofReal (gamma2 (r A))
  have hD₁ : Measurable D₁ :=
    ((measurable_gamma1.comp hr).sub (Measurable.tsum fun i =>
      (measurable_alphaPlus i).comp hr)).ennreal_ofReal
  have hD₂ : Measurable D₂ := (measurable_gamma2.comp hr).ennreal_ofReal
  have hgeneral (ε : ℝ) (hε : 0 < ε) :
      ∃ Y : ℕ → InfiniteHermitian → ℝ≥0∞, (∀ N, Measurable (Y N)) ∧
        (∀ᵐ A ∂(M : Measure InfiniteHermitian), D₁ A ≤ liminf (fun N => Y N A) atTop ∧
          D₂ A ≤ liminf (fun N => Y N A) atTop) ∧
        ∀ N, (∫⁻ A, Y N A ∂(M : Measure InfiniteHermitian)) ≤ ENNReal.ofReal ε := by
    obtain ⟨d, hd, hsmall⟩ := hS ν hν ε hε
    let Y (N : ℕ) (A : InfiniteHermitian) :=
      ENNReal.ofReal (smallParticleTrace d (scaledCornerEigenvalues N A))
    refine ⟨Y, fun N => ((measurable_smallParticleTrace N d).comp
      (measurable_scaledCornerEigenvalues hW N)).ennreal_ofReal, ?_, ?_⟩
    · filter_upwards [hpos, hrec] with A hA hArec
      let ω := r A
      let u := fun N => alphaPlusAt N A
      let a := alphaPlus ω
      have ha : ∀ i, 0 ≤ a i := ω.property.2.2.1
      obtain ⟨hs, _⟩ := summable_alphaPlus_of_positive_recovery hA hArec
      have hlim := hs.tendsto_atTop_zero
      have hL₁ : Tendsto (fun N => ∑ i ∈ range N, (u N i)^1) atTop (𝓝 (gamma1 ω)) := by
        simpa only [pow_one, u, ← traceAt_eq_sum_alphaPlusAt hA] using hArec.2.2.1
      have hL₂ : Tendsto (fun N => ∑ i ∈ range N, (u N i)^2) atTop (𝓝 (delta ω)) := by
        simpa only [u, ← squareTraceAt_eq_sum_alphaPlusAt_sq hA] using hArec.2.2.2
      have hs₁ : Summable (fun i => (a i)^1) := by simpa only [pow_one] using hs
      have hs₂ : Summable (fun i => (a i)^2) := ω.property.2.2.2.2.1
      constructor
      · have h := powerDefect_le_liminf 1 hd (fun N => antitone_alphaPlusAt N A)
          (fun N i => alphaPlusAt_nonneg N A i) ha hlim hArec.1 hL₁ hs₁
        simpa only [pow_one, D₁, ω, a, u, Y, smallParticleTrace_scaledCorner_eq hA] using h
      · let b := min d 1
        have hb : 0 < b := lt_min hd zero_lt_one
        have h := powerDefect_le_liminf 2 hb (fun N => antitone_alphaPlusAt N A)
          (fun N i => alphaPlusAt_nonneg N A i) ha hlim hArec.1 hL₂ hs₂
        have hm (i : ℕ) : alphaMinus ω i = 0 :=
          alphaMinus_eq_zero_of_positive_recovery hA hArec i
        have hγ : gamma2 ω = delta ω - ∑' i, (a i)^2 := by
          simp only [gamma2, hm, zero_pow (by decide : (2 : ℕ) ≠ 0), tsum_zero, sub_zero, a]
        rw [show D₂ A = ENNReal.ofReal (delta ω - ∑' i, (a i)^2) from congrArg ENNReal.ofReal hγ]
        apply h.trans
        refine liminf_le_liminf ?_ isBounded_ge_of_bot isCobounded_ge_of_top
        apply Eventually.of_forall
        intro N
        apply ENNReal.ofReal_le_ofReal
        have hb₁ : b ≤ 1 := min_le_right _ _
        have hbd : b ≤ d := min_le_left _ _
        have hcut : cutoffPowerSum 1 N b (u N) ≤ cutoffPowerSum 1 N d (u N) := by
          unfold cutoffPowerSum
          apply sum_le_sum
          intro i _
          by_cases hi : u N i < b
          · rw [ite_eq_left hi, ite_eq_left (hi.trans_le hbd)]
          · rw [ite_eq_right hi]
            split
            · exact pow_nonneg (alphaPlusAt_nonneg N A i) _
            · exact le_rfl
        have hnonneg : 0 ≤ cutoffPowerSum 1 N b (u N) := by
          apply sum_nonneg
          intro i _
          split
          · exact pow_nonneg (alphaPlusAt_nonneg N A i) _
          · exact le_rfl
        change cutoffPowerSum 2 N b (u N) ≤ smallParticleTrace d (scaledCornerEigenvalues N A)
        rw [smallParticleTrace_scaledCorner_eq hA]
        exact (cutoffPowerSum_two_le b N (fun i => alphaPlusAt_nonneg N A i)).trans
          (((mul_le_mul_of_nonneg_right hb₁ hnonneg).trans_eq (one_mul _)).trans hcut)
    · exact lintegral_smallParticleTrace_scaledCorner hW hν hM hd
        (fun N hN => (hsmall N hN).2)
  have h₁ : D₁ =ᵐ[(M : Measure InfiniteHermitian)] 0 :=
    ae_zero_of_uniform_cutoff hD₁ fun ε hε => by
      obtain ⟨Y, hY, hYdom, hYb⟩ := hgeneral ε hε
      exact ⟨Y, hY, hYdom.mono fun _ hx => hx.1, hYb⟩
  have h₂ : D₂ =ᵐ[(M : Measure InfiniteHermitian)] 0 :=
    ae_zero_of_uniform_cutoff hD₂ fun ε hε => by
      obtain ⟨Y, hY, hYdom, hYb⟩ := hgeneral ε hε
      exact ⟨Y, hY, hYdom.mono fun _ hx => hx.2, hYb⟩
  filter_upwards [hpos, hrec, h₁, h₂] with A hA hArec hd₁ hd₂
  obtain ⟨hs, hle⟩ := summable_alphaPlus_of_positive_recovery hA hArec
  refine ⟨alphaMinus_eq_zero_of_positive_recovery hA hArec, ?_, hs, ?_⟩
  · exact le_antisymm (ENNReal.ofReal_eq_zero.mp hd₂) (gamma2_nonneg _)
  · exact le_antisymm (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hd₁)) hle

end InverseWishart
