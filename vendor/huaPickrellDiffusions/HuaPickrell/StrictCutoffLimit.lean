module

public import HuaPickrell.AdditiveCutoff
import HuaPickrell.FiniteInvariant
import Mathlib.Tactic

/-! Gluing strong cutoff solutions on a sequence of finite separated prefixes. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace HuaPickrell

open LaguerreGeneral.Internal

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

set_option backward.isDefEq.respectTransparency false in
/-- A finite-horizon cutoff escape estimate suffices to construct the global
strictly ordered additive process on the original Brownian basis. -/
theorem exists_strictAdditiveFrom_of_cutoff_paths {s : ℂ} (D : BrownianBasis n Ω μ)
    (x : Ω → Chamber n) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hεmono : Antitone ε)
    (X : ℕ → Time → Ω → Fin n → ℝ)
    (hX : ∀ k, IsAmbientAdditiveSolutionFrom D (clippedParticleDrift s n (ε k))
      (fun ω => (x ω).val) (X k))
    (hEscape : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∃ k : ℕ, ∀ t ≤ (m : Time), ∀ i j : Fin n,
      i < j → ε k ≤ X k t ω j - X k t ω i) :
    ∃ Y : Time → Ω → Chamber n,
      IsAdditiveHPSolutionFrom s D x Y ∧ ∀ᵐ ω ∂μ, ∀ t : Time, Strict (Y t ω) := by
  classical
  let Z := vectorPicardGlobalLimit X
  have hZa : StronglyAdapted D.filtration Z :=
    vectorPicardGlobalLimit_stronglyAdapted D.filtration n X (fun k => (hX k).adapted)
  have hPair (j k : ℕ) :=
    clippedParticleSolutionFrom_agree_on_prefix s (hε j) D (hX j) (hX k)
  have hPrefix : ∀ᵐ ω ∂μ, ∀ m : ℕ,
      ∃ k : ℕ, (∀ t ≤ (m : Time), ∀ i j : Fin n, i < j → ε k ≤ X k t ω j - X k t ω i) ∧
        ∀ t ≤ (m : Time), Z t ω = X k t ω := by
    filter_upwards [ae_all_iff.mpr hEscape,
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (hPair j))] with ω hω hPairω
    intro m
    obtain ⟨k, hk⟩ := hω m
    refine ⟨k, hk, fun t ht => ?_⟩
    have hEq (j : ℕ) (hj : k ≤ j) : X j t ω = X k t ω :=
      hPairω j k (m : Time) (by simpa only [max_eq_right (hεmono hj)] using hk) t ht
    funext i
    change limsup (fun j => X (j + 1) t ω i) atTop = X k t ω i
    have he : (fun j => X (j + 1) t ω i) =ᶠ[atTop] fun _ => X k t ω i :=
      eventually_atTop.mpr ⟨k, fun j hj => congrFun (hEq (j + 1) (hj.trans (Nat.le_succ j))) i⟩
    exact (tendsto_const_nhds.congr' he.symm).limsup_eq
  let r : (Fin n → ℝ) → Chamber n :=
    Function.extend (Subtype.val : Chamber n → Fin n → ℝ) id (fun _ => ⟨fun _ => 0, monotone_const⟩)
  have hr : Measurable r :=
    (measurableEmbedding_chamber_val n).measurable_extend measurable_id measurable_const
  have hrRow (y : Chamber n) : r y.val = y :=
    (measurableEmbedding_chamber_val n).injective.extend_apply _ _ _
  let Y := fun t ω => r (Z t ω)
  have hYadapted : StronglyAdapted D.filtration Y := fun t => by
    let _ : MeasurableSpace Ω := D.filtration t
    exact (hr.comp (hZa t).measurable).stronglyMeasurable
  have hYprefix : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∃ k : ℕ,
      (∀ t ≤ (m : Time), (Y t ω).val = X k t ω) ∧
      (∀ t ≤ (m : Time), ∀ i j : Fin n, i < j → ε k ≤ (Y t ω).val j - (Y t ω).val i) := by
    filter_upwards [hPrefix] with ω hω
    intro m
    obtain ⟨k, hGap, hEq⟩ := hω m
    have hRow (t : Time) (ht : t ≤ (m : Time)) : StrictMono (X k t ω) := fun i j hij =>
      sub_pos.mp ((hε k).trans_le (hGap t ht i j hij))
    have hY (t : Time) (ht : t ≤ (m : Time)) : (Y t ω).val = X k t ω := by
      change (r (Z t ω)).val = _
      rw [hEq t ht]
      let y : Chamber n := ⟨X k t ω, (hRow t ht).monotone⟩
      exact congrArg Subtype.val (hrRow y)
    refine ⟨k, hY, fun t ht i j hij => ?_⟩
    rw [hY t ht]
    exact hGap t ht i j hij
  have hYcontinuous : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω) := by
    filter_upwards [hYprefix, ae_all_iff.mpr (fun k => (hX k).continuous)] with ω hF hC
    apply continuous_of_continuous_nat_freezes
    intro m
    obtain ⟨k, hEq, _⟩ := hF m
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun t => (Y (min t (m : Time)) ω).val)
    have he : (fun t => (Y (min t (m : Time)) ω).val) =
        fun t => X k (min t (m : Time)) ω := funext fun t => hEq _ (min_le_right _ _)
    rw [he]
    exact (hC k).comp (continuous_id.min continuous_const)
  have hYinitial : Y 0 =ᵐ[μ] x := by
    filter_upwards [hYprefix, ae_all_iff.mpr (fun k => (hX k).initial)] with ω hF h₀
    obtain ⟨k, hEq, _⟩ := hF 0
    exact Subtype.ext ((hEq 0 bot_le).trans (h₀ k))
  have hYstrict : ∀ᵐ ω ∂μ, ∀ t : Time, Strict (Y t ω) := by
    filter_upwards [hYprefix] with ω hF
    intro t
    obtain ⟨m, hm⟩ := exists_nat_gt t
    obtain ⟨k, _, hGap⟩ := hF m
    exact fun i j hij => sub_pos.mp ((hε k).trans_le (hGap t hm.le i j hij))
  have hIntEq : ∀ᵐ ω ∂μ, ∀ (t : Time) i,
      IntervalIntegrable (fun r : ℝ => additiveParticleDrift s i (Y r.toNNReal ω)) volume 0 (t : ℝ) ∧
      (Y t ω).val i = (x ω).val i + Real.sqrt 2 * (D.B i t ω - D.B i 0 ω) +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), additiveParticleDrift s i (Y r.toNNReal ω) := by
    filter_upwards [hYprefix, ae_all_iff.mpr (fun k => (hX k).continuous),
      ae_all_iff.mpr (fun k => (hX k).equation)] with ω hF hC heq
    intro t i
    obtain ⟨m, hm⟩ := exists_nat_gt t
    obtain ⟨k, hEq, hGap⟩ := hF m
    have hD : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ),
        additiveParticleDrift s i (Y r.toNNReal ω) =
          clippedParticleDrift s n (ε k) i (X k r.toNNReal ω) := by
      intro r hr
      have htm : r.toNNReal ≤ (m : Time) :=
        (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hm.le
      rw [← hEq _ htm]
      exact (clippedParticleDrift_agrees s i _ (hGap _ htm)).symm
    obtain ⟨L, hL⟩ := clippedParticleDrift_lipschitz s (hε k) i
    have hR : IntervalIntegrable
        (fun r : ℝ => clippedParticleDrift s n (ε k) i (X k r.toNNReal ω)) volume 0 (t : ℝ) :=
      (hL.continuous.comp ((hC k).comp continuous_real_toNNReal)).intervalIntegrable _ _
    have hInt : IntervalIntegrable (fun r : ℝ => additiveParticleDrift s i (Y r.toNNReal ω))
        volume 0 (t : ℝ) := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
      exact hR.1.congr ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => (hD r hr).symm)
    refine ⟨hInt, ?_⟩
    rw [hEq t hm.le, setIntegral_congr_fun measurableSet_Ioc hD]
    exact heq k t i
  exact ⟨Y, ⟨hYinitial, hYadapted, hYcontinuous, hIntEq.mono (fun _ h t i => (h t i).1),
    hIntEq.mono (fun _ h t i => (h t i).2),
    hYstrict.mono (fun _ h => Eventually.of_forall (fun r : ℝ => h r.toNNReal))⟩, hYstrict⟩

theorem exists_strictAdditive_of_cutoff_paths {s : ℂ} (D : BrownianBasis n Ω μ)
    (x : Chamber n) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hεmono : Antitone ε)
    (X : ℕ → Time → Ω → Fin n → ℝ)
    (hX : ∀ k, IsAmbientAdditiveSolution D (clippedParticleDrift s n (ε k)) x.val (X k))
    (hEscape : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∃ k : ℕ, ∀ t ≤ (m : Time), ∀ i j : Fin n,
      i < j → ε k ≤ X k t ω j - X k t ω i) :
    ∃ Y : Time → Ω → Chamber n,
      IsAdditiveHPSolution s D x Y ∧ ∀ᵐ ω ∂μ, ∀ t : Time, Strict (Y t ω) :=
  exists_strictAdditiveFrom_of_cutoff_paths D (fun _ => x) ε hε hεmono X hX hEscape

/-- An exit-probability bound tending to zero is sufficient for cutoff gluing. -/
theorem exists_strictAdditiveFrom_of_cutoff_failure_tendsto_zero {s : ℂ} (D : BrownianBasis n Ω μ)
    (x : Ω → Chamber n) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hεmono : Antitone ε)
    (X : ℕ → Time → Ω → Fin n → ℝ)
    (hX : ∀ k, IsAmbientAdditiveSolutionFrom D (clippedParticleDrift s n (ε k))
      (fun ω => (x ω).val) (X k))
    (hDecay : ∀ m : ℕ, Tendsto (fun k : ℕ => μ {ω | ¬ ∀ t ≤ (m : Time), ∀ i j : Fin n,
      i < j → ε k ≤ X k t ω j - X k t ω i}) atTop (𝓝 0)) :
    ∃ Y : Time → Ω → Chamber n,
      IsAdditiveHPSolutionFrom s D x Y ∧ ∀ᵐ ω ∂μ, ∀ t : Time, Strict (Y t ω) := by
  apply exists_strictAdditiveFrom_of_cutoff_paths D x ε hε hεmono X hX
  intro m
  let G (k : ℕ) (ω : Ω) := ∀ t ≤ (m : Time), ∀ i j : Fin n,
    i < j → ε k ≤ X k t ω j - X k t ω i
  have hSub (k : ℕ) : {ω | ¬ ∃ j, G j ω} ⊆ {ω | ¬ G k ω} :=
    fun _ hw hg => hw ⟨k, hg⟩
  have hle : μ {ω | ¬ ∃ k, G k ω} ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hDecay m) (fun k => measure_mono (hSub k))
  exact ae_iff.mpr (le_antisymm hle bot_le)

theorem exists_strictAdditive_of_cutoff_failure_tendsto_zero {s : ℂ} (D : BrownianBasis n Ω μ)
    (x : Chamber n) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hεmono : Antitone ε)
    (X : ℕ → Time → Ω → Fin n → ℝ)
    (hX : ∀ k, IsAmbientAdditiveSolution D (clippedParticleDrift s n (ε k)) x.val (X k))
    (hDecay : ∀ m : ℕ, Tendsto (fun k : ℕ => μ {ω | ¬ ∀ t ≤ (m : Time), ∀ i j : Fin n,
      i < j → ε k ≤ X k t ω j - X k t ω i}) atTop (𝓝 0)) :
    ∃ Y : Time → Ω → Chamber n,
      IsAdditiveHPSolution s D x Y ∧ ∀ᵐ ω ∂μ, ∀ t : Time, Strict (Y t ω) :=
  exists_strictAdditiveFrom_of_cutoff_failure_tendsto_zero D (fun _ => x) ε hε hεmono X hX hDecay

end HuaPickrell
