module

public import HuaPickrell.AdditiveEndpoint
public import HuaPickrell.EulerPathTests
import Mathlib.Tactic

/-! A smooth localized drift can be substituted inside a compact strict history test. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace HuaPickrell.DoobPathLocalization

open EulerPathTests

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Extend the singular chamber drift to ambient rows by the fixed chamber retraction. -/
noncomputable def ambientDrift (s : ℂ) (i : Fin n) (z : Fin n → ℝ) : ℝ :=
  additiveParticleDrift s i (AdditiveEndpoint.chamberRetract n z)

theorem ambientDrift_coe (s : ℂ) (i : Fin n) (z : Chamber n) :
    ambientDrift s i z.val = additiveParticleDrift s i z := by
  have hr : AdditiveEndpoint.chamberRetract n z.val = z :=
    (measurableEmbedding_chamber_val n).injective.extend_apply _ _ _
  simp only [ambientDrift, hr]

omit [IsProbabilityMeasure μ] in
/-- The actual additive solution has the same equations when viewed in the ambient space. -/
theorem ambient_of_additive (s : ℂ) (D : BrownianBasis n Ω μ) (x : Chamber n)
    (X : Time → Ω → Chamber n) (hX : IsAdditiveHPSolution s D x X) :
    IsAmbientAdditiveSolution D (ambientDrift s) x.val (fun t ω => (X t ω).val) := by
  refine ⟨hX.initial.mono (fun _ h => congrArg Subtype.val h),
    fun t => continuous_subtype_val.comp_stronglyMeasurable (hX.adapted t),
    hX.continuous.mono (fun _ h => continuous_subtype_val.comp h), ?_⟩
  filter_upwards [hX.equation] with ω hω
  simpa only [ambientDrift_coe] using hω

set_option maxHeartbeats 400000 in
/-- On a prefix where either path stays in the common compact strict domain,
the original singular and the bounded localized solutions coincide. -/
theorem agree_on_either_contained_prefix (s : ℂ) (D : BrownianBasis n Ω μ)
    (x : Chamber n) (X : Time → Ω → Chamber n)
    (hX : IsAdditiveHPSolution s D x X) (hs : ∀ᵐ ω ∂μ, ∀ t : Time, Strict (X t ω))
    (b : Fin n → (Fin n → ℝ) → ℝ) (hb : ∀ i, ∃ L, LipschitzWith L (b i))
    (Y : Time → Ω → Fin n → ℝ) (hY : IsAmbientAdditiveSolution D b x.val Y)
    {ε R : ℝ} (hε : 0 < ε)
    (heq : ∀ z, rowRegion ε R z → ∀ i, b i z = ambientDrift s i z) :
    ∀ᵐ ω ∂μ, ∀ T : Time,
      (pathSurvives ε R (fun t => (X t ω).val) T ∨ pathSurvives ε R (fun t => Y t ω) T) →
      ∀ t ≤ T, (X t ω).val = Y t ω := by
  let W := fun t ω => (X t ω).val
  have hW := ambient_of_additive s D x X hX
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ (k) : 0 < δ k := by unfold δ; positivity
  have hu (k : ℕ) := exists_clippedParticleSolution s (hδ k) D x.val
  choose U hU using hu
  have hU_X : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ T : Time,
      (∀ t ≤ T, ∀ i, clippedParticleDrift s n (δ k) i (W t ω) = ambientDrift s i (W t ω)) →
      ∀ t ≤ T, U k t ω = W t ω :=
    ae_all_iff.mpr fun k => ambientAdditive_agree_on_prefix D (clippedParticleDrift_lipschitz s (hδ k)) (hU k) hW
  have hU_Y : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ T : Time,
      (∀ t ≤ T, ∀ i, clippedParticleDrift s n (δ k) i (Y t ω) = b i (Y t ω)) →
      ∀ t ≤ T, U k t ω = Y t ω :=
    ae_all_iff.mpr fun k => ambientAdditive_agree_on_prefix D (clippedParticleDrift_lipschitz s (hδ k)) (hU k) hY
  have hY_X := ambientAdditive_agree_on_prefix D hb hY hW
  filter_upwards [hX.continuous, hs, hU_X, hU_Y, hY_X] with ω hc hS hUX hUY hYX
  intro T hSurv
  rcases hSurv with hsurvX | hsurvY
  · intro t ht
    exact (hYX T (fun u hu => heq _ (hsurvX u hu)) t ht).symm
  · obtain ⟨α, hα, hgap⟩ := AdditiveEndpoint.exists_uniform_gap_on_prefix hc T (fun t _ => hS t)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hε hα)
    have hkε : δ k ≤ ε := hk.le.trans (min_le_left _ _)
    have hkα : δ k ≤ α := hk.le.trans (min_le_right _ _)
    have hUX' := hUX k T (fun u hu i => by
      rw [ambientDrift_coe]
      exact clippedParticleDrift_agrees s i (X u ω) (fun j l hjl => hkα.trans (hgap u hu j l hjl)))
    have hUY' := hUY k T (fun u hu i => by
      have hr := hsurvY u hu
      let z : Chamber n := ⟨Y u ω, (rowRegion_strict hε hr).monotone⟩
      have he := clippedParticleDrift_agrees s i z (fun j l hjl => hkε.trans (hr.2 j l hjl))
      rw [heq _ hr i]
      change clippedParticleDrift s n (δ k) i z.val = ambientDrift s i z.val
      rwa [ambientDrift_coe])
    exact fun t ht => (hUX' t ht).symm.trans (hUY' t ht)

theorem contained_of_cutoff_ne_zero {ε R a : ℝ} (ha : 0 < a)
    (X : Time → Fin n → ℝ) (hX : Continuous X) (T : Time)
    (hχ : historyCutoff ε R a (pathSummary X T) ≠ 0) : pathSurvives ε R X T := by
  let S := pathSummary X T
  have hn : S.1 ≤ R := le_of_not_ge
    (fun h => hχ (historyCutoff_eq_zero_of_norm ha S h))
  have hg (i j : Fin n) (hij : i < j) : ε ≤ S.2 i j := le_of_not_ge
    (fun h => hχ (historyCutoff_eq_zero_of_gap ha S i j hij h))
  intro t ht
  refine ⟨(pathMaximum_le_iff _ continuous_norm X hX T R).mp hn t ht, ?_⟩
  intro i j hij
  exact (le_pathMinimum_iff (pairGap i j) (pairGap_lipschitz i j).continuous X hX T ε).mp
    (hg i j hij) t ht

theorem pathSummary_eq_of_prefix {X Y : Time → Fin n → ℝ} {T : Time}
    (h : ∀ t ≤ T, X t = Y t) : pathSummary X T = pathSummary Y T := by
  have hset (f : (Fin n → ℝ) → ℝ) :
      (fun t => f (X t)) '' Icc (0 : Time) T = (fun t => f (Y t)) '' Icc (0 : Time) T :=
    Set.image_congr (fun _ ht => congrArg f (h _ ht.2))
  change (sSup _, fun i j => sInf _) = (sSup _, fun i j => sInf _)
  apply Prod.ext
  · exact congrArg sSup (hset _)
  · ext i j
    exact congrArg sInf (hset _)

set_option maxHeartbeats 400000 in
/-- Replacing the true singular drift by a common smooth drift on the compact
strict region preserves every endpoint test multiplied by its history cutoff. -/
theorem localized_history_test_ae_eq (s : ℂ) (D : BrownianBasis n Ω μ)
    (x : Chamber n) (X : Time → Ω → Chamber n)
    (hX : IsAdditiveHPSolution s D x X) (hs : ∀ᵐ ω ∂μ, ∀ t : Time, Strict (X t ω))
    (b : Fin n → (Fin n → ℝ) → ℝ) (hb : ∀ i, ∃ L, LipschitzWith L (b i))
    (Y : Time → Ω → Fin n → ℝ) (hY : IsAmbientAdditiveSolution D b x.val Y)
    {ε R a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (heq : ∀ z, rowRegion ε R z → ∀ i, b i z = ambientDrift s i z)
    (f : (Fin n → ℝ) → ℝ) (T : Time) :
    (fun ω => historyCutoff ε R a (pathSummary (fun t => (X t ω).val) T) * f (X T ω).val)
      =ᵐ[μ] (fun ω => historyCutoff ε R a (pathSummary (fun t => Y t ω) T) * f (Y T ω)) := by
  filter_upwards [agree_on_either_contained_prefix s D x X hX hs b hb Y hY hε heq,
    hX.continuous, hY.continuous] with ω h ωX ωY
  let U := fun t => (X t ω).val
  let V := fun t => Y t ω
  let χU := historyCutoff ε R a (pathSummary U T)
  let χV := historyCutoff ε R a (pathSummary V T)
  have hUc : Continuous U := continuous_subtype_val.comp ωX
  have hVc : Continuous V := ωY
  change χU * f (U T) = χV * f (V T)
  by_cases hp : χU = 0 ∧ χV = 0
  · simp [hp.1, hp.2]
  have he : ∀ t ≤ T, U t = V t := by
    apply h T
    by_cases hU : χU = 0
    · exact Or.inr (contained_of_cutoff_ne_zero ha V hVc T (fun hV => hp ⟨hU, hV⟩))
    · exact Or.inl (contained_of_cutoff_ne_zero ha U hUc T hU)
  have hc : χU = χV := congrArg (historyCutoff ε R a) (pathSummary_eq_of_prefix he)
  rw [hc, he T le_rfl]

end HuaPickrell.DoobPathLocalization
