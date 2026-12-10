module

public import HuaPickrell.DoobPathLocalization
public import HuaPickrell.KilledProductLaw
public import HuaPickrell.ScalarGaugeFixedEuler
public import HuaPickrell.ScalarMoments
import Mathlib.Tactic

/-! Strict compact history cutoffs exhaust the killed and interacting paths. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace HuaPickrell.DoobCutoffExhaustion

open EulerPathTests

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def cutoffGap (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
def cutoffRadius (k : ℕ) : ℝ := (k : ℝ) + 1

theorem cutoffGap_pos (k : ℕ) : 0 < cutoffGap k := by unfold cutoffGap; positivity

noncomputable def cutoff (k : ℕ) (X : Time → Fin n → ℝ) (T : Time) : ℝ :=
  historyCutoff (cutoffGap k) (cutoffRadius k) (cutoffGap k) (pathSummary X T)

theorem cutoff_mem_Icc (k : ℕ) (X : Time → Fin n → ℝ) (T : Time) :
    cutoff k X T ∈ Icc (0 : ℝ) 1 :=
  historyCutoff_mem_Icc _ _ _ _

theorem cutoff_eventually_one (X : Time → Fin n → ℝ) (hc : Continuous X) (T : Time)
    (hs : ∀ t ≤ T, StrictMono (X t)) : ∀ᶠ k : ℕ in atTop, cutoff k X T = 1 := by
  let Y : Time → Chamber n := fun t => ⟨X (min t T), (hs _ (min_le_right _ _)).monotone⟩
  have hY : Continuous Y :=
    (hc.comp (continuous_id.min continuous_const)).subtype_mk _
  obtain ⟨α, hα, hgap⟩ := AdditiveEndpoint.exists_uniform_gap_on_prefix hY T
    (fun t _ => hs _ (min_le_right _ _))
  have hgap' : ∀ t ≤ T, ∀ i j : Fin n, i < j → α ≤ X t j - X t i := by
    intro t ht i j hij
    simpa only [Y, min_eq_left ht] using hgap t ht i j hij
  have hNorm : Continuous (fun t => ‖X t‖) := hc.norm
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (bot_le : (0 : Time) ≤ T)) hNorm.continuousOn
  have hg : Tendsto cutoffGap atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hR : Tendsto cutoffRadius atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually (gt_mem_nhds (show 0 < α / 2 by positivity)),
    hg.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hR.eventually (eventually_ge_atTop (‖X u‖ + 1))] with k hkα hk1 hkR
  apply historyCutoff_path_eq_one (cutoffGap_pos k) X hc T
  · intro t ht
    exact (hu ⟨bot_le, ht⟩).trans (by linarith)
  · intro t ht i j hij
    exact (by linarith : cutoffGap k + cutoffGap k ≤ α).trans (hgap' t ht i j hij)

/-- A collision anywhere on the closed interval forces the history cutoff to vanish. -/
theorem cutoff_eq_zero_of_collision (X : Time → Fin n → ℝ) (hc : Continuous X) (T : Time)
    (h : ∃ t ≤ T, ∃ i j : Fin n, i ≠ j ∧ X t i = X t j) (k : ℕ) :
    cutoff k X T = 0 := by
  by_contra hn
  have hcont := DoobPathLocalization.contained_of_cutoff_ne_zero (cutoffGap_pos k) X hc T hn
  obtain ⟨t, ht, i, j, hij, he⟩ := h
  exact hij ((rowRegion_strict (cutoffGap_pos k) (hcont t ht)).injective he)

/-- Every coordinate of the actual product diffusion becomes the explicit
globally regular additive equation under the Lamperti map. -/
theorem ambient_product_arsinh (D : BrownianBasis n Ω μ) (c d : ℝ) (x : Fin n → ℝ)
    (Z : Time → Ω → Fin n → ℝ) (hZ : ProductScalar.IsProductSolution D c d x Z) :
    IsAmbientAdditiveSolution D (fun i y => ScalarGauge.beta c d (y i))
      (fun i => Real.arsinh (x i)) (fun t ω i => Real.arsinh (Z t ω i)) := by
  have hA (i : Fin n) := ScalarMoments.affine_arsinh_ambient (ProductScalar.coordinateBasis D i)
    c d (x i) (fun t ω => Z t ω i) (hZ i)
  have h0 := ProductScalar.productSolution_initial D c d hZ
  have ha := ProductScalar.productSolution_adapted D c d hZ
  have hc := ProductScalar.productSolution_continuous D c d hZ
  have hMap : Continuous (fun z : Fin n → ℝ => fun i => Real.arsinh (z i)) :=
    continuous_pi fun i => Real.continuous_arsinh.comp (continuous_apply i)
  refine ⟨h0.mono (fun _ h => congrArg (fun z : Fin n → ℝ => fun i => Real.arsinh (z i)) h),
    fun t => hMap.comp_stronglyMeasurable (ha t),
    hc.mono (fun _ h => hMap.comp h), ?_⟩
  filter_upwards [ae_all_iff.mpr fun i => (hA i).equation] with ω he
  intro t i
  have hh := he i t (0 : Fin 1)
  have hb (z : ℝ) : lampertiRemainder (⟨-c / 2, d / 2⟩ : ℂ) 1 0 (fun _ => z) =
      ScalarGauge.beta c d z :=
    ScalarGauge.additiveDrift_eq_beta c d _ _
  simpa only [hb, ProductScalar.coordinateBasis] using hh

end HuaPickrell.DoobCutoffExhaustion
