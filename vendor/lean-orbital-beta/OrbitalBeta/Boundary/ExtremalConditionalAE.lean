module

public import OrbitalBeta.Boundary.ExtremalConditionalLimits
public import OrbitalBeta.Foundations.ReverseConditionalAE

/-! Full almost-everywhere reverse conditional convergence under extremal laws. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace OrbitalBeta
open Draft Foundations

theorem extremal_condExp_tail_ae_tendsto {K : Links} {M : Law}
    (hM : Extremal K M) {X : Array → ℝ} (hX : MemLp X 2 (M : Measure Array)) :
    ∀ᵐ a ∂(M : Measure Array), Tendsto (fun n => (M : Measure Array)[X | tailSigma n] a)
      atTop (𝓝 (∫ a, X a ∂(M : Measure Array))) := by
  apply ae_tendsto_condExp_of_tendsto_eLpNorm (M : Measure Array) tailSigma
    tailSigma_le_array tailSigma_antitone hX (memLp_const _) measurable_const
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n => (M : Measure Array)[X | tailSigma n])
    (fun n => hX.condExp (m := tailSigma n) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    (fun _ : Array => ∫ a, X a ∂(M : Measure Array)) (memLp_const _)).mp
      (extremal_condExp_tail_L2_limit hM hX).1

theorem extremal_countable_condExp_tail_ae_tendsto {K : Links} {M : Law}
    (hM : Extremal K M) (X : ℕ → Array → ℝ)
    (hX : ∀ k, MemLp (X k) 2 (M : Measure Array)) :
    ∀ᵐ a ∂(M : Measure Array), ∀ k : ℕ,
      Tendsto (fun n => (M : Measure Array)[X k | tailSigma n] a) atTop
        (𝓝 (∫ a, X k a ∂(M : Measure Array))) :=
  ae_all_iff.mpr fun k => extremal_condExp_tail_ae_tendsto hM (hX k)

end OrbitalBeta
