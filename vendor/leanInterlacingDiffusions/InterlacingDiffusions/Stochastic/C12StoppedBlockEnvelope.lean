module

public import InterlacingDiffusions.Analysis.BlockAbsoluteEnvelope
public import InterlacingDiffusions.Stochastic.C12KilledBackwardExhaustion

/-! Explicit noncircular domination for the actual stopped signed block test.
The source-wide scalar density/speed/normalized C-flux estimates are named
inputs. Compact terminal support alone is not claimed to prove those bounds. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Matrix Filter
open scoped NNReal Topology

namespace InterlacingDiffusions.Stochastic
open Analysis

/-- Uniform scalar row estimates at the actual stopped source points produce
exactly an integrable envelope for cutoff removal, without block positivity,
submass or an initial-law moment hypothesis. -/
theorem stopped_block_action_envelope {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsFiniteMeasure P] {nx ny : ℕ}
    (μ : Measure A) (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (X : ℝ≥0 → Ω → Fin nx → ℝ) (Y : ℝ≥0 → Ω → Fin ny → ℝ)
    (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ)
    (f : A → ℝ) (hf : Integrable f μ) (θ : ℝ) (ρ : ℕ → Ω → ℝ≥0)
    {R : ℝ} (hR : 0 ≤ R)
    (hscalar : ∀ n, ∀ᵐ ω ∂P, ∀ z, ScalarBlockEnvelope B
      (p (θ-ρ n ω)) (F (θ-ρ n ω)) (phat (θ-ρ n ω)) mhat
      (X (ρ n ω) ω) (xp z) (Y (ρ n ω) ω) (yp z) R) :
    Integrable (fun _ : Ω => determinantEnvelope (nx+ny) R * ∫ z, |f z| ∂μ) P ∧
      ∀ n, ∀ᵐ ω ∂P,
        ‖∫ z, f z * diffusionBlockDensity B (p (θ-ρ n ω)) (F (θ-ρ n ω)) (phat (θ-ρ n ω)) mhat
          (X (ρ n ω) ω) (xp z) (Y (ρ n ω) ω) (yp z) ∂μ‖ ≤
        determinantEnvelope (nx+ny) R * ∫ z, |f z| ∂μ := by
  refine ⟨integrable_const _,?_⟩
  intro n
  filter_upwards [hscalar n] with ω hω
  simpa only [Real.norm_eq_abs] using signed_block_action_envelope μ B (p (θ-ρ n ω)) (F (θ-ρ n ω)) (phat (θ-ρ n ω)) mhat
    (X (ρ n ω) ω) (Y (ρ n ω) ω) xp yp f hf hR hω

/-- In the compact terminal producer the L¹ norm is genuinely finite, from
continuity of the signed terminal test and finiteness of the restricted
terminal measure. All source scalar estimates remain explicit. -/
theorem stopped_compact_block_action_envelope {Ω A : Type*} [MeasurableSpace Ω]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    {P : Measure Ω} [IsFiniteMeasure P] {nx ny : ℕ}
    (μ : Measure A) [IsFiniteMeasure μ] (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (X : ℝ≥0 → Ω → Fin nx → ℝ) (Y : ℝ≥0 → Ω → Fin ny → ℝ)
    (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ)
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (ρ : ℕ → Ω → ℝ≥0)
    {R : ℝ} (hR : 0 ≤ R)
    (hscalar : ∀ n, ∀ᵐ ω ∂P, ∀ z, ScalarBlockEnvelope B
      (p (θ-ρ n ω)) (F (θ-ρ n ω)) (phat (θ-ρ n ω)) mhat
      (X (ρ n ω) ω) (xp z) (Y (ρ n ω) ω) (yp z) R) :
    Integrable (fun _ : Ω => determinantEnvelope (nx+ny) R * ∫ z, |f z| ∂μ) P ∧
      ∀ n, ∀ᵐ ω ∂P,
        ‖∫ z, f z * diffusionBlockDensity B (p (θ-ρ n ω)) (F (θ-ρ n ω)) (phat (θ-ρ n ω)) mhat
          (X (ρ n ω) ω) (xp z) (Y (ρ n ω) ω) (yp z) ∂μ‖ ≤
        determinantEnvelope (nx+ny) R * ∫ z, |f z| ∂μ := by
  have hf' : Integrable f μ := by
    simpa only [integrableOn_univ] using hf.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  exact stopped_block_action_envelope μ B p F phat mhat X Y xp yp f hf' θ ρ hR hscalar

end InterlacingDiffusions.Stochastic
