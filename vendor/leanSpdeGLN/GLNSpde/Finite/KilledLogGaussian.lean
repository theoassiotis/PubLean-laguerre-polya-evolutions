module

public import GLNSpde.Finite.LogIntertwining
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMarkovLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Scalar log-Brownian laws and the joint Feller input for the
Karlin–McGregor identification in Proposition 2.1. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology CompactlySupported

namespace GLNSpde

/-- Transition law of an independent logarithmic coordinate in (24). -/
def glLogGaussianLaw (θ : ℝ) (n : ℕ) (t : ℝ≥0) (x : ℝ) : Measure ℝ :=
  gaussianReal (x + glLogDrift θ n * t) t

instance glLogGaussianLaw_probability (θ : ℝ) (n : ℕ) (t : ℝ≥0) (x : ℝ) :
    IsProbabilityMeasure (glLogGaussianLaw θ n t x) := inferInstanceAs
      (IsProbabilityMeasure (gaussianReal (x + glLogDrift θ n * t) t))

theorem glLogGaussianLaw_zero (θ : ℝ) (n : ℕ) (x : ℝ) :
    glLogGaussianLaw θ n 0 x = Measure.dirac x := by
  simp [glLogGaussianLaw]

theorem glLogGaussianLaw_density (θ : ℝ) (n : ℕ) {t : ℝ≥0} (ht : t ≠ 0) (x : ℝ) :
    glLogGaussianLaw θ n t x = volume.withDensity
      (fun y => ENNReal.ofReal (glLogGaussian θ n t x y)) := by
  rw [glLogGaussianLaw, gaussianReal_of_var_ne_zero _ ht]
  rfl

private theorem gaussianReal_standard_affine (t : ℝ≥0) (m : ℝ) :
    (gaussianReal 0 1).map (fun u => m + Real.sqrt (t : ℝ) * u) = gaussianReal m t := by
  have h1 : Measurable (fun u : ℝ => m + u) := measurable_const.add measurable_id
  have h2 : Measurable (fun u : ℝ => Real.sqrt (t : ℝ) * u) := measurable_const.mul measurable_id
  have he := (Measure.map_map (μ := gaussianReal 0 1) h1 h2).symm
  change (gaussianReal 0 1).map ((fun u => m + u) ∘ (fun u => Real.sqrt (t : ℝ) * u)) = _
  rw [he, gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt t.coe_nonneg]

theorem glLogGaussianLaw_pi_affine (θ : ℝ) (n : ℕ) (t : ℝ≥0) (x : Fin n → ℝ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
      (fun u i => x i + glLogDrift θ n * t + Real.sqrt (t : ℝ) * u i) =
        Measure.pi (fun i => glLogGaussianLaw θ n t (x i)) := by
  let f (i : Fin n) (u : ℝ) := x i + glLogDrift θ n * t + Real.sqrt (t : ℝ) * u
  have hf (i : Fin n) : Measurable (f i) := measurable_const.add (measurable_const.mul measurable_id)
  change (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (fun u i => f i (u i)) = _
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  congr 1
  funext i
  exact gaussianReal_standard_affine t _

theorem independentTransitionAction_glLogGaussianLaw (θ : ℝ) (n : ℕ) (t : ℝ≥0)
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) (x : Fin n → ℝ) :
    independentTransitionAction (glLogGaussianLaw θ n) t F x =
      ∫ u : Fin n → ℝ, F (fun i => x i + glLogDrift θ n * t + Real.sqrt (t : ℝ) * u i)
        ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  rw [independentTransitionAction, ← glLogGaussianLaw_pi_affine θ n t x]
  have hm : Measurable (fun u : Fin n → ℝ => fun i =>
      x i + glLogDrift θ n * t + Real.sqrt (t : ℝ) * u i) :=
    Measurable.of_eval fun i => measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  exact integral_map hm.aemeasurable hF.aestronglyMeasurable

/-- Joint Feller continuity includes elapsed time zero and needs only a
bounded continuous terminal test. -/
theorem continuous_independentTransitionAction_glLogGaussianLaw (θ : ℝ) (n : ℕ)
    (F : (Fin n → ℝ) → ℝ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ x, ‖F x‖ ≤ C) :
    Continuous (fun p : ℝ≥0 × (Fin n → ℝ) =>
      independentTransitionAction (glLogGaussianLaw θ n) p.1 F p.2) := by
  simp_rw [independentTransitionAction_glLogGaussianLaw θ n _ F hF.measurable]
  apply continuous_of_dominated (bound := fun _ => C)
  · intro p
    exact (hF.measurable.comp (Measurable.of_eval fun i =>
      measurable_const.add (measurable_const.mul (measurable_pi_apply i)))).aestronglyMeasurable
  · exact fun _ => ae_of_all _ fun _ => hC _
  · exact integrable_const _
  · apply ae_of_all
    intro u
    apply hF.comp
    apply continuous_pi
    intro i
    exact (((continuous_apply i).comp continuous_snd).add
      (continuous_const.mul (NNReal.continuous_coe.comp continuous_fst))).add
      (((Real.continuous_sqrt.comp (NNReal.continuous_coe.comp continuous_fst))).mul continuous_const)

theorem continuous_alternatingAction_glLogGaussianLaw (θ : ℝ) (n : ℕ)
    (f : C_c(strictChamber n, ℝ)) :
    Continuous (fun p : ℝ≥0 × (Fin n → ℝ) =>
      independentTransitionAction (glLogGaussianLaw θ n) p.1
        (chamberAlternatingExtension (chamberCompactExtension f)) p.2) := by
  have hc := continuous_chamberAlternatingExtension_of_support (chamberCompactExtension f)
    (continuous_chamberCompactExtension f) (support_chamberCompactExtension f)
  have hs := hasCompactSupport_chamberAlternatingExtension_of_support (chamberCompactExtension f)
    (hasCompactSupport_chamberCompactExtension f) (support_chamberCompactExtension f)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  exact continuous_independentTransitionAction_glLogGaussianLaw θ n _ hc C hC

end GLNSpde
