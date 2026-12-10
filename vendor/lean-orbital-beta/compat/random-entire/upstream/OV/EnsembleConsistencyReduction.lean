module

public import OV.HuaPickrellNormalization
public import OV.InverseLaguerreNormalization
public import OV.DixonAndersonDensity

/-! # Reducing ensemble consistency to unnormalized adjacent integrals

The normalizing constants need not be evaluated. Any proportionality identity
for the actual Markov kernel and the raw row densities implies consistency of
the internally normalized probability rows, and conversely.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OV.Ensembles

theorem normalize_comp_of_proportional {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (κ : Kernel S T) [IsMarkovKernel κ] (μ : Measure S) (ν : Measure T)
    (hμ : FinitePositiveMass μ) (hν : FinitePositiveMass ν)
    (c : ℝ≥0∞) (hc : κ ∘ₘ μ = c • ν) :
    κ ∘ₘ (normalize μ hμ : Measure S) = (normalize ν hν : Measure T) := by
  have he : κ ∘ₘ (normalize μ hμ : Measure S) = ((μ univ)⁻¹ * c) • ν := by
    change κ ∘ₘ ((μ univ)⁻¹ • μ) = _
    rw [Measure.comp_smul, hc, smul_smul]
  have hp : IsProbabilityMeasure (κ ∘ₘ (normalize μ hμ : Measure S)) := inferInstance
  have hm : ((μ univ)⁻¹ * c) * ν univ = 1 := by
    have hh := congrArg (fun ρ : Measure T => ρ univ) he
    simpa only [measure_univ, Measure.smul_apply, smul_eq_mul] using hh.symm
  have hs : (μ univ)⁻¹ * c = (ν univ)⁻¹ := by
    calc
      _ = ((μ univ)⁻¹ * c) * (ν univ * (ν univ)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hν.positive.ne' hν.finite.ne, mul_one]
      _ = (((μ univ)⁻¹ * c) * ν univ) * (ν univ)⁻¹ := by ac_rfl
      _ = _ := by rw [hm, one_mul]
  rw [he, hs]
  rfl

theorem restore_raw_measure {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (hμ : FinitePositiveMass μ) :
    μ = μ univ • (normalize μ hμ : Measure S) := by
  change μ = μ univ • ((μ univ)⁻¹ • μ)
  rw [smul_smul, ENNReal.mul_inv_cancel hμ.positive.ne' hμ.finite.ne, one_smul]

/-- Exact equivalence, allowing any extended-nonnegative scalar; no separate
positivity or finiteness assumption on the proportionality constant is needed. -/
theorem coherentRows_iff_raw_proportional (θ : ℝ) (hθ : 0 < θ)
    (raw : (N : ℕ) → Measure (Tuple N)) (hm : ∀ N, FinitePositiveMass (raw N)) :
    Orbital.CoherentRows θ hθ (fun N => normalize (raw N) (hm N)) ↔
      ∀ N, ∃ c : ℝ≥0∞, Orbital.dixonAndersonKernel N θ hθ ∘ₘ raw (N + 1) = c • raw N := by
  constructor
  · intro hc N
    refine ⟨raw (N + 1) univ * (raw N univ)⁻¹, ?_⟩
    calc
      _ = Orbital.dixonAndersonKernel N θ hθ ∘ₘ
          (raw (N + 1) univ • (normalize (raw (N + 1)) (hm (N + 1)) : Measure (Tuple (N + 1)))) :=
        congrArg (fun μ => Orbital.dixonAndersonKernel N θ hθ ∘ₘ μ)
          (restore_raw_measure _ _)
      _ = raw (N + 1) univ • (normalize (raw N) (hm N) : Measure (Tuple N)) := by
        rw [Measure.comp_smul, hc N]
      _ = _ := smul_smul _ _ _
  · intro hc N
    obtain ⟨c, he⟩ := hc N
    exact normalize_comp_of_proportional _ _ _ (hm (N + 1)) (hm N) c he

theorem huaPickrellConsistency_iff_raw {β : ℝ} (hβ : 0 < β) (s : HPParameter) :
    HuaPickrellConsistency β hβ s ↔ ∀ N, ∃ c : ℝ≥0∞,
      Orbital.dixonAndersonKernel N (β / 2) (div_pos hβ (by norm_num)) ∘ₘ
        hpUnnormalized β s.value (N + 1) = c • hpUnnormalized β s.value N :=
  coherentRows_iff_raw_proportional _ _ _ (hpUnnormalized_mass β hβ.le s)

theorem inverseLaguerreConsistency_iff_raw {β : ℝ} (hβ : 0 < β) (η : ILParameter) :
    InverseLaguerreConsistency β hβ η ↔ ∀ N, ∃ c : ℝ≥0∞,
      Orbital.dixonAndersonKernel N (β / 2) (div_pos hβ (by norm_num)) ∘ₘ
        ilUnnormalized β η.value (N + 1) = c • ilUnnormalized β η.value N :=
  coherentRows_iff_raw_proportional _ _ _ (ilUnnormalized_mass β hβ.le η)

end OV.Ensembles
