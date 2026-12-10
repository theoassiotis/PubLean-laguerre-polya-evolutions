module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShift

/-! Random initial states in actual scalar SDEs on a fixed Brownian basis. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.CanonicalItoTimeShift
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- An all-sample continuous zero-drift scalar solution with a prescribed
random starting value. Its equation uses the canonical Itô integral. -/
structure RandomInitialScalarSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (σ : ℝ → ℝ) (hσc : Continuous σ) (ξ : Ω → ℝ) where
  path : ℝ≥0 → Ω → ℝ
  adapted : StronglyAdapted ℱ path
  continuous_path : ∀ ω, Continuous (fun t => path t ω)
  initial : ∀ ω, path 0 ω = ξ ω
  equation : ∀ᵐ ω ∂P, ∀ t, path t ω = ξ ω +
    continuousLocalIto hB ℱ hBa hind (fun s ω => σ (path s ω))
      (fun t => hσc.comp_stronglyMeasurable (adapted t))
      (Eventually.of_forall fun ω => hσc.comp (continuous_path ω)) t ω

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {hσc : Continuous σ}

/-- Bounded Lipschitz scalar coefficients give an actual global solution
from every square-integrable, initially measurable random state. -/
theorem exists_randomInitialScalarSolution_bounded
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (L C : ℝ≥0) (hσL : LipschitzWith L σ) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P) :
    Nonempty (RandomInitialScalarSolution P B hB ℱ hBa hind σ hσL.continuous ξ) := by
  let σV := fun z : Fin 1 → ℝ => fun _ _ : Fin 1 => σ (z 0)
  let ξV := fun ω => fun _ : Fin 1 => ξ ω
  have hξVa : StronglyMeasurable[ℱ 0] ξV :=
    (continuous_pi fun _ : Fin 1 => (continuous_id : Continuous (fun r : ℝ => r))).comp_stronglyMeasurable hξa
  have hξV2 : MemLp ξV 2 P := by
    refine hξ2.of_le (hξVa.mono (ℱ.le 0)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by simp [ξV]
  have heval : LipschitzWith 1 (fun z : Fin 1 → ℝ => z 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [dist_eq_norm, Pi.sub_apply, NNReal.coe_one, one_mul] using norm_le_pi_norm (z-w) 0
  have hσVL : ∀ i j, LipschitzWith L (fun z => σV z i j) := fun _ _ => by
    simpa only [σV, Function.comp_def, mul_one] using hσL.comp heval
  have hvσ : ∀ z i j, ‖σV z i j‖ ≤ (C : ℝ)*(1+‖z‖) := by
    intro z i j
    exact (hσb _).trans (by nlinarith [norm_nonneg z, C.coe_nonneg])
  obtain ⟨X, hXa, hXc, _, _, hX0, _, _, he⟩ :=
    MatrixBougerol.GeneralL2PicardSDE.exists_general_sde 1 1
      (fun _ => B) (fun _ => hB) ℱ (fun _ => hBa) (fun _ => hind)
      (fun _ _ => 0) σV 0 L 0 C (fun _ => by simp) hσVL
      (fun _ _ => by simp) hvσ ξV hξVa hξV2
  let Z := fun t ω => X t ω 0
  have hZa : StronglyAdapted ℱ Z := fun t => (continuous_apply 0).comp_stronglyMeasurable (hXa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    hXc.mono fun _ hc => (continuous_apply 0).comp hc
  have hZ0 : Z 0 =ᵐ[P] ξ := hX0.mono fun _ h => congrFun h 0
  obtain ⟨z, hza, hz0, hzZ⟩ := exists_continuous_adapted_initial_repair ℱ hnull
    ξ hξa Z hZa hZc hZ0
  have hl := MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_indistinguishable
    hB ℱ hBa hind (fun t ω => σ (Z t ω)) (fun t ω => σ (z ω t))
    (fun t => hσL.continuous.comp_stronglyMeasurable (hZa t))
    (fun t => hσL.continuous.comp_stronglyMeasurable (hza t))
    (hZc.mono fun _ hc => hσL.continuous.comp hc)
    (Eventually.of_forall fun ω => hσL.continuous.comp (z ω).continuous)
    (hzZ.mono fun _ h t => congrArg σ (h t).symm)
  refine ⟨⟨(fun t ω => z ω t), hza, (fun ω => (z ω).continuous), hz0, ?_⟩⟩
  filter_upwards [he, hZ0, hzZ, hl] with ω he h0 hz hl t
  have ht := he t 0
  simp only [Fin.sum_univ_one, integral_zero, sub_zero] at ht
  change Z t ω - Z 0 ω = _ at ht
  rw [h0, hl t] at ht
  rw [hz t]
  linarith only [ht]

/-- Every deterministic initial state is also a constant random initial state. -/
def globalScalarSolution_toRandomInitial {x : ℝ}
    (Z : GlobalScalarSolution P B hB ℱ hBa hind σ hσc x) :
    RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc (fun _ => x) where
  path := Z.path
  adapted := Z.adapted
  continuous_path := Z.continuous_path
  initial := Z.initial
  equation := Z.equation

/-- Restart of a genuine global scalar SDE is a random-initial solution on
the shifted Brownian basis. Its path is the same original path at later times. -/
def globalScalarSolution_shiftedRandomInitial {x : ℝ}
    (Z : GlobalScalarSolution P B hB ℱ hBa hind σ hσc x) (s : ℝ≥0) :
    RandomInitialScalarSolution P (shiftedBrownian B s) (shiftedBrownian_isBrownian hB s)
      (shiftedFiltration ℱ s) (shiftedBrownian_adapted ℱ B hBa s)
      (shiftedBrownian_increment_indep ℱ B hind s) σ hσc (Z.path s) where
  path t := Z.path (s+t)
  adapted t := Z.adapted (s+t)
  continuous_path ω := (Z.continuous_path ω).comp (continuous_const.add continuous_id)
  initial ω := congrArg (fun t => Z.path t ω) (add_zero s)
  equation := globalScalarSolution_timeShift Z s

end InterlacingDiffusions.Stochastic.ScalarStartLaw
