import ISDE.Finite.StrictDoobSemigroup
import ISDE.Finite.IndependentAffineDynkin

/-! The literal finite-horizon change of path measure used for the Doob
transform. The killed affine paths are weighted by their terminal
Vandermonde with its exact exponential normalization. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ISDE.Finite

open LaguerreGeneral.Internal ISDE.Approximation
open InterlacingDiffusions (determinantKernel)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The normalized Vandermonde weight at a terminal row. -/
noncomputable def strictDoobTerminalWeight (η : ℝ)
    (x : strictPositiveFiniteChamber N) (t : ℝ≥0) (y : Fin N → ℝ) : ℝ :=
  Real.exp (-vandermondeEigenvalue η N * (t:ℝ)) *
    (descendingVandermonde y / descendingVandermonde x.val)

theorem measurable_strictDoobTerminalWeight (η : ℝ)
    (x : strictPositiveFiniteChamber N) (t : ℝ≥0) :
    Measurable (strictDoobTerminalWeight η x t) :=
  measurable_const.mul (contDiff_descendingVandermonde.continuous.measurable.div measurable_const)

/-- The original independent paths, restricted to survival up to time t
and reweighted by the paper's normalized positive eigenfunction. -/
noncomputable def strictDoobHorizonLaw (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (t : ℝ≥0) : Measure (Fin N → Ω) :=
  let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
  ((Measure.pi fun _ : Fin N => P).restrict (collisionObservationEvent X t)ᶜ).withDensity
    (fun w => ENNReal.ofReal (strictDoobTerminalWeight η x t (X t w)))

private theorem map_withDensity_of_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {u : A → B} (hu : Measurable u) {q : B → ℝ≥0∞} (hq : Measurable q) :
    (μ.withDensity (q ∘ u)).map u = (μ.map u).withDensity q := by
  ext S hS
  rw [Measure.map_apply hu hS, withDensity_apply _ (hu hS), withDensity_apply _ hS,
    Measure.restrict_map hu hS, lintegral_map hq hu]
  rfl

/-- The actual weighted surviving paths have the exact terminal law (78). -/
theorem map_strictDoobHorizonLaw (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (t : ℝ≥0) (ht : 0 < t) :
    (strictDoobHorizonLaw D η x t).map
        (independentAffineProcess D (1-η/2-(N:ℝ)) x.val t) =
      ((strictDoobSemigroup D η N).kernel t x).map Subtype.val := by
  let b : ℝ := 1-η/2-(N:ℝ)
  let X := independentAffineProcess D b x.val
  let μ := (Measure.pi fun _ : Fin N => P).restrict (collisionObservationEvent X t)ᶜ
  let U := strictPositiveFiniteChamber N
  let q := fun y => ENNReal.ofReal (strictDoobTerminalWeight η x t y)
  let f := fun y => determinantKernel (scalarRankTransitionDensity D η N t ht) x.val y
  have hX : Measurable (X t) := measurable_independentAffineProcess D b x.val t
  have hq : Measurable q := (measurable_strictDoobTerminalWeight η x t).ennreal_ofReal
  have hf : Measurable f := by
    have hp (i : Fin N) : Measurable (scalarRankTransitionDensity D η N t ht (x.val i)) :=
      (measurable_scalarAffineTransitionDensity D b t ht).comp (measurable_const.prodMk measurable_id)
    exact (continuous_id.matrix_det : Continuous (Matrix.det : Matrix (Fin N) (Fin N) ℝ → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => (hp i).comp (measurable_pi_apply j))
  have hK : μ.map (X t) = (volume.restrict U).withDensity (fun y => ENNReal.ofReal (f y)) :=
    (independentAffineKilledTransitionLaw_eq_determinant_density D η x.val x.property.1
      (fun i => (x.property.2 i).le) t ht).2
  change (μ.withDensity (q ∘ X t)).map (X t) = _
  rw [map_withDensity_of_comp μ hX hq, hK, ← withDensity_mul _ hf.ennreal_ofReal hq,
    map_strictDoobSemigroup D η t ht x, positiveChamberLebesgue_eq_strictPositive]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_strictPositiveFiniteChamber N).measurableSet]
    with y hy
  have hqpos : 0 ≤ strictDoobTerminalWeight η x t y :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (descendingVandermonde_pos hy.1).le
      (descendingVandermonde_pos x.property.1).le)
  have he : finiteDoobDensity D η N t ht x.val y = strictDoobTerminalWeight η x t y * f y := rfl
  change ENNReal.ofReal (f y) * ENNReal.ofReal (strictDoobTerminalWeight η x t y) =
    ENNReal.ofReal (finiteDoobDensity D η N t ht x.val y)
  rw [he, ENNReal.ofReal_mul hqpos]
  exact mul_comm (ENNReal.ofReal (f y)) (ENNReal.ofReal (strictDoobTerminalWeight η x t y))

/-- The finite-horizon change of measure is conservative. -/
theorem isProbabilityMeasure_strictDoobHorizonLaw (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (t : ℝ≥0) (ht : 0 < t) :
    IsProbabilityMeasure (strictDoobHorizonLaw D η x t) := by
  let Q := strictDoobHorizonLaw D η x t
  let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
  have hX : Measurable (X t) := measurable_independentAffineProcess D _ _ t
  let := (strictDoobSemigroup D η N).markov t
  let : IsProbabilityMeasure
      (((strictDoobSemigroup D η N).kernel t x).map (Subtype.val :
        strictPositiveFiniteChamber N → Fin N → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have h := congrArg (fun μ : Measure (Fin N → ℝ) => μ univ)
    (map_strictDoobHorizonLaw D η x t ht)
  change (Q.map (X t)) univ = _ at h
  refine ⟨?_⟩
  change Q univ = 1
  simpa only [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ] using h

/-- On a single full-measure event under the surviving law, the independent
paths are continuous, start from x, and stay strictly positive and ordered
throughout the entire indicated horizon. -/
theorem independentAffineSurvival_ae_strict_paths (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) :
    let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
    ∀ᵐ w ∂(Measure.pi fun _ : Fin N => P).restrict (collisionObservationEvent X T)ᶜ,
      Continuous (fun t => X t w) ∧ X 0 w = x.val ∧
        ∀ s : ℝ≥0, s ≤ T → X s w ∈ strictPositiveFiniteChamber N := by
  dsimp only
  let b : ℝ := 1-η/2-(N:ℝ)
  let X := independentAffineProcess D b x.val
  let μ := Measure.pi (fun _ : Fin N => P)
  let A := (collisionObservationEvent X T)ᶜ
  have hA : MeasurableSet A := (measurableSet_collisions_affine D b x.val T).compl
  have hXpos : ∀ᵐ w ∂μ, ∀ i (s : ℝ≥0), 0 < s → 0 < X s w i := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin N => P) i).quasiMeasurePreserving.ae
      (ae_scalarAffineProcess_pos b (x.property.2 i).le (D.brownian 0).cont)
  change ∀ᵐ w ∂μ.restrict A,
      Continuous (fun t => X t w) ∧ X 0 w = x.val ∧
        ∀ s : ℝ≥0, s ≤ T → X s w ∈ strictPositiveFiniteChamber N
  filter_upwards [ae_restrict_mem (μ := μ) hA,
    ae_restrict_of_ae (ae_independentAffineProcess_zero D b x.val),
    ae_restrict_of_ae hXpos, ae_restrict_of_ae (ae_continuous_independentAffineProcess D b x.val)]
    with w hw h0 hp hc
  change X 0 w = x.val at h0
  refine ⟨hc, h0, fun s hst => ⟨?_, ?_⟩⟩
  · have hinit : StrictAnti (X 0 w) := by rw [h0]; exact x.property.1
    apply strictAnti_of_noCollision hc hinit
    rintro ⟨u, hu, i, j, hij, he⟩
    exact hw ((mem_collisionObservationEvent_iff X T w hc).mpr ⟨u, hu.trans hst, i, j, hij, he⟩)
  · intro i
    rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with hs | hs
    · rw [← hs, h0]
      exact x.property.2 i
    · exact hp i s hs

/-- The same single path event has full transformed measure. -/
theorem strictDoobHorizonLaw_ae_strict_paths (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) :
    let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
    ∀ᵐ w ∂strictDoobHorizonLaw D η x T,
      Continuous (fun t => X t w) ∧ X 0 w = x.val ∧
        ∀ s : ℝ≥0, s ≤ T → X s w ∈ strictPositiveFiniteChamber N :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (independentAffineSurvival_ae_strict_paths D η x T)

omit [IsProbabilityMeasure P] in
/-- The literal terminal weight, expressed on the original space using the
survival indicator. -/
theorem strictDoobHorizonLaw_apply_indicator (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (T : ℝ≥0) {A : Set (Fin N → Ω)}
    (hA : MeasurableSet A) :
    let X := independentAffineProcess D (1-η/2-(N:ℝ)) x.val
    strictDoobHorizonLaw D η x T A = ∫⁻ w,
      (A ∩ (collisionObservationEvent X T)ᶜ).indicator
        (fun v => ENNReal.ofReal (strictDoobTerminalWeight η x T (X T v))) w
      ∂Measure.pi (fun _ : Fin N => P) := by
  dsimp only
  rw [strictDoobHorizonLaw, withDensity_apply _ hA, Measure.restrict_restrict hA,
    lintegral_indicator (hA.inter (measurableSet_collisions_affine D _ _ T).compl)]

end ISDE.Finite
