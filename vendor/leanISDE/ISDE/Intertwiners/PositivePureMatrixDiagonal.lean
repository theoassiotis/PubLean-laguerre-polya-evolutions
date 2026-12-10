import ISDE.Intertwiners.PositivePureMatrixSeries
import ISDE.Approximation.RankOneSpline
import OrbitalBetaRandomEntire.FiniteMatrixDiagonalUniqueness
import OrbitalBetaRandomEntire.NativeDiagonalLaw

/-! The diagonal vector of the positive rank-one model. Each row of the
Gaussian input yields its own independent rate-one Gamma sequence. The
residual scalar diagonal converts the positive series to the checked
native centered series. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ISDE

open OV.MatrixModel OrbitalBeta.Draft OrbitalBeta.Foundations
open OrbitalBetaRandomEntire OrbitalBetaRandomEntire.FiniteMatrix Approximation

noncomputable def positiveDiagonalSeries (w : OmegaPlus) (u : ℕ → ℝ) : ℝ :=
  positivePureResidualMass w + ∑' m, (particles w).val m * u m

theorem measurable_positiveDiagonalSeries (w : OmegaPlus) :
    Measurable (positiveDiagonalSeries w) := by
  unfold positiveDiagonalSeries
  exact measurable_const.add (StronglyMeasurable.tsum (fun m =>
    (measurable_const.mul (measurable_pi_apply m)).stronglyMeasurable)).measurable

private theorem gammaSequenceLaw_ae_summable (w : OmegaPlus) :
    ∀ᵐ u ∂gammaSequenceLaw, Summable (fun m => (particles w).val m * u m) := by
  have hEval (m : ℕ) : gammaSequenceLaw.map (fun u => u m) = gammaMeasure 1 1 := by
    have : IsProbabilityMeasure (gammaMeasure 1 1) :=
      isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
    exact Measure.infinitePi_map_eval _ m
  apply ae_summable_positiveWeights gammaSequenceLaw w (fun m u => u m) (fun m => measurable_pi_apply m)
  · rw [ae_all_iff]
    intro m
    have hp : ∀ᵐ y ∂gammaSequenceLaw.map (fun u => u m), 0 ≤ y := by
      rw [hEval]
      exact (gammaMeasure_ae_pos 1 1).mono (fun _ hy => hy.le)
    exact (ae_map_iff (measurable_pi_apply m).aemeasurable measurableSet_Ici).mp hp
  · intro m
    change (∫⁻ u, ENNReal.ofReal (u m) ∂gammaSequenceLaw) = _
    rw [← lintegral_map (f := ENNReal.ofReal) measurable_id.ennreal_ofReal (measurable_pi_apply m),
      hEval, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_id_gammaMeasure zero_lt_one zero_lt_one)
        ((gammaMeasure_ae_pos 1 1).mono fun _ hx => hx.le),
      integral_id_normalized_gammaMeasure zero_lt_one, ENNReal.ofReal_one]

private theorem diagonalInputLaw_map_positiveSequence :
    diagonalInputLaw.map (fun s => s.2.1) = gammaSequenceLaw := by
  unfold diagonalInputLaw
  change Measure.map (Prod.fst ∘ Prod.snd) _ = _
  rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
    one_smul, Measure.map_fst_prod, measure_univ, one_smul]

private theorem diagonalSeries_orbitalPositive_eq (w : OmegaPlus)
    (s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)))
    (hs : Summable (fun m => (particles w).val m * s.2.1 m)) :
    diagonalSeries (toParameters (orbitalPositive w)) s = positiveDiagonalSeries w s.2.1 := by
  simp only [diagonalSeries, toParameters_gamma1, toParameters_gamma2, toParameters_pos,
    toParameters_neg, orbitalPositive_gamma1, orbitalPositive_gamma2,
    orbitalPositive_alphaPlus, orbitalPositive_alphaMinus, Real.sqrt_zero, zero_mul, add_zero,
    centeredGammaSeries, Pi.zero_apply, tsum_zero, sub_zero, positiveDiagonalSeries,
    positivePureResidualMass]
  have hterm : (fun m => (particles w).val m * (s.2.1 m - 1)) =
      fun m => (particles w).val m * s.2.1 m - (particles w).val m := by
    funext m
    ring
  rw [hterm, tsum_eq_of_summable_unconditional ((hs).sub (summable_particles w)),
    hs.tsum_sub (summable_particles w)]
  unfold mass
  ring

/-- The explicit positive residual-mass series has the exact checked
theta-one scalar boundary law. -/
theorem gammaSequenceLaw_map_positiveDiagonalSeries (w : OmegaPlus) :
    gammaSequenceLaw.map (positiveDiagonalSeries w) =
      finiteDiagonalLaw thetaOne (orbitalPositive w) := by
  have hm : Measurable (fun s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => s.2.1) :=
    measurable_fst.comp measurable_snd
  have hpres : MeasurePreserving (fun s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => s.2.1)
      diagonalInputLaw gammaSequenceLaw := ⟨hm, diagonalInputLaw_map_positiveSequence⟩
  rw [← diagonalInputLaw_map_positiveSequence,
    Measure.map_map (measurable_positiveDiagonalSeries w) hm]
  calc
    _ = diagonalInputLaw.map (diagonalSeries (toParameters (orbitalPositive w))) := by
      apply Measure.map_congr
      filter_upwards [hpres.quasiMeasurePreserving.ae (gammaSequenceLaw_ae_summable w)] with s hs
      exact (diagonalSeries_orbitalPositive_eq w s hs).symm
    _ = _ := by
      rw [native_diagonalSeries_law, ofParameters_toParameters]
      rfl

private theorem positiveGaussianRowLaw_map_squares :
    (Measure.infinitePi (fun _ : ℕ => positiveStandardComplexGaussian)).map
      (fun v m => ‖v m‖ ^ 2) = gammaSequenceLaw := by
  have h := Measure.infinitePi_map_pi (fun _ : ℕ => positiveStandardComplexGaussian)
    (f := fun _ (z : ℂ) => ‖z‖ ^ 2) (fun _ => by fun_prop)
  exact h.trans (congrArg Measure.infinitePi (funext fun _ =>
    positiveStandardComplexGaussian_map_sq))

private theorem positivePureRankOneTerm_diagonal {ι : Type*} (w : OmegaPlus)
    (ξ : ℕ → ι → ℂ) (m : ℕ) (i : ι) :
    positivePureRankOneTerm w ξ m i i = ((particles w).val m * ‖ξ m i‖ ^ 2 : ℝ) := by
  have hz : ξ m i * star (ξ m i) = (‖ξ m i‖ ^ 2 : ℝ) := by
    change ξ m i * (starRingEnd ℂ) (ξ m i) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [positivePureRankOneTerm, hz, ← Complex.ofReal_mul]

theorem realDiagonal_positivePureFiniteMatrix (N : ℕ) (w : OmegaPlus)
    (ξ : ℕ → Fin N → ℂ) :
    realDiagonal (positivePureFiniteMatrix w ξ) =
      fun i => positiveDiagonalSeries w (fun m => ‖ξ m i‖ ^ 2) := by
  funext i
  change (((if i = i then (positivePureResidualMass w : ℂ) else 0) +
    ∑' m, positivePureRankOneTerm w ξ m i i) : ℂ).re = _
  simp_rw [ite_true, positivePureRankOneTerm_diagonal, ← Complex.ofReal_tsum]
  simp [positiveDiagonalSeries]

/-- The whole diagonal vector has the product of the scalar boundary laws. -/
theorem positivePureFiniteMatrixLaw_map_diagonal (N : ℕ) (w : OmegaPlus) :
    (positivePureFiniteMatrixLaw N w).map realDiagonal =
      Measure.pi (fun _ : Fin N => finiteDiagonalLaw thetaOne (orbitalPositive w)) := by
  rw [positivePureFiniteMatrixLaw,
    Measure.map_map (measurable_realDiagonal N) (measurable_positivePureFiniteMatrix N w)]
  let F : (ℕ → ℂ) → ℝ := positiveDiagonalSeries w ∘ (fun v m => ‖v m‖ ^ 2)
  have hF : Measurable F := (measurable_positiveDiagonalSeries w).comp <|
    Measurable.of_eval fun m => (measurable_pi_apply m).norm.pow_const 2
  have hT : Measurable (fun (ξ : ℕ → Fin N → ℂ) (i : Fin N) m => ξ m i) :=
    Measurable.of_eval fun i => Measurable.of_eval fun m => measurable_positiveGaussianEntry m i
  have hFF : Measurable (fun (ξ : Fin N → ℕ → ℂ) i => F (ξ i)) :=
    Measurable.of_eval fun i => hF.comp (measurable_pi_apply i)
  have he : realDiagonal ∘ positivePureFiniteMatrix (N := N) w =
      (fun (ξ : Fin N → ℕ → ℂ) i => F (ξ i)) ∘
        (fun (ξ : ℕ → Fin N → ℂ) (i : Fin N) m => ξ m i) := by
    funext ξ
    exact realDiagonal_positivePureFiniteMatrix N w ξ
  rw [he, ← Measure.map_map hFF hT, positiveGaussianArrayLaw_map_transpose,
    Measure.infinitePi_map_pi _ (fun _ => hF)]
  have h₁ : (Measure.infinitePi (fun _ : ℕ => positiveStandardComplexGaussian)).map F =
      finiteDiagonalLaw thetaOne (orbitalPositive w) := by
    rw [show F = positiveDiagonalSeries w ∘ (fun v m => ‖v m‖ ^ 2) from rfl,
      ← Measure.map_map (measurable_positiveDiagonalSeries w)
        (Measurable.of_eval fun m => (measurable_pi_apply m).norm.pow_const 2),
      positiveGaussianRowLaw_map_squares, gammaSequenceLaw_map_positiveDiagonalSeries]
  simp_rw [h₁]
  exact Measure.infinitePi_eq_pi _

end ISDE
