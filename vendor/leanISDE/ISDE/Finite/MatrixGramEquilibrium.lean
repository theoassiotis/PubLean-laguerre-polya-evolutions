import ISDE.Finite.FiniteMatrixEigenvalueSemigroup
import ISDE.Finite.MatrixInverseLaguerreDecay
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! The finite equilibrium limit represented by the normalized half-Gram
integral in arXiv:2408.00717v2, using (87) and (88)–(90). -/

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexOrder NNReal Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {η : ℝ}

/-- The comparison at the original horizon, with immigration at the
scale of (88) and an initial-state congruence. -/
noncomputable def MatrixMultiplicativeHalfSolution.halfGramAffineAt
    (Q : MatrixMultiplicativeHalfSolution D (-((η + (N : ℝ)) / 4)))
    (H : Hermitian N) (T : ℝ≥0) (w : Ω) : ComplexMatrix N :=
  Q.forward T w * (H : ComplexMatrix N) * (Q.forward T w)ᴴ +
    (1 / 2 : ℝ) • ∫ r in Ioc (0 : ℝ) (T : ℝ),
      Q.forward r.toNNReal w * (Q.forward r.toNNReal w)ᴴ

/-- The normalized infinite Gram integral on the physical clock. -/
noncomputable def MatrixMultiplicativeHalfSolution.halfGramInfinite
    (Q : MatrixMultiplicativeHalfSolution D (-((η + (N : ℝ)) / 4)))
    (w : Ω) : ComplexMatrix N :=
  (1 / 2 : ℝ) • ∫ r in Ici (0 : ℝ), Q.forward r.toNNReal w * (Q.forward r.toNNReal w)ᴴ

private noncomputable def halfGramAffineOfPrefix (H : Hermitian N) (T : ℝ≥0)
    (p : Iic T → ComplexMatrix N) : ComplexMatrix N :=
  let endpoint : Iic T := ⟨T, by change T ≤ T; exact le_rfl⟩
  p endpoint * (H : ComplexMatrix N) * (p endpoint)ᴴ + halfGramOfPrefix T p

private theorem measurable_halfGramAffineOfPrefix (H : Hermitian N) (T : ℝ≥0) :
    Measurable (halfGramAffineOfPrefix H T) := by
  let endpoint : Iic T := ⟨T, by change T ≤ T; exact le_rfl⟩
  have he : Measurable (fun p : Iic T → ComplexMatrix N => p endpoint) :=
    measurable_pi_apply endpoint
  exact ((he.mul measurable_const).mul (continuous_id.matrix_conjTranspose.measurable.comp he)).add
    (measurable_halfGramOfPrefix T)

/-- Applying the fixed-prefix reversal to the endpoint and the Gram
integral together identifies the terminal affine law from (87). -/
theorem matrixSDESolution_identDistrib_halfGramAffineAt {H : Hermitian N}
    (X : MatrixSDESolution D η H)
    (Q : MatrixMultiplicativeHalfSolution D (-((η + (N : ℝ)) / 4)))
    (hD : iIndepFun (fun a w t => D.B a t w) P) (T : ℝ≥0) :
    IdentDistrib (fun w => (X.matrix T w : ComplexMatrix N)) (Q.halfGramAffineAt H T) P P := by
  obtain ⟨S⟩ := exists_matrixMultiplicativeSolution D (-1 / 2) ((η + (N : ℝ)) / 4)
  have hp := halfNormalizedMultiplicative_prefix_identDistrib _ S Q hD T
  have h := hp.comp (measurable_halfGramAffineOfPrefix H T)
  have hLeft : halfGramAffineOfPrefix H T ∘ (fun w (u : Iic T) =>
      (S.forward T w)⁻¹ * S.forward (T - u.val) w) =ᵐ[P] fun w => (X.matrix T w : ComplexMatrix N) := by
    filter_upwards [matrixSDESolution_eq_affineRepresentation X S, S.forward_continuous,
      S.inverse_eq_inv, S.initial] with w hX hc hu h0
    let R (t : ℝ≥0) := (S.forward T w)⁻¹ * S.forward (T - t) w
    have hRc : Continuous R := continuous_const.matrix_mul
      (hc.comp (continuous_const.sub continuous_id))
    have hRu (t : ℝ≥0) : IsUnit (R t) :=
      (Matrix.isUnit_nonsing_inv_iff.mpr (hu T).1).mul (hu (T - t)).1
    have hRT : R T = (S.forward T w)⁻¹ := by
      change (S.forward T w)⁻¹ * S.forward (T - T) w = _
      rw [tsub_self, show S.forward 0 w = 1 from h0 true, mul_one]
    change halfGramAffineOfPrefix H T (fun u : Iic T => R u.val) = _
    unfold halfGramAffineOfPrefix
    dsimp only
    rw [halfGramOfPrefix_eq T R hRc hRu, hRT, hX T,
      matrixAffineRepresentation_eq_reversedGram _ _ _ _ _ hc]
    rfl
  have hRight : halfGramAffineOfPrefix H T ∘ (fun w (u : Iic T) => Q.forward u.val w) =ᵐ[P]
      Q.halfGramAffineAt H T := by
    filter_upwards [Q.forward_continuous, Q.inverse_eq_inv] with w hc hu
    change halfGramAffineOfPrefix H T (fun u : Iic T => Q.forward u.val w) = Q.halfGramAffineAt H T w
    unfold halfGramAffineOfPrefix MatrixMultiplicativeHalfSolution.halfGramAffineAt
    rw [halfGramOfPrefix_eq T (fun t => Q.forward t w) hc (fun t => (hu t).1)]
  exact (IdentDistrib.of_ae_eq h.aemeasurable_fst hLeft).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd hRight))

private theorem tendsto_zero_of_eventual_exponential_bounds {p : ℝ≥0 → ComplexMatrix N}
    {c : ℝ} (hC : 0 < c)
    (h : ∀ᶠ t : ℝ≥0 in atTop, ‖p t‖ ≤ Real.exp (-c * (t : ℝ))) :
    Tendsto p atTop (𝓝 0) := by
  have hTop : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hExp := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hC)).mpr hTop)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h hExp)

/-- The initial congruence vanishes and the finite Gram integral converges,
for the same actual comparison process at every horizon. -/
theorem MatrixMultiplicativeHalfSolution.ae_halfGramAffineAt_tendsto
    (Q : MatrixMultiplicativeHalfSolution D (-((η + (N : ℝ)) / 4)))
    (hD : iIndepFun (fun a w t => D.B a t w) P) (hN : 0 < N) (hη : -1 < η)
    (H : Hermitian N) :
    ∀ᵐ w ∂P, Tendsto (fun T : ℝ≥0 => Q.halfGramAffineAt H T w) atTop (𝓝 (Q.halfGramInfinite w)) := by
  filter_upwards [Q.ae_eventual_exponential_decay hD hN hη, Q.ae_halfGram_converges hD hN hη]
    with w hDecay hGram
  obtain ⟨c, hc, h⟩ := hDecay
  have hQ : Tendsto (fun t => Q.forward t w) atTop (𝓝 (0 : ComplexMatrix N)) :=
    tendsto_zero_of_eventual_exponential_bounds hc h
  have hAdj : Tendsto (fun t => (Q.forward t w)ᴴ) atTop (𝓝 (0 : ComplexMatrix N)) := by
    have hcont : Continuous (fun A : ComplexMatrix N => Aᴴ) := continuous_id.matrix_conjTranspose
    have h := (hcont.tendsto 0).comp hQ
    change Tendsto (fun t => (Q.forward t w)ᴴ) atTop (𝓝 ((0 : ComplexMatrix N)ᴴ)) at h
    rwa [Matrix.conjTranspose_zero] at h
  have hF : Tendsto (fun t => Q.forward t w * (H : ComplexMatrix N) * (Q.forward t w)ᴴ)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (hQ.mul (tendsto_const_nhds (x := (H : ComplexMatrix N)))).mul hAdj
  simpa only [zero_add, MatrixMultiplicativeHalfSolution.halfGramInfinite,
    MatrixMultiplicativeHalfSolution.halfGramAffineAt] using hF.add hGram.2

theorem MatrixMultiplicativeHalfSolution.ae_halfGramAffineAt_posSemidef
    (Q : MatrixMultiplicativeHalfSolution D (-((η + (N : ℝ)) / 4)))
    (H : PositiveHermitian N) : ∀ᵐ w ∂P, ∀ T, (Q.halfGramAffineAt H.val T w).PosSemidef := by
  filter_upwards [Q.forward_continuous, Q.inverse_eq_inv] with w hc hu T
  have hJ := (matrixParametersAt T (fun t => Q.forward t w)).2.property
  change (((matrixParametersAt T (fun t => Q.forward t w)).2).val : ComplexMatrix N).PosSemidef at hJ
  rw [matrixParametersAt_offset_eq_integral _ hc (fun t => (hu t).1) T] at hJ
  exact (H.property.mul_mul_conjTranspose_same (Q.forward T w)).add hJ

theorem MatrixMultiplicativeHalfSolution.aemeasurable_halfGramAffineAt
    (Q : MatrixMultiplicativeHalfSolution D (-((η + (N : ℝ)) / 4)))
    (hD : iIndepFun (fun a w t => D.B a t w) P) (H : Hermitian N) (T : ℝ≥0) :
    AEMeasurable (Q.halfGramAffineAt H T) P := by
  obtain ⟨X⟩ := exists_matrixSDESolution D η H
  exact (matrixSDESolution_identDistrib_halfGramAffineAt X Q hD T).aemeasurable_snd

theorem MatrixMultiplicativeHalfSolution.ae_halfGramInfinite_posSemidef
    (Q : MatrixMultiplicativeHalfSolution D (-((η + (N : ℝ)) / 4)))
    (hD : iIndepFun (fun a w t => D.B a t w) P) (hN : 0 < N) (hη : -1 < η) :
    ∀ᵐ w ∂P, (Q.halfGramInfinite w).PosSemidef := by
  let H := zeroPositiveHermitian N
  filter_upwards [Q.ae_halfGramAffineAt_tendsto hD hN hη H.val, Q.ae_halfGramAffineAt_posSemidef H]
    with w hconv hpos
  exact Matrix.posSemidef_is_closed.mem_of_tendsto hconv (Eventually.of_forall hpos)

theorem MatrixMultiplicativeHalfSolution.aemeasurable_halfGramInfinite
    (Q : MatrixMultiplicativeHalfSolution D (-((η + (N : ℝ)) / 4)))
    (hD : iIndepFun (fun a w t => D.B a t w) P) (hN : 0 < N) (hη : -1 < η) :
    AEMeasurable Q.halfGramInfinite P :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (Q.aemeasurable_halfGramAffineAt hD 0) (Q.ae_halfGramAffineAt_tendsto hD hN hη 0)

/-- The law of the normalized half-Gram integral, supported on the closed cone. -/
noncomputable def MatrixMultiplicativeHalfSolution.halfGramInfiniteLaw
    (Q : MatrixMultiplicativeHalfSolution D (-((η + (N : ℝ)) / 4)))
    (hD : iIndepFun (fun a w t => D.B a t w) P) (hN : 0 < N) (hη : -1 < η) :
    ProbabilityMeasure (PositiveHermitian N) := by
  let Z := matrixToPositiveHermitian ∘ Q.halfGramInfinite
  have hZ : AEMeasurable Z P := measurable_matrixToPositiveHermitian.comp_aemeasurable
    (Q.aemeasurable_halfGramInfinite hD hN hη)
  exact ⟨P.map Z, (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance⟩

/-- The comparison laws converge on the closed cone itself. Their limit is
independent of the deterministic initial matrix. -/
theorem MatrixMultiplicativeHalfSolution.halfGramAffineAt_tendstoInDistribution
    (Q : MatrixMultiplicativeHalfSolution D (-((η + (N : ℝ)) / 4)))
    (hD : iIndepFun (fun a w t => D.B a t w) P) (hN : 0 < N) (hη : -1 < η)
    (H : PositiveHermitian N) :
    TendstoInDistribution (fun T => matrixToPositiveHermitian ∘ Q.halfGramAffineAt H.val T) atTop
      (matrixToPositiveHermitian ∘ Q.halfGramInfinite) (fun _ => P) P := by
  apply tendstoInDistribution_of_ae_tendsto
  · exact fun T => measurable_matrixToPositiveHermitian.comp_aemeasurable
      (Q.aemeasurable_halfGramAffineAt hD H.val T)
  · exact measurable_matrixToPositiveHermitian.comp_aemeasurable (Q.aemeasurable_halfGramInfinite hD hN hη)
  filter_upwards [Q.ae_halfGramAffineAt_posSemidef H, Q.ae_halfGramInfinite_posSemidef hD hN hη,
    Q.ae_halfGramAffineAt_tendsto hD hN hη H.val] with w hT hInf hlim
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  simpa only [Function.comp_apply, matrixToPositiveHermitian_coe (hT _),
    matrixToPositiveHermitian_coe hInf] using hlim

/-- The actual matrix kernel agrees with the cone-valued comparison law. -/
theorem matrixMarkovSemigroup_eq_halfGramAffineAt (η : ℝ) (H : PositiveHermitian N)
    (Q : MatrixMultiplicativeHalfSolution (matrixNaturalBrownianBasis N) (-((η + (N : ℝ)) / 4)))
    (T : ℝ≥0) :
    (matrixMarkovSemigroup η N).kernel T H =
      (faithfulBrownianMeasure (Fintype.card (MatrixDriver N))).map
        (matrixToPositiveHermitian ∘ Q.halfGramAffineAt H.val T) := by
  let D := matrixNaturalBrownianBasis N
  let μ := faithfulBrownianMeasure (Fintype.card (MatrixDriver N))
  let v₁ : PositiveHermitian N → Hermitian N := Subtype.val
  let v₂ : Hermitian N → ComplexMatrix N := Subtype.val
  have hv₁ : MeasurableEmbedding v₁ :=
    (isClosed_positiveHermitian (N := N)).isClosedEmbedding_subtypeVal.measurableEmbedding
  have hv₂ : MeasurableEmbedding v₂ :=
    MeasurableEmbedding.subtype_coe (isClosed_eq continuous_star continuous_id).measurableSet
  obtain ⟨X⟩ := exists_matrixSDESolution D η H.val
  have hX : Measurable (X.matrix T) :=
    ((matrixCoordinates N).symm.continuous.comp_stronglyMeasurable
      ((X.adapted T).mono (D.filtration.le T))).measurable
  have hLaw := matrixSDESolution_identDistrib_halfGramAffineAt X Q
    (faithfulFilteredBrownianBasis_independent_paths _) T
  have hQm := measurable_matrixToPositiveHermitian.comp_aemeasurable hLaw.aemeasurable_snd
  apply (hv₂.comp hv₁).map_injective
  rw [← Measure.map_map hv₂.measurable hv₁.measurable,
    matrixMarkovSemigroup_eq_terminal η H X T, Measure.map_map hv₂.measurable hX,
    AEMeasurable.map_map_of_aemeasurable (hv₂.comp hv₁).measurable.aemeasurable hQm]
  refine hLaw.map_eq.trans (Measure.map_congr ?_)
  filter_upwards [Q.ae_halfGramAffineAt_posSemidef H] with w hw
  exact (matrixToPositiveHermitian_coe (hw T)).symm

/-- The inverse multiplicative comparison process at the normalization of (88). -/
noncomputable def matrixCanonicalHalfMultiplicative (η : ℝ) (N : ℕ) :
    MatrixMultiplicativeHalfSolution (matrixNaturalBrownianBasis N) (-((η + (N : ℝ)) / 4)) :=
  Classical.choice (exists_matrixMultiplicativeHalfSolution _ _)

/-- The canonical finite matrix equilibrium represented by the normalized half Gram law. -/
noncomputable def matrixHalfGramEquilibrium (η : ℝ) (N : ℕ) (hN : 0 < N) (hη : -1 < η) :
    ProbabilityMeasure (PositiveHermitian N) :=
  (matrixCanonicalHalfMultiplicative η N).halfGramInfiniteLaw
    (faithfulFilteredBrownianBasis_independent_paths _) hN hη

/-- From every deterministic nonnegative Hermitian start, the actual
matrix semigroup converges weakly to the half Gram law. -/
theorem matrixMarkovSemigroup_tendsto_halfGramEquilibrium (η : ℝ) (hN : 0 < N) (hη : -1 < η)
    (H : PositiveHermitian N) :
    Tendsto (fun t : ℝ≥0 =>
      letI := (matrixMarkovSemigroup η N).markov t
      ((matrixMarkovSemigroup η N).kernel t H).toProbabilityMeasure)
      atTop (𝓝 (matrixHalfGramEquilibrium η N hN hη)) := by
  let Q := matrixCanonicalHalfMultiplicative η N
  have h := (Q.halfGramAffineAt_tendstoInDistribution
    (faithfulFilteredBrownianBasis_independent_paths _) hN hη H).tendsto
  refine h.congr fun t => ProbabilityMeasure.toMeasure_injective ?_
  exact (matrixMarkovSemigroup_eq_halfGramAffineAt η H Q t).symm

noncomputable def finiteMatrixHalfGramEquilibrium (η : ℝ) (N : ℕ) (hN : 0 < N) (hη : -1 < η) :
    ProbabilityMeasure (WFin N) :=
  (matrixHalfGramEquilibrium η N hN hη).map positiveHermitianEigenvalues

/-- Weak convergence of the finite spectral law from every closed row. -/
theorem finiteMatrixEigenvalueSemigroup_tendsto_halfGramEquilibrium (η : ℝ)
    (hN : 0 < N) (hη : -1 < η) (x : WFin N) :
    Tendsto (fun t : ℝ≥0 =>
      letI := (finiteMatrixEigenvalueSemigroup η N).markov t
      ((finiteMatrixEigenvalueSemigroup η N).kernel t x).toProbabilityMeasure)
      atTop (𝓝 (finiteMatrixHalfGramEquilibrium η N hN hη)) := by
  let H := positiveHermitianDiagonal x
  have h := (ProbabilityMeasure.continuous_map continuous_positiveHermitianEigenvalues).tendsto
    (matrixHalfGramEquilibrium η N hN hη) |>.comp
    (matrixMarkovSemigroup_tendsto_halfGramEquilibrium η hN hη H)
  refine h.congr fun t => ProbabilityMeasure.toMeasure_injective ?_
  exact (spectralMatrixKernel_apply ((matrixMarkovSemigroup η N).kernel t) x).symm

end ISDE.Finite
