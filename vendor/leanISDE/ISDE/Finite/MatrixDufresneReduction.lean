import ISDE.Finite.MatrixGramEquilibrium
import CauchyMoments.WeylIntegration
import OV.InverseLaguerreNormalization
import OV.InverseLaguerreRawTransport
import OV.RootCoefficientJacobian

/-!
# Conditional Dufresne identification for Proposition 3.14

Rider and Valkó, *Matrix Dufresne identities*, Corollary 10 and (29), with
complex Brownian normalization (43), give the input below at `β = 2`.
The native drift is `μ = (η + N) / 2`, so `2 * μ > N - 1` is exactly
`-1 < η`. The receiving law is the canonical half-Gram equilibrium
at the time and diffusion normalization of (108). The density transport
itself uses the checked complex Hermitian Weyl integration formula.
The native inverse-Laguerre row with exponential scale two is transported
by half-dilation to the source's literal scale-one row separately.
-/

open CauchyMoments MeasureTheory Set
open scoped BigOperators ComplexOrder ENNReal

namespace ISDE

open ISDE.Finite

/-- The factor-one inverse-Laguerre one-body product in v2 (105). -/
noncomputable def sourceInverseLaguerreBody {N : ℕ} (η : ℝ) (x : Fin N → ℝ) : ℝ≥0∞ :=
  if ∀ i, 0 < x i then
    ENNReal.ofReal (∏ i, x i ^ (-η - 2 * (N : ℝ)) * Real.exp (-1 / x i))
  else 0

private theorem measurable_sourceInverseLaguerreBody {N : ℕ} (η : ℝ) :
    Measurable (sourceInverseLaguerreBody (N := N) η) := by
  have hp : MeasurableSet {x : Fin N → ℝ | ∀ i, 0 < x i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  exact Measurable.ite hp
    (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => by fun_prop))
    measurable_const

private noncomputable def sourceInverseLaguerreRawWeight {N : ℕ} (η : ℝ)
    (x : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (eigenvalueVandermonde x ^ 2) * sourceInverseLaguerreBody η x

/-- Unnormalised decreasing eigenvalue density in (105), as an ambient
row measure supported on the strict positive chamber. -/
noncomputable def sourceInverseLaguerreRaw (η : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  ((volume : Measure (Fin N → ℝ)).restrict {x | StrictAnti x}).withDensity
    (sourceInverseLaguerreRawWeight η)

private theorem measurable_sourceInverseLaguerreRawWeight {N : ℕ} (η : ℝ) :
    Measurable (sourceInverseLaguerreRawWeight (N := N) η) := by
  unfold sourceInverseLaguerreRawWeight
  apply Measurable.mul _ (measurable_sourceInverseLaguerreBody η)
  apply ENNReal.measurable_ofReal.comp
  unfold eigenvalueVandermonde
  fun_prop

/-- The matrix density on the positive definite cone, in spectral form.
For eigenvalues `x_i > 0`, the product is
`det(H)^(-η-2N) * exp(-trace(H⁻¹))`. -/
noncomputable def sourceInverseLaguerreMatrixWeight {N : ℕ} (η : ℝ) (H : Hermitian N) : ℝ≥0∞ :=
  sourceInverseLaguerreBody η (orderedHermitianEigenvalues H)

/-- The matrix weight is the literal determinant/trace expression of the
inverse complex Wishart density on the positive definite cone. -/
theorem sourceInverseLaguerreMatrixWeight_eq_det_trace {N : ℕ} (η : ℝ) (H : Hermitian N)
    (hH : (H : ComplexMatrix N).PosDef) :
    sourceInverseLaguerreMatrixWeight η H =
      ENNReal.ofReal ((H.val.det.re) ^ (-η - 2 * (N : ℝ)) *
        Real.exp (-H.val⁻¹.trace.re)) := by
  let x := orderedHermitianEigenvalues H
  have hx : ∀ i, 0 < x i := (posDef_iff_orderedHermitianEigenvalues_pos H).mp hH
  obtain ⟨U, hU⟩ := exists_unitary_conjugate_orderedDiagonal H
  let V : ComplexMatrix N := U
  let D : ComplexMatrix N := Matrix.diagonal (fun i => (x i : ℂ))
  have hUV : V * H.val * star V = D := congrArg Subtype.val hU
  have hV : V * star V = 1 := Unitary.coe_mul_star_self U
  have hV' : star V * V = 1 := Unitary.coe_star_mul_self U
  have hd : V.det * (star V).det = 1 := by rw [← Matrix.det_mul, hV, Matrix.det_one]
  have hdet : H.val.det.re = ∏ i, x i := by
    have hdet := congrArg Matrix.det hUV
    rw [Matrix.det_mul, Matrix.det_mul] at hdet
    have he : D.det = H.val.det := by rw [← hdet, mul_right_comm, hd, one_mul]
    rw [← he, show D = Matrix.diagonal (fun i => (x i : ℂ)) from rfl,
      Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hdet_unit : IsUnit H.val.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hInv : D⁻¹ = V * H.val⁻¹ * star V := by
    apply Matrix.inv_eq_left_inv
    calc
      _ = V * (H.val⁻¹ * (star V * V) * H.val) * star V := by rw [← hUV]; noncomm_ring
      _ = 1 := by rw [hV', mul_one, Matrix.nonsing_inv_mul _ hdet_unit, mul_one, hV]
  have htrace : H.val⁻¹.trace.re = ∑ i, (x i)⁻¹ := by
    have htrace : D⁻¹.trace = H.val⁻¹.trace := by
      rw [hInv, Matrix.trace_mul_cycle, hV', one_mul]
    have hDInv : D⁻¹ = Matrix.diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ)) := by
      apply Matrix.inv_eq_left_inv
      rw [show D = Matrix.diagonal (fun i => (x i : ℂ)) from rfl,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hx i).ne', Complex.ofReal_one]
    rw [← htrace, hDInv, Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [sourceInverseLaguerreMatrixWeight, sourceInverseLaguerreBody, ite_eq_left hx, hdet, htrace]
  rw [Finset.prod_mul_distrib, Real.finsetProd_rpow Finset.univ x
    (fun i _ => (hx i).le), ← Real.exp_sum]
  simp only [neg_div, one_div, Finset.sum_neg_distrib]
  rfl

/-- The weight vanishes outside the positive definite cone. -/
theorem sourceInverseLaguerreMatrixWeight_eq_zero {N : ℕ} (η : ℝ) (H : Hermitian N)
    (hH : ¬ (H : ComplexMatrix N).PosDef) : sourceInverseLaguerreMatrixWeight η H = 0 := by
  rw [sourceInverseLaguerreMatrixWeight, sourceInverseLaguerreBody,
    ite_eq_right (mt (posDef_iff_orderedHermitianEigenvalues_pos H).mpr hH)]

/-- The exact external complex matrix Dufresne input for (108).
It is asserted conditionally at each admissible parameter and rank. -/
def ComplexDufresneInverseLaguerreAt (η : ℝ) (N : ℕ) (hN : 0 < N) (hη : -1 < η) : Prop :=
  ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
    (matrixHalfGramEquilibrium η N hN hη).toMeasure.map Subtype.val =
      c • (hermitianEntryMeasure N).withDensity (sourceInverseLaguerreMatrixWeight η)

private theorem orderedHermitianEigenvalues_diagonal_reversal {N : ℕ} (x : Fin N → ℝ)
    (hx : StrictMono x) :
    orderedHermitianEigenvalues (hermitianDiagonal x) = x ∘ Fin.revPerm := by
  have hclass : HermitianClassFunction (@orderedHermitianEigenvalues N) :=
    orderedHermitianEigenvalues_conjugate
  rw [← hclass.diagonal_permutation x Fin.revPerm]
  apply orderedHermitianEigenvalues_diagonal
  intro i j hij
  exact hx.monotone (Fin.rev_le_rev.mpr hij)

private theorem preimage_ascendingChamber_reversal (N : ℕ) :
    tuplePermutation (Fin.revPerm : Equiv.Perm (Fin N)) ⁻¹' ascendingChamber N =
      {x : Fin N → ℝ | StrictAnti x} := by
  ext x
  rw [mem_preimage, tuplePermutation_apply]
  change StrictMono (x ∘ Fin.revPerm) ↔ StrictAnti x
  constructor
  · intro h i j hij
    simpa only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev] using
      h (Fin.rev_lt_rev.mpr hij)
  · intro h i j hij
    exact h (Fin.rev_lt_rev.mpr hij)

private theorem lintegral_reverse_ascendingChamber {N : ℕ}
    (F : (Fin N → ℝ) → ℝ≥0∞) :
    (∫⁻ x in ascendingChamber N, F (x ∘ Fin.revPerm)) =
      ∫⁻ x in {x : Fin N → ℝ | StrictAnti x}, F x := by
  let R := tuplePermutation (Fin.revPerm : Equiv.Perm (Fin N))
  have hr (x : Fin N → ℝ) : R (R x) = x := by
    dsimp [R]
    rw [tuplePermutation_apply, tuplePermutation_apply]
    funext i
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev]
  calc
    _ = ∫⁻ x in ascendingChamber N, F (R x) := by
      simp only [R, tuplePermutation_apply]
    _ = ∫⁻ x in R ⁻¹' ascendingChamber N, F (R (R x)) := by
      symm
      exact (measurePreserving_tuplePermutation Fin.revPerm).setLIntegral_comp_preimage_emb
        R.measurableEmbedding (fun x => F (R x)) (ascendingChamber N)
    _ = _ := by simp only [hr, R, preimage_ascendingChamber_reversal]

/-- Complex Weyl integration sends the matrix weight to the decreasing
row weight with the exact ordered angular constant. -/
theorem map_sourceInverseLaguerreMatrixWeight (η : ℝ) (N : ℕ) :
    ((hermitianEntryMeasure N).withDensity (sourceInverseLaguerreMatrixWeight η)).map
        orderedHermitianEigenvalues =
      ENNReal.ofReal (cauchyOrderedAngularConstant N) • sourceInverseLaguerreRaw η N := by
  ext s hs
  have he : Measurable (@orderedHermitianEigenvalues N) :=
    continuous_orderedHermitianEigenvalues.measurable
  have hw : Measurable (sourceInverseLaguerreMatrixWeight (N := N) η) :=
    (measurable_sourceInverseLaguerreBody η).comp he
  have hi : Measurable (s.indicator (fun _ : Fin N → ℝ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hs
  let F (x : Fin N → ℝ) :=
    ENNReal.ofReal ((eigenvalueVandermonde x) ^ 2) *
      (sourceInverseLaguerreBody η x * s.indicator (fun _ => (1 : ℝ≥0∞)) x)
  let G (H : Hermitian N) :=
    sourceInverseLaguerreMatrixWeight η H *
      s.indicator (fun _ => (1 : ℝ≥0∞)) (orderedHermitianEigenvalues H)
  have hG : Measurable G := hw.mul (hi.comp he)
  have hclass : HermitianClassFunction G := by
    intro U H
    simp only [G, sourceInverseLaguerreMatrixWeight, orderedHermitianEigenvalues_conjugate]
  calc
    _ = ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) (orderedHermitianEigenvalues x)
          ∂(hermitianEntryMeasure N).withDensity (sourceInverseLaguerreMatrixWeight η) := by
      rw [← lintegral_map hi he, lintegral_indicator hs, setLIntegral_one]
    _ = ∫⁻ H, G H ∂hermitianEntryMeasure N := by
      exact lintegral_withDensity_eq_lintegral_mul _ hw (hi.comp he)
    _ = ENNReal.ofReal (cauchyOrderedAngularConstant N) *
          ∫⁻ x in ascendingChamber N,
            ENNReal.ofReal ((eigenvalueVandermonde x) ^ 2) * G (hermitianDiagonal x) :=
      lintegral_hermitianEntryMeasure_eq_ordered_spectral N G hG hclass
    _ = ENNReal.ofReal (cauchyOrderedAngularConstant N) *
          ∫⁻ x in ascendingChamber N, F (x ∘ Fin.revPerm) := by
      congr 1
      apply setLIntegral_congr_fun (measurableSet_ascendingChamber N)
      intro x hx
      dsimp only
      rw [show eigenvalueVandermonde x ^ 2 = eigenvalueVandermonde (x ∘ Fin.revPerm) ^ 2
        from (eigenvalueVandermonde_sq_comp_perm x Fin.revPerm).symm]
      simp only [G, F, sourceInverseLaguerreMatrixWeight,
        orderedHermitianEigenvalues_diagonal_reversal x hx]
    _ = _ := by
      rw [lintegral_reverse_ascendingChamber, Measure.smul_apply, smul_eq_mul]
      congr 1
      rw [← setLIntegral_one, ← lintegral_indicator hs, sourceInverseLaguerreRaw,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_sourceInverseLaguerreRawWeight η) hi]
      exact lintegral_congr fun x => (mul_assoc _ _ _).symm

/-- Conditional on the external complex matrix identity, the spectral
equilibrium from (108) has the literal decreasing density (105). -/
theorem finiteMatrixHalfGramEquilibrium_eq_sourceInverseLaguerreRaw
    {η : ℝ} {N : ℕ} {hN : 0 < N} {hη : -1 < η}
    (hD : ComplexDufresneInverseLaguerreAt η N hN hη) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      (finiteMatrixHalfGramEquilibrium η N hN hη).toMeasure.map Subtype.val =
        c • sourceInverseLaguerreRaw η N := by
  obtain ⟨c, hc, hc', h⟩ := hD
  let d := ENNReal.ofReal (cauchyOrderedAngularConstant N)
  refine ⟨c * d, mul_ne_zero hc (ENNReal.ofReal_ne_zero_iff.mpr
    (cauchyOrderedAngularConstant_pos N)), ENNReal.mul_ne_top hc' ENNReal.ofReal_ne_top, ?_⟩
  rw [finiteMatrixHalfGramEquilibrium, ProbabilityMeasure.toMeasure_map, Measure.map_map
    measurable_subtype_coe continuous_positiveHermitianEigenvalues.measurable]
  change ((matrixHalfGramEquilibrium η N hN hη).toMeasure.map
    (orderedHermitianEigenvalues ∘ Subtype.val)) = _
  rw [← Measure.map_map continuous_orderedHermitianEigenvalues.measurable measurable_subtype_coe,
    h, Measure.map_smul, map_sourceInverseLaguerreMatrixWeight, smul_smul]
  exact continuous_orderedHermitianEigenvalues.measurable.aemeasurable

private theorem eq_normalized_of_smul {A : Type*} [MeasurableSpace A]
    {μ raw : Measure A} {c : ℝ≥0∞} (hc : c ≠ 0) (hμ : μ univ = 1) (h : μ = c • raw) :
    raw univ ≠ 0 ∧ raw univ ≠ ∞ ∧ μ = (raw univ)⁻¹ • raw := by
  have hm : c * raw univ = 1 := by
    rwa [h, Measure.smul_apply, smul_eq_mul] at hμ
  have hm0 : raw univ ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hm
    exact zero_ne_one hm
  have hmt : raw univ ≠ ∞ := by
    intro hz
    rw [hz, ENNReal.mul_top hc] at hm
    exact ENNReal.top_ne_one hm
  have hc_eq : c = (raw univ)⁻¹ := by
    calc
      c = c * (raw univ * (raw univ)⁻¹) := by rw [ENNReal.mul_inv_cancel hm0 hmt, mul_one]
      _ = (raw univ)⁻¹ := by rw [← mul_assoc, hm, one_mul]
  exact ⟨hm0, hmt, hc_eq ▸ h⟩

/-- The probability normalization is forced by the checked spectral
transport and the fact that the actual finite half-Gram law has mass one. -/
theorem finiteMatrixHalfGramEquilibrium_eq_normalized_sourceInverseLaguerre
    {η : ℝ} {N : ℕ} {hN : 0 < N} {hη : -1 < η}
    (hD : ComplexDufresneInverseLaguerreAt η N hN hη) :
    let raw := sourceInverseLaguerreRaw η N
    raw univ ≠ 0 ∧ raw univ ≠ ∞ ∧
      (finiteMatrixHalfGramEquilibrium η N hN hη).toMeasure.map Subtype.val =
        (raw univ)⁻¹ • raw := by
  dsimp only
  obtain ⟨c, hc, -, h⟩ := finiteMatrixHalfGramEquilibrium_eq_sourceInverseLaguerreRaw hD
  apply eq_normalized_of_smul hc _ h
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private theorem nativeVandermondePower_two {N : ℕ} (x : Fin N → ℝ) :
    OV.Ensembles.vandermondePower 2 x = eigenvalueVandermonde x ^ 2 := by
  unfold OV.Ensembles.vandermondePower
  simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [Finset.prod_pow, ← OV.Orbital.abs_det_vandermonde, sq_abs, Matrix.det_vandermonde]
  rfl

private theorem nativeVandermondePower_two_double {N : ℕ} (x : Fin N → ℝ) :
    OV.Ensembles.vandermondePower 2 ((2 : ℝ) • x) =
      (4 : ℝ) ^ (OV.Ensembles.indexPairs N).card * eigenvalueVandermonde x ^ 2 := by
  rw [← nativeVandermondePower_two]
  unfold OV.Ensembles.vandermondePower
  have hs (p : Fin N × Fin N) :
      |((2 : ℝ) • x) p.1 - ((2 : ℝ) • x) p.2| ^ (2 : ℝ) =
        4 * |x p.1 - x p.2| ^ (2 : ℝ) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
    norm_cast
    ring
  simp_rw [hs]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

private noncomputable def nativeInverseLaguerreHalfWeightFactor (η : ℝ) (N : ℕ) : ℝ :=
  (((2 : ℝ) ^ (-η - 2 * (N : ℝ))) ^ N) * (4 : ℝ) ^ (OV.Ensembles.indexPairs N).card

private theorem nativeInverseLaguerreHalfWeightFactor_pos (η : ℝ) (N : ℕ) :
    0 < nativeInverseLaguerreHalfWeightFactor η N := by
  unfold nativeInverseLaguerreHalfWeightFactor
  positivity

private theorem nativeInverseLaguerreWeight_double {N : ℕ} (η : ℝ) (x : Fin N → ℝ) :
    ENNReal.ofReal (OV.Ensembles.ilRawWeight 2 η ((2 : ℝ) • x)) =
      ENNReal.ofReal (nativeInverseLaguerreHalfWeightFactor η N) *
        sourceInverseLaguerreRawWeight η x := by
  have hpos : (∀ i, 0 < ((2 : ℝ) • x) i) ↔ ∀ i, 0 < x i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left (by norm_num : 0 < (2 : ℝ))]
  by_cases hx : ∀ i, 0 < x i
  · rw [OV.Ensembles.ilRawWeight, ite_eq_left (hpos.mpr hx), OV.Ensembles.ilExponent_two,
      nativeVandermondePower_two_double, sourceInverseLaguerreRawWeight,
      sourceInverseLaguerreBody, ite_eq_left hx]
    have hs (i : Fin N) :
        (((2 : ℝ) • x) i) ^ (-η - 2 * (N : ℝ)) * Real.exp (-2 / (((2 : ℝ) • x) i)) =
          (2 : ℝ) ^ (-η - 2 * (N : ℝ)) *
            (x i ^ (-η - 2 * (N : ℝ)) * Real.exp (-1 / x i)) := by
      simp only [Pi.smul_apply, smul_eq_mul, Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (hx i).le]
      have he : (-2 : ℝ) / (2 * x i) = -1 / x i := by field_simp
      rw [he, mul_assoc]
    simp_rw [hs]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hb : 0 ≤ ∏ i, x i ^ (-η - 2 * (N : ℝ)) * Real.exp (-1 / x i) :=
      Finset.prod_nonneg (fun i _ => mul_nonneg (Real.rpow_nonneg (hx i).le _) (Real.exp_pos _).le)
    have hd : 0 ≤ eigenvalueVandermonde x ^ 2 := sq_nonneg _
    rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul
      (nativeInverseLaguerreHalfWeightFactor_pos η N).le]
    congr 1
    unfold nativeInverseLaguerreHalfWeightFactor
    ring
  · simp only [OV.Ensembles.ilRawWeight, ite_eq_right (mt hpos.mp hx),
      sourceInverseLaguerreRawWeight, sourceInverseLaguerreBody, ite_eq_right hx,
      ENNReal.ofReal_zero, mul_zero]

private theorem map_withDensity_of_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {f : A → B} {w : B → ℝ≥0∞} (hf : Measurable f) (hw : Measurable w) :
    (μ.withDensity (w ∘ f)).map f = (μ.map f).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    Measure.restrict_map hf hs, lintegral_map hw hf]
  rfl

private theorem map_volume_rowHalf (N : ℕ) :
    (volume : Measure (Fin N → ℝ)).map ((1 / 2 : ℝ) • ·) =
      ENNReal.ofReal ((2 : ℝ) ^ N) • volume := by
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun _ => 1 / 2)
  have hM : M.det = (1 / 2 : ℝ) ^ N := by simp [M, Matrix.det_diagonal]
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := M) (by rw [hM]; positivity)
  have he : (Matrix.toLin' M : (Fin N → ℝ) → (Fin N → ℝ)) = ((1 / 2 : ℝ) • ·) := by
    funext x i
    rw [Matrix.toLin'_apply]
    unfold M
    rw [Matrix.mulVec_diagonal]
    rfl
  rw [he, hM, ← inv_pow,
    abs_of_nonneg (by positivity), show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h
  exact h

private theorem map_chamberVolume_rowHalf (N : ℕ) :
    ((volume : Measure (Fin N → ℝ)).restrict {x | Antitone x}).map ((1 / 2 : ℝ) • ·) =
      ENNReal.ofReal ((2 : ℝ) ^ N) • (volume : Measure (Fin N → ℝ)).restrict {x | Antitone x} := by
  have hf : Measurable (((1 / 2 : ℝ) • ·) : (Fin N → ℝ) → (Fin N → ℝ)) := by fun_prop
  have he : ((1 / 2 : ℝ) • ·) ⁻¹' {x : Fin N → ℝ | Antitone x} =
      {x : Fin N → ℝ | Antitone x} := by
    ext x
    change Antitone ((1 / 2 : ℝ) • x) ↔ Antitone x
    constructor
    · intro h i j hij
      have hh := h hij
      simp only [Pi.smul_apply, smul_eq_mul] at hh
      linarith
    · intro h i j hij
      have hh := h hij
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
  nth_rw 1 [← he]
  rw [← Measure.restrict_map hf isClosed_antitone.measurableSet, map_volume_rowHalf,
    Measure.restrict_smul]

private theorem sourceInverseLaguerreWithDensity_antitone {N : ℕ} (η : ℝ) :
    ((volume : Measure (Fin N → ℝ)).restrict {x | Antitone x}).withDensity
        (sourceInverseLaguerreRawWeight η) = sourceInverseLaguerreRaw η N := by
  have hs : MeasurableSet {x : Fin N → ℝ | StrictAnti x} := by
    rw [← preimage_ascendingChamber_reversal]
    exact (tuplePermutation Fin.revPerm).measurable (measurableSet_ascendingChamber N)
  rw [sourceInverseLaguerreRaw, ← withDensity_indicator isClosed_antitone.measurableSet,
    ← withDensity_indicator hs]
  apply withDensity_congr_ae
  filter_upwards [] with x
  by_cases hS : StrictAnti x
  · simp only [indicator_of_mem (show x ∈ {x | StrictAnti x} from hS),
      indicator_of_mem (show x ∈ {x | Antitone x} from hS.antitone)]
  · rw [indicator_of_notMem (show x ∉ {x | StrictAnti x} from hS)]
    by_cases hA : Antitone x
    · rw [indicator_of_mem (show x ∈ {x | Antitone x} from hA),
        sourceInverseLaguerreRawWeight,
        eigenvalueVandermonde_eq_zero_of_not_injective x (mt hA.strictAnti_iff_injective.mpr hS)]
      simp
    · rw [indicator_of_notMem (show x ∉ {x | Antitone x} from hA)]

/-- The raw native inverse-Laguerre measure dilated by one half has the
factor-one weight of (105). The multiplier includes the full Jacobian. -/
theorem ilUnnormalized_map_half (η : ℝ) (N : ℕ) :
    (OV.Ensembles.ilUnnormalized 2 η N).map (fun x => (1 / 2 : ℝ) • x.x) =
      ENNReal.ofReal ((((2 : ℝ) ^ (-η - 2 * (N : ℝ))) ^ N) *
        (4 : ℝ) ^ (OV.Ensembles.indexPairs N).card * (2 : ℝ) ^ N) •
        sourceInverseLaguerreRaw η N := by
  let d : (Fin N → ℝ) → (Fin N → ℝ) := ((1 / 2 : ℝ) • ·)
  let w : (Fin N → ℝ) → ℝ≥0∞ := sourceInverseLaguerreRawWeight η
  let a : ℝ := nativeInverseLaguerreHalfWeightFactor η N
  have hd : Measurable d := by dsimp [d]; fun_prop
  have hw : Measurable w := measurable_sourceInverseLaguerreRawWeight η
  have he : (fun x : Fin N → ℝ => ENNReal.ofReal (OV.Ensembles.ilRawWeight 2 η x)) =
      ENNReal.ofReal a • (w ∘ d) := by
    funext x
    have h := nativeInverseLaguerreWeight_double η (d x)
    have hscale : (2 : ℝ) • d x = x := by dsimp [d]; rw [smul_smul]; norm_num
    rw [hscale] at h
    exact h
  change (OV.Ensembles.ilUnnormalized 2 η N).map (d ∘ OV.Tuple.x) = _
  rw [← Measure.map_map hd OV.Tuple.measurable_x, OV.Ensembles.ilUnnormalized_map_x, he,
    withDensity_smul _ (hw.comp hd), Measure.map_smul _ hd.aemeasurable,
    map_withDensity_of_comp hd hw]
  change ENNReal.ofReal a •
    (((volume : Measure (Fin N → ℝ)).restrict {x | Antitone x}).map ((1 / 2 : ℝ) • ·)).withDensity
      w = _
  rw [map_chamberVolume_rowHalf, withDensity_smul_measure,
    sourceInverseLaguerreWithDensity_antitone, smul_smul,
    ← ENNReal.ofReal_mul (nativeInverseLaguerreHalfWeightFactor_pos η N).le]
  rfl

private theorem nativeInverseLaguerreHalfRow_eq_sourceInverseLaguerreRaw
    (η : OV.Ensembles.ILParameter) (N : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) η N).toMeasure.map
          (fun x => (1 / 2 : ℝ) • x.x) = c • sourceInverseLaguerreRaw η.value N := by
  let μ := OV.Ensembles.ilUnnormalized 2 η.value N
  let a : ℝ := nativeInverseLaguerreHalfWeightFactor η.value N * (2 : ℝ) ^ N
  have ha : 0 < a :=
    mul_pos (nativeInverseLaguerreHalfWeightFactor_pos η.value N) (by positivity)
  have hm := OV.Ensembles.ilUnnormalized_mass 2 (by norm_num) η N
  refine ⟨(μ univ)⁻¹ * ENNReal.ofReal a,
    mul_ne_zero (ENNReal.inv_ne_zero.mpr hm.finite.ne) (ENNReal.ofReal_ne_zero_iff.mpr ha),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hm.positive.ne') ENNReal.ofReal_ne_top, ?_⟩
  have hd : Measurable (fun x : OV.Tuple N => (1 / 2 : ℝ) • x.x) :=
    (measurable_const (a := (1 / 2 : ℝ))).smul OV.Tuple.measurable_x
  change ((μ univ)⁻¹ • μ).map (fun x => (1 / 2 : ℝ) • x.x) = _
  rw [Measure.map_smul _ hd.aemeasurable, ilUnnormalized_map_half, smul_smul]
  rfl

private theorem sourceInverseLaguerreRawMass_and_native_map
    (η : OV.Ensembles.ILParameter) (N : ℕ) :
    let raw := sourceInverseLaguerreRaw η.value N
    OV.Ensembles.FinitePositiveMass raw ∧
      (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) η N).toMeasure.map
          (fun x => (1 / 2 : ℝ) • x.x) = (raw univ)⁻¹ • raw := by
  dsimp only
  obtain ⟨c, hc, -, h⟩ := nativeInverseLaguerreHalfRow_eq_sourceInverseLaguerreRaw η N
  have hd : Measurable (fun x : OV.Tuple N => (1 / 2 : ℝ) • x.x) :=
    (measurable_const (a := (1 / 2 : ℝ))).smul OV.Tuple.measurable_x
  have hμ := eq_normalized_of_smul hc
    (by rw [Measure.map_apply hd MeasurableSet.univ, Set.preimage_univ, measure_univ]) h
  exact ⟨⟨pos_iff_ne_zero.mpr hμ.1, lt_top_iff_ne_top.mpr hμ.2.1⟩, hμ.2.2⟩

/-- The literal density in (105) has finite positive mass for every
admissible parameter, independently of the Dufresne identification. -/
theorem sourceInverseLaguerreRaw_mass (η : OV.Ensembles.ILParameter) (N : ℕ) :
    OV.Ensembles.FinitePositiveMass (sourceInverseLaguerreRaw η.value N) :=
  (sourceInverseLaguerreRawMass_and_native_map η N).1

/-- Half-dilation of the native normalized row identifies the source's
factor-one inverse-Laguerre distribution in (105). -/
theorem nativeInverseLaguerreRow_map_half_eq_normalized_sourceInverseLaguerre
    (η : OV.Ensembles.ILParameter) (N : ℕ) :
    let raw := sourceInverseLaguerreRaw η.value N
    (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) η N).toMeasure.map
        (fun x => (1 / 2 : ℝ) • x.x) = (raw univ)⁻¹ • raw :=
  (sourceInverseLaguerreRawMass_and_native_map η N).2

/-- The complex matrix Dufresne input identifies the finite half-Gram
law with the exact half-dilation of the pinned native row. -/
theorem finiteMatrixHalfGramEquilibrium_eq_nativeInverseLaguerreRow_map_half
    {η : OV.Ensembles.ILParameter} {N : ℕ} {hN : 0 < N}
    (hD : ComplexDufresneInverseLaguerreAt η.value N hN η.admissible) :
    (finiteMatrixHalfGramEquilibrium η.value N hN η.admissible).toMeasure.map Subtype.val =
      (OV.Ensembles.inverseLaguerreRow 2 (by norm_num) η N).toMeasure.map
        (fun x => (1 / 2 : ℝ) • x.x) :=
  (finiteMatrixHalfGramEquilibrium_eq_normalized_sourceInverseLaguerre hD).2.2.trans
    (nativeInverseLaguerreRow_map_half_eq_normalized_sourceInverseLaguerre η N).symm

end ISDE
