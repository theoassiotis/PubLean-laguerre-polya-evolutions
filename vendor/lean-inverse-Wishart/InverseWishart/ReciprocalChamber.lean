module

public import InverseWishart.Kernels
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Order.Interval.Finset.Fin

/-! Positive ordered chamber change of variables for equation (4.1).
The derivative argument adapts the coordinate part of Random Entire's
`OV.ReciprocalInterlacing` and `OV.ScaledReciprocalChart`. -/

@[expose] public section

open scoped ENNReal BigOperators
open Matrix MeasureTheory Set

namespace InverseWishart

theorem measurableSet_positiveChamber (N : ℕ) : MeasurableSet (positiveChamber N) := by
  change MeasurableSet ({x : Fin N → ℝ | Antitone x} ∩ {x | ∀ i, 0 < x i})
  refine isClosed_antitone.measurableSet.inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

noncomputable def reciprocalReverse {N : ℕ} (c : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  c / x i.rev

theorem measurable_reciprocalReverse (N : ℕ) (c : ℝ) :
    Measurable (@reciprocalReverse N c) :=
  measurable_pi_iff.mpr fun i => measurable_const.div (measurable_pi_apply i.rev)

theorem reciprocalReverse_involutive {N : ℕ} {c : ℝ} (hc : c ≠ 0) :
    Function.Involutive (@reciprocalReverse N c) := by
  intro x
  funext i
  simp only [reciprocalReverse, Fin.rev_rev]
  by_cases hx : x i = 0
  · simp [hx]
  · field_simp

theorem reciprocalReverse_mem_positiveChamber {N : ℕ} {c : ℝ} (hc : 0 < c)
    {x : Fin N → ℝ} (hx : x ∈ positiveChamber N) :
    reciprocalReverse c x ∈ positiveChamber N := by
  refine ⟨?_, fun i => div_pos hc (hx.2 _)⟩
  intro i j hij
  simp only [reciprocalReverse, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (hx.2 j.rev) (hx.2 i.rev)).mpr (hx.1 (Fin.rev_le_rev.mpr hij))) hc.le

theorem reciprocalReverse_image_positiveChamber (N : ℕ) {c : ℝ} (hc : 0 < c) :
    reciprocalReverse c '' positiveChamber N = positiveChamber N := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact reciprocalReverse_mem_positiveChamber hc hy
  · intro hx
    exact ⟨reciprocalReverse c x, reciprocalReverse_mem_positiveChamber hc hx,
      reciprocalReverse_involutive hc.ne' x⟩

private noncomputable def invPermDerivative {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (Matrix.toLin' ((Matrix.diagonal (fun i => -((x i) ^ 2)⁻¹)).submatrix
    σ (Equiv.refl _))).toContinuousLinearMap

private theorem hasFDerivAt_invPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    HasFDerivAt (fun y : Fin N → ℝ => fun i : Fin N => (y (σ i))⁻¹) (invPermDerivative σ x) x := by
  let dg : Fin N → (Fin N → ℝ) →L[ℝ] ℝ :=
    fun i => -((x (σ i)) ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (σ i)
  have h : HasFDerivAt (fun y : Fin N → ℝ => fun i : Fin N => (y (σ i))⁻¹)
      (ContinuousLinearMap.pi dg) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    have hi := (hasDerivAt_inv (𝕜 := ℝ) (hx (σ i))).comp_hasFDerivAt x
      (hasFDerivAt_apply (𝕜 := ℝ) (σ i) x)
    simpa only [Function.comp_def, dg] using hi
  apply h.congr_fderiv
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.toMatrix'.injective
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp [invPermDerivative, dg, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply, Matrix.diagonal_apply, eq_comm]

private theorem abs_det_invPermDerivative {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    |(invPermDerivative σ x).det| = ∏ i, ((x i) ^ 2)⁻¹ := by
  unfold invPermDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin',
    Matrix.abs_det_submatrix_equiv_equiv, Matrix.det_diagonal, Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]

private theorem hasFDerivAt_scaledInvPerm {N : ℕ} (σ : Equiv.Perm (Fin N))
    (c : ℝ) (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    HasFDerivAt (fun y i => c / y (σ i)) (c • invPermDerivative σ x) x := by
  have he : (fun (y : Fin N → ℝ) i => c / y (σ i)) =
      c • (fun (y : Fin N → ℝ) i => (y (σ i))⁻¹) := by
    funext y i
    simp [div_eq_mul_inv]
  rw [he]
  exact (hasFDerivAt_invPerm σ x hx).const_smul c

private theorem abs_det_scaledInvPerm {N : ℕ} (σ : Equiv.Perm (Fin N))
    {c : ℝ} (hc : 0 ≤ c) (x : Fin N → ℝ) :
    |(c • invPermDerivative σ x).det| = c ^ N * ∏ i, ((x i) ^ 2)⁻¹ := by
  change |(c • (invPermDerivative σ x).toLinearMap).det| = _
  rw [LinearMap.det_smul, abs_mul, abs_det_invPermDerivative]
  simp [abs_of_nonneg hc]

/-- Change of variables on the actual ordered positive chamber, including ties. -/
theorem lintegral_reciprocalReverse (N : ℕ) {c : ℝ} (hc : 0 < c)
    (g : (Fin N → ℝ) → ℝ≥0∞) :
    ∫⁻ u in positiveChamber N, g u =
      ∫⁻ x in positiveChamber N,
        ENNReal.ofReal (c ^ N * ∏ i, ((x i) ^ 2)⁻¹) * g (reciprocalReverse c x) := by
  have hderiv (x : Fin N → ℝ) (hx : x ∈ positiveChamber N) :
      HasFDerivWithinAt (reciprocalReverse c) (c • invPermDerivative Fin.revPerm x)
        (positiveChamber N) x :=
    (hasFDerivAt_scaledInvPerm Fin.revPerm c x (fun i => (hx.2 i).ne')).hasFDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin N → ℝ))) (measurableSet_positiveChamber N) hderiv
    (reciprocalReverse_involutive (N := N) hc.ne').injective.injOn g
  rw [reciprocalReverse_image_positiveChamber N hc] at h
  simpa only [abs_det_scaledInvPerm _ hc.le] using h

/-- Coordinatewise reciprocal on the positive axis. -/
noncomputable def reciprocalPositive {c : ℝ} (hc : 0 < c) : Positive ≃ₜ Positive where
  toFun x := ⟨c / x.val, div_pos hc x.property⟩
  invFun x := ⟨c / x.val, div_pos hc x.property⟩
  left_inv x := Subtype.ext (by change c / (c / x.val) = x.val; field_simp [hc.ne', x.property.ne'])
  right_inv x := Subtype.ext (by change c / (c / x.val) = x.val; field_simp [hc.ne', x.property.ne'])
  continuous_toFun := (continuous_const.div continuous_subtype_val
    fun x => x.property.ne').subtype_mk _
  continuous_invFun := (continuous_const.div continuous_subtype_val
    fun x => x.property.ne').subtype_mk _

noncomputable def reciprocalPositivePi (N : ℕ) {c : ℝ} (hc : 0 < c) :
    (Fin N → Positive) ≃ₜ (Fin N → Positive) :=
  Homeomorph.piCongrRight fun _ => reciprocalPositive hc

/-- The reciprocal Jacobian on a measurable subset of the nonvanishing coordinates. -/
theorem integral_reciprocalOrthant_aux {n : ℕ} {c : ℝ} (hc : 0 < c)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) (hpos : ∀ x ∈ s, ∀ i, x i ≠ 0)
    (hinj : InjOn (fun x i => c / x i) s) (g : (Fin n → ℝ) → ℝ) :
    let T : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => c / x i
    let pullback := fun x => (c ^ n * ∏ i, (x i ^ 2)⁻¹) * g (T x)
    (IntegrableOn g (T '' s) ↔ IntegrableOn pullback s) ∧
      (∫ x in T '' s, g x) = ∫ x in s, pullback x := by
  have hderiv (x : Fin n → ℝ) (hx : x ∈ s) :
      HasFDerivWithinAt (fun x i => c / x i) (c • invPermDerivative (Equiv.refl _) x) s x :=
    (hasFDerivAt_scaledInvPerm (Equiv.refl _) c x (hpos x hx)).hasFDerivWithinAt
  constructor
  · simpa only [abs_det_scaledInvPerm _ hc.le, smul_eq_mul] using
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hderiv hinj (g := g)
  · simpa only [abs_det_scaledInvPerm _ hc.le, smul_eq_mul] using
      integral_image_eq_integral_abs_det_fderiv_smul volume hs hderiv hinj g

end InverseWishart
