import ISDE.Finite.MatrixSpectralC0
import ISDE.Intertwiners.FellerKernel
import MatrixBougerol.HermitianAffineExpectation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The (C_0) and zero-time continuity steps for proper random affine
matrix maps in Proposition 3.5. -/

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal Topology ZeroAtInfty

namespace ISDE.Finite

open MatrixBougerol.HermitianAffineExpectation (conjugation conjugation_coe conjugation_leftInverse)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Congruence by K after translation by a nonnegative Hermitian offset. -/
noncomputable def positiveHermitianAffine (K : ComplexMatrix N)
    (J H : PositiveHermitian N) : PositiveHermitian N := by
  refine ⟨conjugation N K (H.val + J.val), ?_⟩
  change ((conjugation N K (H.val + J.val) : Hermitian N) : ComplexMatrix N).PosSemidef
  rw [conjugation_coe]
  exact (H.property.add J.property).mul_mul_conjTranspose_same K

@[simp] theorem positiveHermitianAffine_coe (K : ComplexMatrix N) (J H : PositiveHermitian N) :
    ((positiveHermitianAffine K J H).val : ComplexMatrix N) =
      K * ((H.val : ComplexMatrix N) + (J.val : ComplexMatrix N)) * Kᴴ :=
  conjugation_coe _ _ _

theorem continuous_positiveHermitianAffine (K : ComplexMatrix N) (J : PositiveHermitian N) :
    Continuous (positiveHermitianAffine K J) := by
  exact ((conjugation N K).continuous.comp (continuous_subtype_val.add continuous_const)).subtype_mk _

/-- The affine map is proper even though an inverse affine map may send
some points outside the cone. Properness follows from the invertible
ambient Hermitian affine map and closedness of the cone. -/
theorem isProperMap_positiveHermitianAffine (K : ComplexMatrix N) (hK : IsUnit K)
    (J : PositiveHermitian N) : IsProperMap (positiveHermitianAffine K J) := by
  have hdet : IsUnit K.det := Matrix.isUnit_iff_isUnit_det K |>.mp hK
  let L : Hermitian N ≃ₜ Hermitian N :=
    { toFun := conjugation N K
      invFun := conjugation N K⁻¹
      left_inv := conjugation_leftInverse N K K⁻¹ (Matrix.nonsing_inv_mul K hdet)
      right_inv := conjugation_leftInverse N K⁻¹ K (Matrix.mul_nonsing_inv K hdet)
      continuous_toFun := (conjugation N K).continuous
      continuous_invFun := (conjugation N K⁻¹).continuous }
  have hcast : IsProperMap ((↑) : PositiveHermitian N → Hermitian N) :=
    isClosed_positiveHermitian.isProperMap_subtypeVal
  have hcomp : IsProperMap (Subtype.val ∘ positiveHermitianAffine K J) :=
    (L.isProperMap.comp (Homeomorph.addRight J.val).isProperMap).comp hcast
  exact isProperMap_of_comp_of_inj (continuous_positiveHermitianAffine K J)
    continuous_subtype_val hcomp Subtype.val_injective

private theorem isCountablyGenerated_positiveHermitian_cocompact (N : ℕ) :
    (cocompact (PositiveHermitian N)).IsCountablyGenerated := by
  let : ProperSpace (Hermitian N) :=
    ProperSpace.of_isClosed (isClosed_eq continuous_star continuous_id)
  let : ProperSpace (PositiveHermitian N) := ProperSpace.of_isClosed isClosed_positiveHermitian
  let origin := positiveHermitianDiagonal (⟨0, fun _ _ _ => le_rfl, fun _ => le_rfl⟩ : WFin N)
  rw [← comap_dist_left_atTop_eq_cocompact origin]
  infer_instance

/-- Averaging proper continuous matrix maps gives the (C_0) mapping
property. Continuity and the limit at infinity each follow from bounded
dominated convergence along the corresponding countably generated filter. -/
theorem preservesC0_of_proper_matrix_laws (κ : Kernel (PositiveHermitian N) (PositiveHermitian N))
    (Φ : Ω → PositiveHermitian N → PositiveHermitian N)
    (hm : ∀ x, AEMeasurable (fun w => Φ w x) P)
    (hmap : ∀ x, κ x = P.map (fun w => Φ w x))
    (hproper : ∀ᵐ w ∂P, IsProperMap (Φ w)) : PreservesC0 κ := by
  intro f
  let g (x : PositiveHermitian N) := ∫ w, f (Φ w x) ∂P
  have hmeas (x : PositiveHermitian N) : AEStronglyMeasurable (fun w => f (Φ w x)) P :=
    (f.continuous.measurable.comp_aemeasurable (hm x)).aestronglyMeasurable
  have hbound (x : PositiveHermitian N) : ∀ᵐ w ∂P, ‖f (Φ w x)‖ ≤ ‖f.toBCF‖ :=
    Eventually.of_forall fun w => f.toBCF.norm_coe_le_norm (Φ w x)
  have hcont : Continuous g := by
    apply continuous_of_dominated (bound := fun _ => ‖f.toBCF‖) hmeas hbound (integrable_const _)
    exact hproper.mono fun _ hw => f.continuous.comp hw.continuous
  letI := isCountablyGenerated_positiveHermitian_cocompact N
  have hzero : Tendsto g (cocompact (PositiveHermitian N)) (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (l := cocompact (PositiveHermitian N))
        (f := fun _ => (0:ℝ)) (fun _ => ‖f.toBCF‖) (Eventually.of_forall hmeas)
        (Eventually.of_forall hbound) (integrable_const _)
        (hproper.mono fun _ hw => (zero_at_infty f).comp (isProperMap_iff_tendsto_cocompact.mp hw).2))
  refine ⟨⟨⟨g, hcont⟩, hzero⟩, fun x => ?_⟩
  rw [hmap x]
  exact (integral_map (hm x)
    (show AEStronglyMeasurable (fun y => f y) _ from f.continuous.measurable.aestronglyMeasurable)).symm

/-- The matrix Feller property follows from the samplewise proper maps
and their continuity at the identity at time zero. The semigroup law is
a separate premise, as it is a claim about the restart of the matrix flow. -/
theorem isFeller_of_proper_matrix_flow (Q : MarkovSemigroup (PositiveHermitian N))
    (Φ : Time → Ω → PositiveHermitian N → PositiveHermitian N)
    (hm : ∀ t x, AEMeasurable (fun w => Φ t w x) P)
    (hmap : ∀ t x, Q.kernel t x = P.map (fun w => Φ t w x))
    (hproper : ∀ t, ∀ᵐ w ∂P, IsProperMap (Φ t w))
    (hzero : ∀ x, ∀ᵐ w ∂P, Tendsto (fun t => Φ t w x) (𝓝 0) (𝓝 x)) : IsFeller Q := by
  constructor
  · intro t
    exact preservesC0_of_proper_matrix_laws (Q.kernel t) (Φ t) (hm t) (hmap t) (hproper t)
  intro f x
  have hmeas (t : Time) : AEStronglyMeasurable (fun w => f (Φ t w x)) P :=
    (f.continuous.measurable.comp_aemeasurable (hm t x)).aestronglyMeasurable
  have hbound (t : Time) : ∀ᵐ w ∂P, ‖f (Φ t w x)‖ ≤ ‖f.toBCF‖ :=
    Eventually.of_forall fun w => f.toBCF.norm_coe_le_norm (Φ t w x)
  have h_eq (t : Time) : (∫ y, f y ∂Q.kernel t x) = ∫ w, f (Φ t w x) ∂P := by
    rw [hmap t x]
    exact integral_map (hm t x)
      (show AEStronglyMeasurable (fun y => f y) _ from f.continuous.measurable.aestronglyMeasurable)
  simp_rw [h_eq]
  simpa using (tendsto_integral_filter_of_dominated_convergence (l := 𝓝 (0:Time))
    (f := fun _ => f x) (fun _ => ‖f.toBCF‖) (Eventually.of_forall hmeas)
    (Eventually.of_forall hbound) (integrable_const _)
    ((hzero x).mono fun _ hw => f.continuous.continuousAt.tendsto.comp hw))

end ISDE.Finite
