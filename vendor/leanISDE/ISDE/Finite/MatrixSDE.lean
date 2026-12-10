import ISDE.Finite.MatrixCoefficients
import LaguerreEvolution.Internal.FaithfulFilteredBrownianBasis
import MatrixBougerol.GeneralL2PicardSDE
import MatrixBougerol.GeneralLocalSDEUniqueness

/-! Strong solutions of the Hermitian matrix equation (74), as in Lemma 3.2
of arXiv:2408.00717v2. The scalar integrals in a real basis are the
localized Itô integrals of the common Brownian space. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace ISDE.Finite

open LaguerreGeneral.Internal

abbrev MatrixCoordinate (N : ℕ) := Fin (Module.finrank ℝ (Hermitian N))

abbrev MatrixCoordinates (N : ℕ) := MatrixCoordinate N → ℝ

noncomputable def matrixCoordinates (N : ℕ) : Hermitian N ≃L[ℝ] MatrixCoordinates N :=
  (Module.finBasis ℝ (Hermitian N)).equivFun.toContinuousLinearEquiv

abbrev MatrixDriverIndex (N : ℕ) := Fin (Fintype.card (MatrixDriver N))

noncomputable def matrixDriver (N : ℕ) : MatrixDriverIndex N ≃ MatrixDriver N :=
  (Fintype.equivFin (MatrixDriver N)).symm

private noncomputable def coordinateLinear {N : ℕ} (L : Hermitian N →ₗ[ℝ] Hermitian N)
    (i : MatrixCoordinate N) : MatrixCoordinates N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.proj i).comp ((matrixCoordinates N).toLinearMap.comp
      (L.comp (matrixCoordinates N).symm.toLinearMap)))

noncomputable def driftCoordinate (η : ℝ) {N : ℕ}
    (z : MatrixCoordinates N) (i : MatrixCoordinate N) : ℝ :=
  matrixCoordinates N (matrixDrift η ((matrixCoordinates N).symm z)) i

noncomputable def noiseCoordinate {N : ℕ}
    (z : MatrixCoordinates N) (i : MatrixCoordinate N) (u : MatrixDriverIndex N) : ℝ :=
  matrixCoordinates N (matrixNoiseLinear (matrixDirection (matrixDriver N u))
    ((matrixCoordinates N).symm z)) i

private theorem driftCoordinate_eq (η : ℝ) {N : ℕ} (z : MatrixCoordinates N)
    (i : MatrixCoordinate N) :
    driftCoordinate η z i =
      coordinateLinear (matrixDriftLinear η N) i z + matrixCoordinates N (matrixImmigration N) i := by
  simp only [driftCoordinate, matrixDrift, map_add, Pi.add_apply]
  rfl

private theorem noiseCoordinate_eq {N : ℕ} (z : MatrixCoordinates N)
    (i : MatrixCoordinate N) (u : MatrixDriverIndex N) :
    noiseCoordinate z i u = coordinateLinear (matrixNoiseLinear (matrixDirection (matrixDriver N u))) i z :=
  rfl

theorem continuous_driftCoordinate (η : ℝ) {N : ℕ} (i : MatrixCoordinate N) :
    Continuous (fun z : MatrixCoordinates N => driftCoordinate η z i) := by
  simp_rw [driftCoordinate_eq]
  exact (ContinuousLinearMap.continuous _).add continuous_const

theorem continuous_noiseCoordinate {N : ℕ} (i : MatrixCoordinate N) (u : MatrixDriverIndex N) :
    Continuous (fun z : MatrixCoordinates N => noiseCoordinate z i u) := by
  simp_rw [noiseCoordinate_eq]
  exact ContinuousLinearMap.continuous _

set_option maxHeartbeats 1000000 in
private theorem finite_affine_bounds {I U E : Type*} [Fintype I] [Fintype U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : I → E →L[ℝ] ℝ) (S : I → U → E →L[ℝ] ℝ) (c : I → ℝ) :
    ∃ Lb Lσ Cb Cσ : ℝ≥0,
      (∀ i, LipschitzWith Lb (fun z => D i z + c i)) ∧
      (∀ i u, LipschitzWith Lσ (S i u)) ∧
      (∀ z i, ‖D i z + c i‖ ≤ (Cb : ℝ) * (1 + ‖z‖)) ∧
      (∀ z i u, ‖S i u z‖ ≤ (Cσ : ℝ) * (1 + ‖z‖)) := by
  let Lb : ℝ≥0 := univ.sup fun i => ‖D i‖₊
  let Lσ : ℝ≥0 := (univ : Finset (I × U)).sup fun iu => ‖S iu.1 iu.2‖₊
  let C : ℝ≥0 := univ.sup fun i => ‖c i‖₊
  have hD (i : I) : ‖D i‖₊ ≤ Lb := le_sup (f := fun j => ‖D j‖₊) (mem_univ i)
  have hS (i : I) (u : U) : ‖S i u‖₊ ≤ Lσ :=
    le_sup (f := fun (iu : I × U) => ‖S iu.1 iu.2‖₊) (mem_univ (i, u))
  have hc (i : I) : ‖c i‖₊ ≤ C := le_sup (f := fun j => ‖c j‖₊) (mem_univ i)
  refine ⟨Lb, Lσ, Lb + C, Lσ,
    ?_, fun i u => (S i u).lipschitzWith.weaken (hS i u), ?_, ?_⟩
  · intro i
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using
      ((D i).lipschitzWith.weaken (hD i)).dist_le_mul x y
  · intro z i
    have h₁ : ‖D i‖ ≤ (Lb : ℝ) := hD i
    have h₂ : ‖c i‖ ≤ (C : ℝ) := hc i
    calc
      ‖D i z + c i‖ ≤ ‖D i z‖ + ‖c i‖ := norm_add_le _ _
      _ ≤ (Lb : ℝ) * ‖z‖ + C :=
        add_le_add (((D i).le_opNorm z).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) h₂
      _ ≤ ((Lb + C : ℝ≥0) : ℝ) * (1 + ‖z‖) := by
        push_cast
        nlinarith [Lb.property, mul_nonneg (show 0 ≤ (C : ℝ) from C.property) (norm_nonneg z)]
  · intro z i u
    have h₁ : ‖S i u‖ ≤ (Lσ : ℝ) := hS i u
    calc
      ‖S i u z‖ ≤ (Lσ : ℝ) * ‖z‖ :=
        ((S i u).le_opNorm z).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
      _ ≤ (Lσ : ℝ) * (1 + ‖z‖) := by gcongr; linarith

private theorem coordinate_bounds (η : ℝ) (N : ℕ) :
    ∃ Lb Lσ Cb Cσ : ℝ≥0,
      (∀ i, LipschitzWith Lb (fun z : MatrixCoordinates N => driftCoordinate η (N := N) z i)) ∧
      (∀ i u, LipschitzWith Lσ (fun z : MatrixCoordinates N => noiseCoordinate (N := N) z i u)) ∧
      (∀ (z : MatrixCoordinates N) i, ‖driftCoordinate η (N := N) z i‖ ≤ (Cb : ℝ) * (1 + ‖z‖)) ∧
      (∀ (z : MatrixCoordinates N) i u, ‖noiseCoordinate (N := N) z i u‖ ≤ (Cσ : ℝ) * (1 + ‖z‖)) := by
  simp_rw [driftCoordinate_eq, noiseCoordinate_eq]
  exact finite_affine_bounds (coordinateLinear (matrixDriftLinear η N))
    (fun i u => coordinateLinear (matrixNoiseLinear (matrixDirection (matrixDriver N u))) i)
    (matrixCoordinates N (matrixImmigration N))

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A continuous adapted solution of (74) in real Hermitian coordinates.
The equation uses the normalization of independent standard real drivers for
the real and imaginary parts of the matrix entries. -/
structure MatrixSDESolution (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P)
    (η : ℝ) (H₀ : Hermitian N) where
  X : ℝ≥0 → Ω → MatrixCoordinates N
  adapted : StronglyAdapted D.filtration X
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)
  initial : X 0 =ᵐ[P] fun _ => matrixCoordinates N H₀
  equation : ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) (i : MatrixCoordinate N),
    X T ω i = matrixCoordinates N H₀ i +
      (∫ r in Set.Ioc (0 : ℝ) (T : ℝ), driftCoordinate η (X r.toNNReal ω) i) +
      ∑ u : MatrixDriverIndex N, continuousLocalIto (D.brownian u) D.filtration (D.adapted u)
        (D.independent u) (fun t ω' => noiseCoordinate (X t ω') i u)
        (fun t => (continuous_noiseCoordinate i u).comp_stronglyMeasurable (adapted t))
        (continuous.mono fun _ h => (continuous_noiseCoordinate i u).comp h) T ω

noncomputable def MatrixSDESolution.matrix
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {η : ℝ} {H₀ : Hermitian N}
    (X : MatrixSDESolution D η H₀) : ℝ≥0 → Ω → Hermitian N :=
  fun t ω => (matrixCoordinates N).symm (X.X t ω)

theorem MatrixSDESolution.matrix_adapted
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {η : ℝ} {H₀ : Hermitian N}
    (X : MatrixSDESolution D η H₀) : StronglyAdapted D.filtration X.matrix :=
  fun t => (matrixCoordinates N).symm.continuous.comp_stronglyMeasurable (X.adapted t)

theorem MatrixSDESolution.matrix_continuous
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {η : ℝ} {H₀ : Hermitian N}
    (X : MatrixSDESolution D η H₀) : ∀ᵐ ω ∂P, Continuous (fun t => X.matrix t ω) :=
  X.continuous.mono fun _ h => (matrixCoordinates N).symm.continuous.comp h

theorem MatrixSDESolution.matrix_initial
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {η : ℝ} {H₀ : Hermitian N}
    (X : MatrixSDESolution D η H₀) : X.matrix 0 =ᵐ[P] fun _ => H₀ :=
  X.initial.mono fun _ h => by simp [matrix, h]

/-- Existence on any common filtered Brownian basis, for every deterministic
Hermitian start. This is the strong existence assertion in Lemma 3.2. -/
theorem exists_matrixSDESolution
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P)
    (η : ℝ) (H₀ : Hermitian N) : Nonempty (MatrixSDESolution D η H₀) := by
  obtain ⟨Lb, Lσ, Cb, Cσ, hbL, hσL, hb, hσ⟩ := coordinate_bounds η N
  obtain ⟨X, hXa, hXc, _, _, hX0, _, _, hXeq⟩ :=
    MatrixBougerol.GeneralL2PicardSDE.exists_general_sde
      (Module.finrank ℝ (Hermitian N)) (Fintype.card (MatrixDriver N))
      D.B D.brownian D.filtration D.adapted D.independent
      (driftCoordinate η) noiseCoordinate Lb Lσ Cb Cσ hbL hσL hb hσ
      (fun _ => matrixCoordinates N H₀) stronglyMeasurable_const (memLp_const _)
  refine ⟨⟨X, hXa, hXc, hX0, ?_⟩⟩
  filter_upwards [hXeq, hX0] with ω heq h0
  intro T i
  have h := heq T i
  change X 0 ω = matrixCoordinates N H₀ at h0
  rw [h0] at h
  exact eq_add_of_sub_eq (sub_eq_iff_eq_add.mp h) |>.trans (by ac_rfl)

/-- Strong uniqueness for (74) on the same Brownian space. -/
theorem matrixSDESolution_pathwise_unique
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
    {η : ℝ} {H₀ : Hermitian N} (X Y : MatrixSDESolution D η H₀) :
    ∀ᵐ ω ∂P, ∀ t, X.matrix t ω = Y.matrix t ω := by
  obtain ⟨Lb, Lσ, _, _, hbL, hσL, _, _⟩ := coordinate_bounds η N
  have h := MatrixBougerol.GeneralLocalSDEUniqueness.globally_lipschitz_pathwise_unique
    (Module.finrank ℝ (Hermitian N)) (Fintype.card (MatrixDriver N))
    D.B D.brownian D.filtration D.adapted D.independent D.cross D.joint
    (driftCoordinate η) noiseCoordinate Lb Lσ hbL hσL (fun _ => matrixCoordinates N H₀)
    X.X Y.X X.adapted Y.adapted X.continuous Y.continuous
    (fun i T => X.equation.mono fun _ h => h T i)
    (fun i T => Y.equation.mono fun _ h => h T i)
  exact h.mono fun _ heq t => congrArg (matrixCoordinates N).symm (heq t)

/-- The matrix SDE is realized on the constructed finite Brownian space. -/
theorem exists_faithful_matrixSDESolution (η : ℝ) (H₀ : Hermitian N) :
    Nonempty (MatrixSDESolution (faithfulFilteredBrownianBasis (Fintype.card (MatrixDriver N))) η H₀) :=
  exists_matrixSDESolution _ _ _

end ISDE.Finite
