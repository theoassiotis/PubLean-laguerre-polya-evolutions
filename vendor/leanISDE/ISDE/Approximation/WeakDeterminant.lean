import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi
import InterlacingDiffusions.Analysis.KarlinMcGregor





open Filter MeasureTheory Set
open scoped ContDiff BigOperators LineDeriv SchwartzMap Topology

namespace ISDE.Approximation

/-- The descending Vandermonde of the paper. -/
noncomputable def descendingVandermonde {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  (Matrix.vandermonde (fun i => -x i)).det

theorem descendingVandermonde_eq_product {K : ℕ} (x : Fin K → ℝ) :
    descendingVandermonde x = ∏ i, ∏ j > i, (x i - x j) := by
  rw [descendingVandermonde, Matrix.det_vandermonde]
  simp only [neg_sub_neg]

theorem contDiff_descendingVandermonde {K : ℕ} :
    ContDiff ℝ ∞ (descendingVandermonde : (Fin K → ℝ) → ℝ) := by
  rw [show @descendingVandermonde K = _ from funext descendingVandermonde_eq_product]
  exact contDiff_prod fun i _ => contDiff_prod fun j _ =>
    (contDiff_apply ℝ (fun _ : Fin K => ℝ) i).sub (contDiff_apply ℝ (fun _ : Fin K => ℝ) j)

/-- A test with the Vandermonde absorbed into it before integrating by parts. -/
noncomputable def vandermondeTest {K : ℕ} {g : (Fin K → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) : 𝓢(Fin K → ℝ, ℝ) :=
  (HasCompactSupport.mul_left (f := descendingVandermonde) hs).toSchwartzMap
    (contDiff_descendingVandermonde.mul hg)

@[simp]
theorem vandermondeTest_apply {K : ℕ} {g : (Fin K → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (x : Fin K → ℝ) :
    vandermondeTest hg hs x = descendingVandermonde x * g x := rfl

/-- The density coefficient in (58) and (63), with the chamber
multiplicity divided out on the whole coordinate space. -/
noncomputable def fullDeterminantPrefactor (K : ℕ) : ℝ :=
  (K.factorial : ℝ)⁻¹ * ∏ i : Fin K, (i.val.factorial : ℝ)⁻¹

/-- For a term in the determinant, row `i` contributes the `i`th
derivative in coordinate `σ i`. -/
noncomputable def determinantDirections {K : ℕ} (σ : Equiv.Perm (Fin K)) :
    List (Fin K → ℝ) :=
  (List.ofFn (fun i : Fin K => i)).flatMap fun i =>
    List.replicate i.val (Pi.single (σ i) (1 : ℝ))

theorem determinantDirections_length {K : ℕ} (σ : Equiv.Perm (Fin K)) :
    (determinantDirections σ).length = K * (K - 1) / 2 := by
  rw [determinantDirections, List.length_flatMap]
  simp only [List.length_replicate, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]

/-- Apply mixed directional derivatives in the order specified by the list. -/
noncomputable def applyDirections {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (dirs : List E) (f : 𝓢(E, F)) : 𝓢(E, F) :=
  dirs.foldr (fun v g => ∂_{v} g) f

@[simp]
theorem applyDirections_nil {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(E, F)) : applyDirections [] f = f := rfl

@[simp]
theorem applyDirections_cons {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (dirs : List E) (f : 𝓢(E, F)) :
    applyDirections (v :: dirs) f = ∂_{v} (applyDirections dirs f) := rfl

theorem applyDirections_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l r : List E) (f : 𝓢(E, ℝ)) :
    applyDirections (l ++ r) f = applyDirections l (applyDirections r f) :=
  List.foldr_append

theorem tsupport_applyDirections_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (dirs : List E) (f : 𝓢(E, ℝ)) :
    tsupport (applyDirections dirs f : E → ℝ) ⊆ tsupport (f : E → ℝ) := by
  induction dirs with
  | nil => exact Subset.rfl
  | cons v vs ih => exact (SchwartzMap.tsupport_lineDerivOp_subset v _).trans ih

/-- Integration by parts transfers every listed derivative to the test.
A reversal records the order of adjoints. -/
theorem integral_applyDirections_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (dirs : List E) (p h : 𝓢(E, ℝ)) :
    (∫ x, applyDirections dirs p x * h x ∂μ) =
      (-1 : ℝ) ^ dirs.length * ∫ x, p x * applyDirections dirs.reverse h x ∂μ := by
  induction dirs generalizing h with
  | nil => simp
  | cons v vs ih =>
    have hparts := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := μ)
      h (applyDirections vs p) v
    simp only [List.length_cons, List.reverse_cons, applyDirections_cons, applyDirections_append,
      applyDirections_nil, pow_succ]
    calc
      _ = -(∫ x, applyDirections vs p x * (∂_{v} h) x ∂μ) := by
        simpa only [mul_comm] using hparts
      _ = _ := by rw [ih]; ring

/-- The weak full-space determinant acting on a test `h = Δ g`.
Each term integrates only against a product of the original scalar laws.
Their derivatives are represented by derivatives on the test. -/
noncomputable def weakSplineDeterminant {K : ℕ} (ν : Fin K → Measure ℝ)
    (h : 𝓢(Fin K → ℝ, ℝ)) : ℝ :=
  fullDeterminantPrefactor K * (-1 : ℝ) ^ (K * (K - 1) / 2) *
    ∑ σ : Equiv.Perm (Fin K), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∫ y, applyDirections (determinantDirections σ).reverse h y
        ∂Measure.pi (ν ∘ σ.symm)

theorem norm_permSign_real {K : ℕ} (σ : Equiv.Perm (Fin K)) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The determinant expansion is uniformly bounded by finitely many
Schwartz seminorms of the mixed derivatives of the weighted test. The
bound holds even when the scalar marginals have atoms. -/
theorem norm_weakSplineDeterminant_le {K : ℕ} (ν : Fin K → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h : 𝓢(Fin K → ℝ, ℝ)) :
    ‖weakSplineDeterminant ν h‖ ≤
      ‖fullDeterminantPrefactor K‖ *
        ∑ σ : Equiv.Perm (Fin K),
          SchwartzMap.seminorm ℝ 0 0 (applyDirections (determinantDirections σ).reverse h) := by
  rw [weakSplineDeterminant, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  letI (i : Fin K) : IsProbabilityMeasure ((ν ∘ σ.symm) i) := inferInstanceAs
    (IsProbabilityMeasure (ν (σ.symm i)))
  rw [norm_mul, norm_permSign_real, one_mul]
  have hbound := norm_integral_le_of_norm_le_const
    (μ := Measure.pi (ν ∘ σ.symm))
    (Eventually.of_forall (SchwartzMap.norm_le_seminorm
      (𝕜 := ℝ) (applyDirections (determinantDirections σ).reverse h)))
  simpa using hbound

end ISDE.Approximation
