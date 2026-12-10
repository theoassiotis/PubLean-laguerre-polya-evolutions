module

public import LaguerrePolyaEvolutions.ProductProbes
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-! Proposition 3.5: the finite rational product probes determine probability measures.

The proof uses Mathlib's finite-measure determination theorem for a point-separating
star subalgebra of bounded continuous functions. Its checked bounded-function approximation
argument supplies the same determination step as the functional monotone-class argument in the
paper. No change of the tested rational product class is made. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set BoundedContinuousFunction
open scoped BigOperators ComplexConjugate Pointwise Topology

namespace LaguerrePolyaEvolutions

/-- A conjugation-stable, separating family of bounded continuous scalar functions determines
finite Borel measures through all its finite products, including repeated coordinates. -/
theorem measure_eq_of_finite_products {X ι 𝕜 : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [RCLike 𝕜]
    (v : ι → X →ᵇ 𝕜) (hsep : Function.Injective (fun x : X => fun i => v i x))
    (hstar : ∀ i, ∃ j, star (v i) = v j)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hprod : ∀ (n : ℕ) (q : Fin n → ι),
      (∫ x, (∏ i, v (q i)) x ∂μ) = ∫ x, (∏ i, v (q i)) x ∂ν) : μ = ν := by
  let S : Set (X →ᵇ 𝕜) := range v
  let A : StarSubalgebra 𝕜 (X →ᵇ 𝕜) := StarAlgebra.adjoin 𝕜 S
  have hstarS : star S ⊆ S := by
    intro f hf
    obtain ⟨i, hi⟩ := (Set.mem_star.mp hf : star f ∈ range v)
    obtain ⟨j, hj⟩ := hstar i
    exact ⟨j, by rw [← hj, hi, star_star]⟩
  have hunion : S ∪ star S = S := union_eq_left.mpr hstarS
  have hrepr {f : X →ᵇ 𝕜} (hf : f ∈ Submonoid.closure S) :
      ∃ l : List ι, (l.map v).prod = f := by
    induction hf using Submonoid.closure_induction with
    | mem f hf =>
      obtain ⟨i, rfl⟩ := hf
      exact ⟨[i], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul f g hf hg ihf ihg =>
      obtain ⟨l, rfl⟩ := ihf
      obtain ⟨m, rfl⟩ := ihg
      exact ⟨l ++ m, by simp⟩
  have hA : (A.map (BoundedContinuousFunction.toContinuousMapStarₐ 𝕜)).SeparatesPoints := by
    intro x y hxy
    have hex : ∃ i, v i x ≠ v i y := by
      contrapose! hxy
      exact hsep (funext hxy)
    obtain ⟨i, hi⟩ := hex
    use (v i).toContinuousMap
    simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
      SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
    exact ⟨⟨v i, StarAlgebra.subset_adjoin 𝕜 S ⟨i, rfl⟩, rfl⟩, hi⟩
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish hA
  intro f hf
  have hfspan : f ∈ Submodule.span 𝕜 (Submonoid.closure S : Set (X →ᵇ 𝕜)) := by
    change f ∈ A.toSubalgebra.toSubmodule at hf
    rwa [show A.toSubalgebra.toSubmodule = Submodule.span 𝕜 (Submonoid.closure S : Set (X →ᵇ 𝕜)) by
      dsimp [A]; rw [StarAlgebra.adjoin_eq_span, hunion]] at hf
  clear hf
  induction hfspan using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, rfl⟩ := hrepr hf
    simpa only [Fin.prod_univ_fun_getElem] using hprod l.length (fun i => l[i.1])
  | zero => simp
  | add f g hf hg ihf ihg =>
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
    rw [integral_add (f.integrable μ) (g.integrable μ),
      integral_add (f.integrable ν) (g.integrable ν), ihf, ihg]
  | smul c f hf ih =>
    simp only [BoundedContinuousFunction.coe_smul, integral_smul, ih]

/-- A positive rational probe, viewed as a bounded continuous real function. -/
def boundedPositiveRationalProbe (q : PositiveRational) : EPlus →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun g => positiveRationalProbes g q,
      continuous_positiveProbe (q.1 : ℝ) (Rat.cast_nonneg.mpr q.2.le)⟩ 2 (by
        intro f g
        have hq : 0 ≤ (q.1 : ℝ) := Rat.cast_nonneg.mpr q.2.le
        calc
          _ ≤ ‖positiveProbe f (q.1 : ℝ)‖ + ‖positiveProbe g (q.1 : ℝ)‖ :=
            dist_le_norm_add_norm _ _
          _ ≤ 2 := by
            rw [Real.norm_of_nonneg (positiveProbe_pos f _ hq).le,
              Real.norm_of_nonneg (positiveProbe_pos g _ hq).le]
            linarith [positiveProbe_le_one f _ hq, positiveProbe_le_one g _ hq])

/-- A nonzero rational signed probe, viewed as a bounded continuous complex function. -/
def boundedSignedRationalProbe (q : NonzeroRational) : E →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun g => signedRationalProbes g q, continuous_signedProbe (q.1 : ℝ)⟩ 2 (by
      intro f g
      change dist (signedProbe f (q.1 : ℝ)) (signedProbe g (q.1 : ℝ)) ≤ 2
      calc
        _ ≤ ‖signedProbe f (q.1 : ℝ)‖ + ‖signedProbe g (q.1 : ℝ)‖ := dist_le_norm_add_norm _ _
        _ ≤ 1 + 1 := add_le_add (norm_signedProbe_le_one f _) (norm_signedProbe_le_one g _)
        _ = 2 := by norm_num)

@[simp] theorem boundedPositiveRationalProbe_apply (q : PositiveRational) (g : EPlus) :
    boundedPositiveRationalProbe q g = positiveProbe g (q.1 : ℝ) := rfl

@[simp] theorem boundedSignedRationalProbe_apply (q : NonzeroRational) (g : E) :
    boundedSignedRationalProbe q g = signedProbe g (q.1 : ℝ) := rfl

/-- Proposition 3.5 for the positive class: the exact finite product tests at positive rational
arguments determine the finite measure. Coordinates may repeat. -/
theorem positiveMeasure_eq_of_rational_product_integrals
    {μ ν : Measure EPlus} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (n : ℕ) (q : Fin n → PositiveRational),
      (∫ g, positiveProductProbe g (fun i => ((q i).1 : ℝ)) ∂μ) =
        ∫ g, positiveProductProbe g (fun i => ((q i).1 : ℝ)) ∂ν) : μ = ν := by
  apply measure_eq_of_finite_products boundedPositiveRationalProbe
  · intro f g hfg
    exact injective_positiveRationalProbes hfg
  · intro q
    refine ⟨q, BoundedContinuousFunction.ext fun g => ?_⟩
    simp
  · intro n q
    simpa only [BoundedContinuousFunction.prod_apply, boundedPositiveRationalProbe_apply,
      positiveProductProbe] using h n q

/-- Proposition 3.5 for the signed class: the exact finite product tests at nonzero rational
arguments determine the finite measure. Coordinates may repeat and have either sign. -/
theorem signedMeasure_eq_of_rational_product_integrals
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (n : ℕ) (q : Fin n → NonzeroRational),
      (∫ g, signedProductProbe g (fun i => ((q i).1 : ℝ)) ∂μ) =
        ∫ g, signedProductProbe g (fun i => ((q i).1 : ℝ)) ∂ν) : μ = ν := by
  apply measure_eq_of_finite_products boundedSignedRationalProbe
  · intro f g hfg
    exact injective_signedRationalProbes hfg
  · intro q
    let qneg : NonzeroRational := ⟨-q.1, neg_ne_zero.mpr q.2⟩
    refine ⟨qneg, BoundedContinuousFunction.ext fun g => ?_⟩
    change star (signedProbe g (q.1 : ℝ)) = signedProbe g ((-q.1 : ℚ) : ℝ)
    rw [Rat.cast_neg, signedProbe_neg]
  · intro n q
    simpa only [BoundedContinuousFunction.prod_apply, boundedSignedRationalProbe_apply,
      signedProductProbe] using h n q

end LaguerrePolyaEvolutions
