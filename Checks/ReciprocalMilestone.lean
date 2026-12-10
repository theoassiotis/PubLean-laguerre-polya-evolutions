import LaguerrePolyaEvolutions

open Filter MeasureTheory
open GLNSpde.Draft LaguerrePolyaEvolutions
open scoped Topology

example (g : EPlus) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, 0 ≤ x) ∧
      (∫ x, x ∂ν) = positiveGamma g ∧
      ∀ s : ℝ, 0 ≤ s → positiveProbe g s = ∫ x, Real.exp (-s * x) ∂ν :=
  exists_positiveProbe_laplace g

example (g : EPlus) (m : ℕ) (s : ℝ) (hs : 0 < s) :
    |iteratedDeriv m (positiveProbe g) s| ≤ ((m : ℝ) / (Real.exp 1 * s)) ^ m :=
  norm_iteratedDeriv_positiveProbe_le g m hs

example (g : E) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧
      (∫ x, x ∂ν) = signedGamma g ∧
      (∫ x, (x - signedGamma g) ^ 2 ∂ν) = signedDelta g ∧
      ∀ u : ℝ, signedProbe g u = ∫ x, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) ∂ν :=
  exists_signedProbe_characteristic g

example (g : E) (u : ℝ) :
    signedProbe g (-u) = star (signedProbe g u) ∧
      ‖signedProbe g u‖ ^ 2 ≤ (1 + signedDelta g * u ^ 2)⁻¹ :=
  ⟨signedProbe_neg g u, norm_signedProbe_sq_le g u⟩

example (θ : ℝ) {n : ℕ} (s : StrictPositiveIncreasing n) :
    ∃ μ : PathLaw (Fin n → ℝ), startsAt μ s.val ∧
      solvesSDE μ (fun y i => y i) (fun y i => y i)
        (fun y i => θ / 2 * y i + ∑ j ∈ Finset.univ.erase i, y i * y j / (y i - y j)) ∧
      (∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))),
        ∀ t : Time, StrictMono (p t) ∧ ∀ i, 0 < p t i) :=
  lemma3_1_positive θ s

example : MeasurableEmbedding positiveRationalProbes := measurableEmbedding_positiveRationalProbes
example : MeasurableEmbedding signedRationalProbes := measurableEmbedding_signedRationalProbes

#print axioms signed_eval
#print axioms positiveProbe_laplace
#print axioms norm_iteratedDeriv_positiveProbe_le
#print axioms signedProbe_characteristic
#print axioms signedProbe_derivative_bounds
#print axioms signedProbe_neg
#print axioms norm_signedProbe_sq_le
#print axioms lemma3_1_positive
#print axioms positiveDualLaw_compact_nonexit
#print axioms measurableEmbedding_positiveRationalProbes
#print axioms measurableEmbedding_signedRationalProbes
