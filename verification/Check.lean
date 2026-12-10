import ComparatorChecks.Solution

/-! Proofs of the Comparator targets from the checked formalisation. -/

open Filter MeasureTheory ProbabilityTheory
open GLNSpde.Draft LaguerrePolyaEvolutions
open scoped NNReal Topology

namespace ReleaseChecks

example :
    (∀ (θ : ℝ) (κ : PositiveBranch) (g : EPlus),
      ∃! μ : ProbabilityMeasure (Path EPlus),
        AdmitsLaw Subtype.val (positiveDrift θ κ) Q g μ) ∧
    (∀ (a b : ℝ) (g : E),
      ∃! μ : ProbabilityMeasure (Path E),
        AdmitsLaw Subtype.val (signedDrift a b) (fun f z w => 2 * Q f z w) g μ) :=
  theorem1_2_proved

example :
    ∀ (ξ : ProbabilityMeasure LinePath), IsAhnEnsembleLaw ξ →
      ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
      ∀ (P : ProbabilityMeasure Ω) (F : Filtration Time m) (X : Ω → Path EPlus),
        WeakSolution Subtype.val (positiveDrift 0 .gl) Q P F X →
        (∀ᵐ ω ∂(P : Measure Ω), ∀ z : ℂ, (X ω 0).1.1 z = Complex.exp (-z)) →
        ∃ roots logs : Ω → C(Set.Ioi (0 : Time), ℕ → ℝ),
          Measurable roots ∧ Measurable logs ∧
          (∀ᵐ ω ∂(P : Measure Ω), ∀ t : Set.Ioi (0 : Time),
            (Monotone (roots ω t) ∧ (∀ i, 0 < roots ω t i) ∧
              ∀ x : ℝ, 0 < x → {i : ℕ | roots ω t i = x}.encard =
                analyticOrderAt ((X ω t.1).1 : ℂ → ℂ) (x : ℂ)) ∧
            ∀ i, logs ω t i = -Real.log (roots ω t i)) ∧
          (P : Measure Ω).map logs = (ξ : Measure LinePath) :=
  corollary1_4_proved

example :
    ∃ ξ : ProbabilityMeasure C(Set.Ioi (0 : Time), ℕ → ℝ),
      ∃ μ : (n : ℕ) → PathLaw (Fin (n + 1) → ℝ),
        (∀ n, ∃ matrixLaw : PathLaw (ComplexMatrix (n + 1)),
          startsAt matrixLaw 1 ∧ solvesGLMatrix 0 matrixLaw ∧
          graphLaw
            (fun (Y : Path (ComplexMatrix (n + 1))) (p : Path (Fin (n + 1) → ℝ)) =>
              ∀ t : Time, ∃ x : WPlus (n + 1),
                squaredSingularValues (Y (t / 4)) x ∧ (∀ i, 0 < x.1 i) ∧
                ∀ i, p t i = Real.log (x.1 i) - ((n + 1 : ℕ) : ℝ) * (t : ℝ) / 2 -
                  Real.log ((n + 1 : ℕ) : ℝ))
            matrixLaw (μ n)) ∧
        ∀ (k : ℕ) (ε T : Time) (hε : 0 < ε), ε < T →
          Tendsto (fun n : ℕ => (μ (k + n)).map
            (restrictFinite ε T (k := k + 1) (by omega))) atTop
            (𝓝 (ξ.map (restrictInfinite (k := k + 1) hε))) :=
  ahnEnsembleExists_proved

end ReleaseChecks



#print axioms PaperComparator.theorem1_2
#print axioms PaperComparator.corollary1_4
#print axioms PaperComparator.ahnEnsembleExists
