module

public import LaguerrePolyaEvolutions.ConditionalUniqueness
public import LaguerrePolyaEvolutions.DualExpectations

/-! The chamber form of Proposition 3.3 and its route to Theorem 1.2.
The local stochastic proof of the chamber identities is a separate obligation. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

/-- Equation (41), tested on every event of the solution's original past. -/
def PositiveChamberDuality (θ : ℝ) (κ : PositiveBranch) : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path EPlus), WeakSolution Subtype.val (positiveDrift θ κ) Q P F X →
    ∀ (n : ℕ), 0 < n → ∀ (s : StrictPositiveIncreasing n) (r t : Time), r ≤ t →
      ∀ {A : Set Ω}, MeasurableSet[F r] A →
        (∫ ω in A, positiveProductProbe (X ω t) s.1 ∂(P : Measure Ω)) =
          ∫ ω in A, positiveDualAction θ κ s (t - r) (X ω r) ∂(P : Measure Ω)

/-- Equation (42) for the specified signed finite-dual laws, with the original
past on the left and the independent signed expectation on the right. -/
def SignedChamberDuality (a b : ℝ) (L : SignedDualLawFamily a) : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Filtration Time m)
    (X : Ω → Path E), WeakSolution Subtype.val (signedDrift a b) QHP P F X →
    ∀ (n : ℕ) (hn : 0 < n) (ℓ : Fin (n + 1)) (u : Fin n → ℝ)
      (hu : u ∈ signedDualChamber ℓ) (r t : Time), r ≤ t →
      ∀ {A : Set Ω}, MeasurableSet[F r] A →
        (∫ ω in A, signedProductProbe (X ω t) u ∂(P : Measure Ω)) =
          ∫ ω in A, signedDualAction b (L.law hn ℓ u hu) (t - r) (X ω r) ∂(P : Measure Ω)

/-- Reordering and the empty product extend (41) to all distinct positive rational inputs. -/
theorem PositiveChamberDuality.toRational {θ : ℝ} {κ : PositiveBranch}
    (h : PositiveChamberDuality θ κ) :
    DistinctProbeTestDuality Subtype.val (positiveDrift θ κ) Q positiveRationalProduct
      (fun T _ q => positiveRationalDualAction θ κ q.1 q.2 T) := by
  intro Ω m P F X hX r t hrt A hA n q
  by_cases hn : 0 < n
  · simpa only [positiveRationalDualAction, ite_eq_left hn, positiveRationalProduct,
      positiveProductProbe_sortedPositiveStart] using
      h P F X hX n hn (sortedPositiveStart q.1 q.2) r t hrt hA
  · have hzero : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp [positiveRationalProduct, positiveProductProbe, positiveRationalDualAction]

/-- Reordering and the empty product extend (42) to all distinct nonzero rational inputs. -/
theorem SignedChamberDuality.toRational {a b : ℝ} {L : SignedDualLawFamily a}
    (h : SignedChamberDuality a b L) :
    DistinctProbeTestDuality Subtype.val (signedDrift a b) QHP signedRationalProduct
      (fun T _ q => signedRationalDualAction a b L q.1 q.2 T) := by
  intro Ω m P F X hX r t hrt A hA n q
  by_cases hn : 0 < n
  · simpa only [signedRationalDualAction, dite_eq_left hn, signedRationalProduct,
      signedProductProbe_sortedSignedStart] using
      h P F X hX n hn (sortedSignedChamber q.1 q.2) (sortedSignedStart q.1)
        (sortedSignedStart_mem q.1 q.2) r t hrt hA
  · have hzero : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp [signedRationalProduct, signedProductProbe, signedRationalDualAction]

/-- Theorem 1.2 follows from the two chamber duality identities and deterministic-start weak
existence for all three martingale problems. The finite signed law family is explicit. -/
theorem theorem1_2_of_chamberDuality
    (hEpos : ∀ (θ : ℝ) (κ : PositiveBranch) (g : EPlus),
      ∃ μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift θ κ) Q g μ)
    (hEsigned : ∀ (a b : ℝ) (g : E),
      ∃ μ : PathLaw E, AdmitsLaw Subtype.val (signedDrift a b) QHP g μ)
    (hDpos : ∀ θ κ, PositiveChamberDuality θ κ)
    (hDsigned : ∀ a b, ∃ L : SignedDualLawFamily a, SignedChamberDuality a b L) : theorem1_2 := by
  apply theorem1_2_of_weakExistence_and_distinct_duality hEpos hEsigned
  · intro θ κ
    exact ⟨fun T _ q => positiveRationalDualAction θ κ q.1 q.2 T,
      fun T _ q => (continuous_positiveRationalDualAction θ κ q.1 q.2 T).measurable,
      PositiveChamberDuality.toRational (hDpos θ κ)⟩
  · intro a b
    obtain ⟨L, hL⟩ := hDsigned a b
    exact ⟨fun T _ q => signedRationalDualAction a b L q.1 q.2 T,
      fun T _ q => (continuous_signedRationalDualAction a b L q.1 q.2 T).measurable,
      SignedChamberDuality.toRational hL⟩

end LaguerrePolyaEvolutions
