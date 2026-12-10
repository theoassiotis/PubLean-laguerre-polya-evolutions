module

public import OrbitalBeta.Foundations.OVApproximation
public import OrbitalBeta.Foundations.OVPowerSumsConverse

/-! Uniqueness of boundary parameters from all positive power statistics.
The argument uses the checked deterministic O-V criterion and approximations. -/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace OrbitalBeta.Foundations
open Draft

def interleaveRows (a b : Draft.Array) : Draft.Array :=
  fun n => if n % 2 = 0 then a n else b n

lemma statisticCoordinates_eq_of_row_eq (a b : Draft.Array) (n : ℕ) (h : a n = b n) :
    statisticCoordinates a n = statisticCoordinates b n := by
  apply Prod.ext
  · funext k
    simp only [statisticCoordinates, alphaPlusAt, h]
  apply Prod.ext
  · funext k
    simp only [statisticCoordinates, alphaMinusAt, h]
  apply Prod.ext
  · simp only [statisticCoordinates, gamma1At, h]
  · simp only [statisticCoordinates, deltaAt, h]

private lemma tendsto_even_indices : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  exact eventually_atTop.mpr ⟨N, fun n hn => by omega⟩

private lemma tendsto_odd_indices : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  exact eventually_atTop.mpr ⟨N, fun n hn => by omega⟩

/-- Two existing O-V limits agreeing in all positive power sums agree in Omega. -/
theorem omega_eq_of_powerSums_of_approximations (ω η : Omega) (a b : Draft.Array)
    (ha : OVLimit a ω) (hb : OVLimit b η)
    (heq : ∀ p : ℕ, 0 < p → boundaryPowerSum ω p = boundaryPowerSum η p) : ω = η := by
  let c := interleaveRows a b
  have hc : PowerSumsConverge c := by
    intro p hp
    have hfa := tendsto_normalizedPowerSum_of_ovLimit ha hp
    have hfb := tendsto_normalizedPowerSum_of_ovLimit hb hp
    rw [← heq p hp] at hfb
    refine ⟨boundaryPowerSum ω p, ?_⟩
    have h := hfa.if' (p := fun n : ℕ => n % 2 = 0) hfb
    convert h using 1
    funext n
    dsimp [c, normalizedPowerSum, interleaveRows]
    split <;> rfl
  obtain ⟨ζ,hζ⟩ := hasOVLimit_of_powerSumsConverge hc
  have hca (n : ℕ) : statisticCoordinates c (2*n) = statisticCoordinates a (2*n) := by
    apply statisticCoordinates_eq_of_row_eq
    simp [c, interleaveRows]
  have hcb (n : ℕ) : statisticCoordinates c (2*n+1) = statisticCoordinates b (2*n+1) := by
    apply statisticCoordinates_eq_of_row_eq
    simp [c, interleaveRows, Nat.add_mod]
  have hζc := (ovLimit_iff_tendsto_statisticCoordinates.mp hζ)
  have hω : ω.deltaCoordinates = ζ.deltaCoordinates := by
    apply tendsto_nhds_unique
      ((ovLimit_iff_tendsto_statisticCoordinates.mp ha).comp tendsto_even_indices)
    simpa only [Function.comp_def, hca] using hζc.comp tendsto_even_indices
  have hη : η.deltaCoordinates = ζ.deltaCoordinates := by
    apply tendsto_nhds_unique
      ((ovLimit_iff_tendsto_statisticCoordinates.mp hb).comp tendsto_odd_indices)
    simpa only [Function.comp_def, hcb] using hζc.comp tendsto_odd_indices
  exact deltaCoordinates_injective (hω.trans hη.symm)

/-- All positive integral boundary power sums determine the entire parameter. -/
theorem boundaryPowerSums_injective (ω η : Omega)
    (h : ∀ p : ℕ, 0 < p → boundaryPowerSum ω p = boundaryPowerSum η p) : ω = η := by
  obtain ⟨a,ha⟩ := exists_ovLimit ω
  obtain ⟨b,hb⟩ := exists_ovLimit η
  exact omega_eq_of_powerSums_of_approximations ω η a b ha hb h

end OrbitalBeta.Foundations
