module

public import LaguerrePolyaEvolutions.CompensatedIncrements
public import LaguerrePolyaEvolutions.MartingaleFiniteVariationProduct
public import LaguerreEvolution.Internal.ShiftedMartingaleWeights

/-! The left-point martingale terms in a finite Taylor sum have zero expectation
against every test event of the original filtration at the initial grid time. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft
open LaguerreGeneral.Internal LaguerreGeneral.Internal.ItoTimeShift

/-- On a time interval starting at `r`, the centered martingale coordinates
have the centered cross compensator, with past σ-algebras `F (r + t)`. -/
theorem martingale_shifted_compensated_product
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {M N B : Process Ω ℝ}
    (hM : Martingale M F P) (hN : Martingale N F P)
    (hMN : Martingale (fun t => M t * N t - B t) F P) (r : Time)
    {C D : ℝ} (hMr : ∀ ω, ‖M r ω‖ ≤ C) (hNr : ∀ ω, ‖N r ω‖ ≤ D) :
    Martingale (fun t ω => (M (r + t) ω - M r ω) * (N (r + t) ω - N r ω) -
      (B (r + t) ω - B r ω)) (shiftedFiltration F r) P := by
  have hMa : StronglyMeasurable[shiftedFiltration F r 0] (M r) := by
    change StronglyMeasurable[F (r + 0)] (M r)
    rw [add_zero]
    exact hM.stronglyMeasurable r
  have hNa : StronglyMeasurable[shiftedFiltration F r 0] (N r) := by
    change StronglyMeasurable[F (r + 0)] (N r)
    rw [add_zero]
    exact hN.stronglyMeasurable r
  have hl := martingale_mul_initial (martingale_deterministic_shift_increment F N hN r) (M r) hMa hMr
  have hr := martingale_mul_initial (martingale_deterministic_shift_increment F M hM r) (N r) hNa hNr
  have hc := martingale_deterministic_shift_increment F _ hMN r
  convert (hc.sub hl).sub hr using 1
  funext t ω
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

/-- Predictable weights preserve the zero original-event means of the
increments on any monotone deterministic grid. -/
theorem setIntegral_weighted_martingale_mesh_eq_zero
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration Time m} {M : Process Ω ℝ} (hM : Martingale M F P)
    (τ : ℕ → Time) (hτ : Monotone τ) (n : ℕ) (W : ℕ → Ω → ℝ)
    (hW : ∀ j, StronglyMeasurable[F (τ j)] (W j))
    (hi : ∀ j ∈ Finset.range n, Integrable (W j * (M (τ (j + 1)) - M (τ j))) P)
    {A : Set Ω} (hA : MeasurableSet[F (τ 0)] A) :
    (∫ ω in A, ∑ j ∈ Finset.range n, W j ω * (M (τ (j + 1)) ω - M (τ j) ω) ∂P) = 0 := by
  let V (j : ℕ) : Ω → ℝ := W j * (M (τ (j + 1)) - M (τ j))
  have hz (j : ℕ) (hj : j ∈ Finset.range n) :
      condExp (F (τ j)) P (V j) =ᵐ[P] 0 := by
    have hΔ := (hM.integrable (τ (j + 1))).sub (hM.integrable (τ j))
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hW j) (hi j hj) hΔ,
      condExp_increment_zero hM (hτ (Nat.le_succ j))] with ω hp h0
    simp only [Pi.mul_apply, Pi.zero_apply] at hp h0 ⊢
    rw [hp, h0, mul_zero]
  change (∫ ω in A, ∑ j ∈ Finset.range n, V j ω ∂P) = 0
  rw [integral_finsetSum _ (fun j hj => (hi j hj).integrableOn)]
  apply Finset.sum_eq_zero
  intro j hj
  have hAj : MeasurableSet[F (τ j)] A := F.mono (hτ (Nat.zero_le j)) A hA
  rw [← setIntegral_condExp (F.le (τ j)) (hi j hj) hAj]
  exact (integral_congr_ae (ae_restrict_of_ae (hz j hj))).trans (by simp)

/-- The compensated cross increments have the same zero-mean event test,
using (8) on the original filtration. -/
theorem setIntegral_weighted_compensated_cross_mesh_eq_zero
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration Time m} {M N B : Process Ω ℝ}
    (hM : Martingale M F P) (hN : Martingale N F P)
    (hMN : Martingale (fun t => M t * N t - B t) F P)
    (τ : ℕ → Time) (hτ : Monotone τ) (n : ℕ) (W : ℕ → Ω → ℝ)
    (hW : ∀ j, StronglyMeasurable[F (τ j)] (W j))
    (hprod : ∀ s t : Time, Integrable (M s * N t) P)
    (hU : ∀ j, Integrable ((M (τ (j + 1)) - M (τ j)) * (N (τ (j + 1)) - N (τ j))) P)
    (hi : ∀ j ∈ Finset.range n, Integrable (W j *
      ((M (τ (j + 1)) - M (τ j)) * (N (τ (j + 1)) - N (τ j)) -
        (B (τ (j + 1)) - B (τ j)))) P)
    {A : Set Ω} (hA : MeasurableSet[F (τ 0)] A) :
    (∫ ω in A, ∑ j ∈ Finset.range n, W j ω *
      ((M (τ (j + 1)) ω - M (τ j) ω) * (N (τ (j + 1)) ω - N (τ j) ω) -
        (B (τ (j + 1)) ω - B (τ j) ω)) ∂P) = 0 := by
  let U (j : ℕ) := (M (τ (j + 1)) - M (τ j)) * (N (τ (j + 1)) - N (τ j))
  let ΔB (j : ℕ) := B (τ (j + 1)) - B (τ j)
  let V (j : ℕ) := W j * (U j - ΔB j)
  have hBi (t : Time) : Integrable (B t) P := by
    rw [show B t = M t * N t - (M t * N t - B t) from by abel]
    exact (hprod t t).sub (hMN.integrable t)
  have hz (j : ℕ) (hj : j ∈ Finset.range n) : condExp (F (τ j)) P (V j) =ᵐ[P] 0 := by
    have hb : Integrable (ΔB j) P := (hBi _).sub (hBi _)
    have hc := condExp_mul_increments_eq_compensator hM hN hMN (hτ (Nat.le_succ j))
      (fun u _ v _ => hprod u v)
    have hzero : condExp (F (τ j)) P (U j - ΔB j) =ᵐ[P] 0 := by
      filter_upwards [condExp_sub (hU j) hb (F (τ j)), hc] with ω hr he
      simp only [Pi.sub_apply, Pi.zero_apply] at hr ⊢
      rw [hr]
      exact sub_eq_zero.mpr he
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hW j) (hi j hj) ((hU j).sub hb), hzero]
      with ω he h0
    simp only [Pi.mul_apply, Pi.zero_apply] at he h0 ⊢
    rw [he, h0, mul_zero]
  change (∫ ω in A, ∑ j ∈ Finset.range n, V j ω ∂P) = 0
  rw [integral_finsetSum _ (fun j hj => (hi j hj).integrableOn)]
  apply Finset.sum_eq_zero
  intro j hj
  have hAj : MeasurableSet[F (τ j)] A := F.mono (hτ (Nat.zero_le j)) A hA
  rw [← setIntegral_condExp (F.le (τ j)) (hi j hj) hAj]
  exact (integral_congr_ae (ae_restrict_of_ae (hz j hj))).trans (by simp)

end LaguerrePolyaEvolutions
