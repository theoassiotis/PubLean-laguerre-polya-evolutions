module

public import GLNSpde.Finite.RiderValkoIto
public import GLNSpde.Stochastic.ZeroOccupation
import MatrixBougerol.FiniteDriverDifferenceEnergy

/-! Nonzero ties have time-null occupation in the finite Rider–Valkó SDE. This is
the boundary input needed for the paired polynomial drift, and allows
repeated zeros. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
open LaguerreGeneral.Internal

namespace GLNSpde

open Draft

/-- A finite Rider–Valkó SDE realization has distinct nonzero coordinates at
Lebesgue-almost every time on almost every sample. -/
theorem finiteRV_nonzero_ties_time_null
    {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Fin n → Ω → Path ℝ} (hB : isBrownianFamily P F B)
    (ν : ℝ) (X : Process Ω (Fin n → ℝ)) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => rvFiniteDrift ν (X r.toNNReal ω) i) volume s t)
    (hXI : ∀ i T, (fun ω => X T ω i - X 0 ω i -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), rvFiniteDrift ν (X r.toNNReal ω) i) =ᵐ[P]
      (fun ω => ∑ j, driverIto hB j (diagonalDiffusion X i j)
        (diagonalDiffusion_adapted hXa i j) (diagonalDiffusion_continuous hXc i j) T ω))
    (T : Time) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ i j, i ≠ j → X r.toNNReal ω i = X r.toNNReal ω j → X r.toNNReal ω i = 0 := by
  have hpair (i j : Fin n) : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      i ≠ j → X r.toNNReal ω i = X r.toNNReal ω j → X r.toNNReal ω i = 0 := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (h hij).elim
    let U : Process Ω ℝ := fun t ω => X t ω i - X t ω j
    let A : Process Ω ℝ := fun t ω => rvFiniteDrift ν (X t ω) i - rvFiniteDrift ν (X t ω) j
    let D (k : Fin n) : Process Ω ℝ := fun t ω =>
      diagonalDiffusion X i k t ω - diagonalDiffusion X j k t ω
    have hU (k : Fin n) (t : Time) : StronglyMeasurable[F t] (fun ω => X t ω k) :=
      (continuous_apply k).comp_stronglyMeasurable (hXa t)
    have hUa : StronglyAdapted F U := fun t => (hU i t).sub (hU j t)
    have hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := hXc.mono fun _ h =>
      ((continuous_apply i).comp h).sub ((continuous_apply j).comp h)
    have hAa : ∀ᵐ ω ∂P, ∀ s t : ℝ, IntervalIntegrable (fun r => A r.toNNReal ω) volume s t := by
      filter_upwards [ha i, ha j] with ω hi hj s t
      exact (hi s t).sub (hj s t)
    have hDa (k : Fin n) : StronglyAdapted F (D k) := fun t =>
      (diagonalDiffusion_adapted hXa i k t).sub (diagonalDiffusion_adapted hXa j k t)
    have hDc (k : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => D k t ω) :=
      ((diagonalDiffusion_continuous hXc i k).and (diagonalDiffusion_continuous hXc j k))
        |>.mono (fun _ h => h.1.sub h.2)
    have hDr (k : Fin n) := MatrixBougerol.FiniteDriverDifferenceEnergy.continuousLocalIto_sub
      (hB.2.2.1 k) F (isBrownianFamily_stronglyAdapted hB k) (isBrownianFamily_increment_indep hB k)
      (diagonalDiffusion X i k) (diagonalDiffusion X j k)
      (diagonalDiffusion_adapted hXa i k) (diagonalDiffusion_adapted hXa j k)
      (diagonalDiffusion_continuous hXc i k) (diagonalDiffusion_continuous hXc j k)
    have hUI (S : Time) :
        (fun ω => U S ω - U 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), A r.toNNReal ω) =ᵐ[P]
          (fun ω => ∑ j, driverIto hB j (D j) (hDa j) (hDc j) S ω) := by
      filter_upwards [hXI i S, hXI j S, ha i, ha j, ae_all_iff.mpr hDr] with ω hi hj hia hja hd
      have hd' (k : Fin n) :
          driverIto hB k (D k) (hDa k) (hDc k) S ω =
            driverIto hB k (diagonalDiffusion X i k) (diagonalDiffusion_adapted hXa i k)
              (diagonalDiffusion_continuous hXc i k) S ω -
            driverIto hB k (diagonalDiffusion X j k) (diagonalDiffusion_adapted hXa j k)
              (diagonalDiffusion_continuous hXc j k) S ω := hd k S
      dsimp only [U, A]
      rw [integral_sub ((intervalIntegrable_iff_integrableOn_Ioc_of_le S.coe_nonneg).mp (hia 0 S))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le S.coe_nonneg).mp (hja 0 S))]
      simp_rw [hd', Finset.sum_sub_distrib]
      linarith only [hi, hj]
    have hz := zero_occupation_of_scalarIto hB U A hUa hUc hAa D hDa hDc hUI T
    filter_upwards [hz] with ω hω
    filter_upwards [hω] with r hr _ he
    have hs := hr (sub_eq_zero.mpr he)
    have hi : D i r.toNNReal ω = X r.toNNReal ω i := by
      simp [D, diagonalDiffusion, hij]
    have hb : (D i r.toNNReal ω) ^ 2 ≤ ∑ k, (D k r.toNNReal ω) ^ 2 :=
      Finset.single_le_sum (f := fun k => (D k r.toNNReal ω) ^ 2)
        (fun k _ => sq_nonneg (D k r.toNNReal ω)) (Finset.mem_univ i)
    rw [hi, hs] at hb
    by_contra h
    exact (not_le_of_gt (sq_pos_of_ne_zero h)) hb
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hpair i)] with ω hω
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr (hω i)

end GLNSpde
