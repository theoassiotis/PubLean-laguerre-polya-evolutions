module

public import GLNSpde.Finite.TraceLaw

/-! A nonnegative finite sum of canonical local integrals started at zero
vanishes. Its localization uses a supplied continuous path control. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open LaguerreGeneral.Internal

namespace GLNSpde

open Draft

private theorem zeroTail_martingale_sum {Ω ι : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time (inferInstance : MeasurableSpace Ω)}
    [Fintype ι] (I : ι → Process Ω ℝ) (hI : ∀ j, Martingale (I j) F P) :
    Martingale (fun t ω => ∑ j, I j t ω) F P := by
  classical
  have h (s : Finset ι) : Martingale (fun t ω => ∑ j ∈ s, I j t ω) F P := by
    induction s using Finset.induction_on with
    | empty =>
      convert martingale_zero ℝ F P using 1
      funext t ω
      simp only [Finset.sum_empty, Pi.zero_apply]
    | insert i s hi ih =>
      convert (hI i).add ih using 1
      funext t ω
      simp only [Finset.sum_insert hi, Pi.add_apply]
  exact h Finset.univ

/-- A nonnegative sum of canonical local integrals is absorbed at its zero
initial value. The localization is tied to the original filtration and
original Brownian drivers. -/
theorem finiteItoSum_eq_zero_of_nonneg
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {n : ℕ} {B : Fin n → Ω → Path ℝ}
    (hB : isBrownianFamily P F B) (K : Fin n → Process Ω ℝ)
    (hKa : ∀ j, StronglyAdapted F (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hnonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ ∑ j, driverIto hB j (K j) (hKa j) (hKc j) t ω)
    (τ : ℕ → Ω → Time)
    (hτ : ∀ k, IsStoppingTime F (fun ω => (τ k ω : WithTop Time)))
    (hbound : ∀ k, ∃ N : ℕ, ∀ᵐ ω ∂P, 0 < τ k ω →
      ∀ j t, t ≤ τ k ω → ‖K j t ω‖ ≤ (N : ℝ))
    (hexhaust : ∀ ω (t : Time), ∀ᶠ k in atTop, t ≤ τ k ω) :
    ∀ᵐ ω ∂P, ∀ t, (∑ j, driverIto hB j (K j) (hKa j) (hKc j) t ω) = 0 := by
  classical
  have hspec (j : Fin n) := continuousLocalIto_spec (hB.2.2.1 j) F
    (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j)
    (K j) (hKa j) (hKc j)
  choose I hI hprefix using fun j => (hspec j).2.2
  have hI0 (j : Fin n) (N : ℕ) : ∀ᵐ ω ∂P, I j N 0 ω = 0 := by
    obtain ⟨H, hH, hIH⟩ := (hI j N).2.2.2.2 0
    exact hIH.trans (ito_terminal_cutoff_zero (hB.2.2.1 j).toIsPreBrownianReal F
      (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j) _ H hH)
  have hM0 : ∀ᵐ ω ∂P, ∀ j, driverIto hB j (K j) (hKa j) (hKc j) 0 ω = 0 := by
    apply ae_all_iff.mpr
    intro j
    exact continuousLocalIto_zero_time (hB.2.2.1 j) F
      (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j)
      (K j) (hKa j) (hKc j)
  have hzero (k : ℕ) : ∀ᵐ ω ∂P, ∀ t,
      (∑ j, driverIto hB j (K j) (hKa j) (hKc j) (min t (τ k ω)) ω) = 0 := by
    obtain ⟨N, hN⟩ := hbound k
    let M : Process Ω ℝ := fun t ω => ∑ j, I j N t ω
    have hMm : Martingale M F P := zeroTail_martingale_sum (fun j => I j N) (fun j => (hI j N).2.1)
    have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
      filter_upwards [ae_all_iff.mpr fun j => (hI j N).2.2.1] with ω hc
      exact continuous_finsetSum _ fun j _ => hc j
    have hM0' : M 0 =ᵐ[P] 0 := by
      filter_upwards [ae_all_iff.mpr fun j => hI0 j N] with ω hz
      exact Finset.sum_eq_zero fun j _ => hz j
    have hEq : ∀ᵐ ω ∂P, ∀ t, M (min t (τ k ω)) ω =
        ∑ j, driverIto hB j (K j) (hKa j) (hKc j) (min t (τ k ω)) ω := by
      filter_upwards [hN, hM0, ae_all_iff.mpr hprefix,
        ae_all_iff.mpr fun j => hI0 j N] with ω hNω hMω hp hz t
      by_cases hτ0 : τ k ω = 0
      · simp [hτ0, M, hz, hMω]
      have hp' : 0 < τ k ω := pos_iff_ne_zero.mpr hτ0
      apply Finset.sum_congr rfl
      intro j _
      exact (hp j (τ k ω) N (hNω hp' j) _ (min_le_right _ _)).symm
    let S : Process Ω ℝ := fun t ω => M (min t (τ k ω)) ω
    have hSc : ∀ᵐ ω ∂P, Continuous (fun t => S t ω) :=
      hMc.mono fun ω hc => hc.comp (continuous_id.min continuous_const)
    have hSt (t : Time) : S t =ᵐ[P] 0 := by
      let σ : Ω → WithTop Time := fun ω => (min t (τ k ω) : Time)
      have hσ : IsStoppingTime F σ := by
        simpa only [σ, WithTop.coe_min] using (isStoppingTime_const F t).min (hτ k)
      have hσt : ∀ ω, σ ω ≤ (t : WithTop Time) := fun ω =>
        WithTop.coe_le_coe.mpr (min_le_left _ _)
      obtain ⟨hSi, hmean⟩ := continuous_martingale_bounded_stopped_mean F M hMm hMc σ hσ t hσt
      have he : stoppedValue M σ = S t := by
        funext ω
        simp only [stoppedValue, σ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, S]
      rw [he, integral_congr_ae hM0'] at hmean
      simp only [Pi.zero_apply, integral_zero] at hmean
      rw [he] at hSi
      apply (integral_eq_zero_iff_of_nonneg_ae _ hSi).mp hmean
      filter_upwards [hEq, hnonneg] with ω heq hn
      rw [show S t ω = M (min t (τ k ω)) ω from rfl, heq]
      exact hn _
    have hall := ae_eq_all_times_of_continuous hSc (ae_of_all _ fun _ => continuous_const) hSt
    filter_upwards [hall, hEq] with ω hz he t
    exact (he t).symm.trans (hz t)
  filter_upwards [ae_all_iff.mpr hzero] with ω hz t
  obtain ⟨k, hk⟩ := (hexhaust ω t).exists
  simpa only [min_eq_left hk] using hz k t

end GLNSpde
