module

public import MatrixBougerol.ScalarFiniteDriverBoundedIto
public import MatrixBougerol.ContinuousLocalItoLocality

/-!
The scalar finite-driver C² formula for arbitrary continuous adapted diffusion
coefficients. Actual canonical clipped-integral proxies and prefix locality
remove the amplitude bound. Global bounds on the first two test derivatives
remain explicit; there are no state or coefficient moment premises.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.ScalarFiniteDriverBoundedIto MatrixBougerol.ContinuousLocalItoLocality

namespace MatrixBougerol.ScalarFiniteDriverContinuousIto

set_option backward.isDefEq.respectTransparency false in
/-- Genuine finite-driver scalar Itô calculus without diffusion amplitude or
moment bounds, on one event for every time, retaining canonical integrals. -/
theorem continuous_finite_driver_scalar_ito_C2
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (U a : ℝ≥0 → Ω → ℝ)
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hUa : StronglyAdapted ℱ U) (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (hUI : ∀ T, (fun ω => U T ω - U 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) T ω)
    (g dg ddg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : ∀ x, HasDerivAt dg (ddg x) x)
    (D E : ℝ≥0) (hd : ∀ x, ‖dg x‖ ≤ (D : ℝ)) (he : ∀ x, ‖ddg x‖ ≤ (E : ℝ)) :
    ∃ hLa : ∀ j, StronglyAdapted ℱ (fun t ω => dg (U t ω) * K j t ω),
    ∃ hLc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => dg (U t ω) * K j t ω),
    ∀ᵐ ω ∂P, ∀ T, g (U T ω) - g (U 0 ω) =
      (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => dg (U t ω) * K j t ω) (hLa j) (hLc j) T ω) +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), dg (U r.toNNReal ω) * a r.toNNReal ω) +
      (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (T : ℝ),
        ddg (U r.toNNReal ω) * ∑ j, K j r.toNNReal ω * K j r.toNNReal ω := by
  let V := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  let Kn := fun (n : ℕ) j t ω => realAmplitudeClip n (K j t ω)
  have hKna n j : StronglyAdapted ℱ (Kn n j) := fun t =>
    (realAmplitudeClip_continuous n).comp_stronglyMeasurable (hKa j t)
  have hKnc n j : ∀ᵐ ω ∂P, Continuous (fun t => Kn n j t ω) :=
    (hKc j).mono fun _ hc => (realAmplitudeClip_continuous n).comp hc
  have hKnb n j : ∀ᵐ ω ∂P, ∀ t, ‖Kn n j t ω‖ ≤ ((n : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => realAmplitudeClip_bound n (K j t ω)
  let Vn := fun n j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (Kn n j) (hKna n j) (hKnc n j)
  have hV j := continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  have hVn n j := continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (Kn n j) (hKna n j) (hKnc n j)
  let Un := fun n t ω => U t ω - (∑ j, V j t ω) + ∑ j, Vn n j t ω
  have hUna n : StronglyAdapted ℱ (Un n) := fun t =>
    ((hUa t).sub (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hV j).1 t)).add
      (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hVn n j).1 t)
  have hUnc n : ∀ᵐ ω ∂P, Continuous (fun t => Un n t ω) := by
    filter_upwards [hUc, ae_all_iff.mpr fun j => (hV j).2.1,
      ae_all_iff.mpr fun j => (hVn n j).2.1] with ω hu hv hvn
    exact (hu.sub (continuous_finsetSum _ fun j _ => hv j)).add
      (continuous_finsetSum _ fun j _ => hvn j)
  have hV0 j := continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  have hVn0 n j := continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j) (Kn n j) (hKna n j) (hKnc n j)
  have hUnI n S : (fun ω => Un n S ω - Un n 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (Kn n j) (hKna n j) (hKnc n j) S ω := by
    filter_upwards [hUI S, ae_all_iff.mpr hV0, ae_all_iff.mpr (hVn0 n)] with ω hu hv hvn
    change U S ω - U 0 ω - _ = ∑ j, V j S ω at hu
    change U S ω - (∑ j, V j S ω) + (∑ j, Vn n j S ω) -
      (U 0 ω - (∑ j, V j 0 ω) + ∑ j, Vn n j 0 ω) - _ = ∑ j, Vn n j S ω
    have hz : (∑ j, V j 0 ω) = 0 := Finset.sum_eq_zero fun j _ => hv j
    have hnz : (∑ j, Vn n j 0 ω) = 0 := Finset.sum_eq_zero fun j _ => hvn j
    rw [hz, hnz]
    linarith only [hu]
  have hbounded n := bounded_finite_driver_scalar_ito_C2 B hB ℱ hBa hind hcross hjoint
    (Un n) a ha (hUna n) (hUnc n) (Kn n) (hKna n) (hKnc n) (fun _ => n) (hKnb n)
    (hUnI n) g dg ddg hgc hg hdg D E hd he
  choose hLna hLnc hformula using hbounded
  have hdgc : Continuous dg := continuous_iff_continuousAt.mpr fun x => (hdg x).continuousAt
  have hLa j : StronglyAdapted ℱ (fun t ω => dg (U t ω) * K j t ω) :=
    fun t => (hdgc.comp_stronglyMeasurable (hUa t)).mul (hKa j t)
  have hLc j : ∀ᵐ ω ∂P, Continuous (fun t => dg (U t ω) * K j t ω) :=
    (hUc.and (hKc j)).mono fun _ h => (hdgc.comp h.1).mul h.2
  have hKloc n j := continuousLocalIto_prefix_locality (hB j) ℱ (hBa j) (hind j)
    (K j) (Kn n j) (hKa j) (hKna n j) (hKc j) (hKnc n j)
  have hLloc n j := continuousLocalIto_prefix_locality (hB j) ℱ (hBa j) (hind j)
    (fun t ω => dg (U t ω) * K j t ω) (fun t ω => dg (Un n t ω) * Kn n j t ω)
    (hLa j) (hLna n j) (hLc j) (hLnc n j)
  refine ⟨hLa, hLc, ?_⟩
  filter_upwards [ae_all_iff.mpr hKc, ae_all_iff.mpr hformula,
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hKloc n),
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hLloc n)] with ω hk hf hkl hll
  intro T
  let F := fun t => ∑ j, ‖K j t ω‖
  have hFc : Continuous F := continuous_finsetSum _ fun j _ => (hk j).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hFc.continuousOn
  let n : ℕ := ⌈C⌉₊
  have hcap j t (ht : t ≤ T) : ‖K j t ω‖ ≤ (n : ℝ) := by
    have hs : ‖K j t ω‖ ≤ F t := Finset.single_le_sum (fun j _ => norm_nonneg (K j t ω)) (Finset.mem_univ j)
    exact hs.trans ((Real.le_norm_self _).trans ((hC t ⟨bot_le, ht⟩).trans (Nat.le_ceil C)))
  have hKprefix j t (ht : t ≤ T) : K j t ω = Kn n j t ω :=
    (realAmplitudeClip_eq_of_bound n _ (hcap j t ht)).symm
  have hUprefix t (ht : t ≤ T) : Un n t ω = U t ω := by
    have hs : (∑ j, V j t ω) = ∑ j, Vn n j t ω :=
      Finset.sum_congr rfl fun j _ => hkl n j T (hKprefix j) t ht
    dsimp only [Un]
    rw [hs]
    ring
  have hLprefix j t (ht : t ≤ T) : dg (U t ω) * K j t ω = dg (Un n t ω) * Kn n j t ω := by
    rw [hUprefix t ht, ← hKprefix j t ht]
  have hsum : (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
      (fun t ω => dg (Un n t ω) * Kn n j t ω) (hLna n j) (hLnc n j) T ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => dg (U t ω) * K j t ω) (hLa j) (hLc j) T ω :=
    Finset.sum_congr rfl fun j _ => (hll n j T (hLprefix j) T le_rfl).symm
  have htime : (∫ r in Ioc (0 : ℝ) (T : ℝ), dg (Un n r.toNNReal ω) * a r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), dg (U r.toNNReal ω) * a r.toNNReal ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [hUprefix r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
  have hquad : (∫ r in Ioc (0 : ℝ) (T : ℝ), ddg (Un n r.toNNReal ω) *
      ∑ j, Kn n j r.toNNReal ω * Kn n j r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ddg (U r.toNNReal ω) * ∑ j, K j r.toNNReal ω * K j r.toNNReal ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    have ht := Real.toNNReal_le_iff_le_coe.mpr hr.2
    rw [hUprefix r.toNNReal ht]
    simp only [← hKprefix _ r.toNNReal ht]
  have h := hf n T
  rw [hUprefix T le_rfl, hUprefix 0 bot_le, hsum, htime, hquad] at h
  exact h

end MatrixBougerol.ScalarFiniteDriverContinuousIto
