module

public import MatrixBougerol.PositiveGeometricEnergyCutoff

/-! Actual logarithmic representation for a positive geometric row energy.
Global smooth logarithmic cutoffs and canonical prefix locality derive the
formula from the supplied genuine scalar SDE. No log SDE is assumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.ScalarFiniteDriverContinuousIto MatrixBougerol.ContinuousLocalItoLocality

namespace MatrixBougerol.PositiveGeometricEnergy

lemma sum_normalized_sq {α : Type*} [Fintype α] (x : ℝ) (q : α → ℝ) (hx : x ≠ 0)
    (henergy : ∑ j, q j*q j=2*x^2) : ∑ j, (q j/x)*(q j/x)=2 := by
  simp only [div_mul_div_comm, ← Finset.sum_div, henergy]
  field_simp

lemma norm_normalized_le_sqrt_two {α : Type*} [Fintype α] (x : ℝ) (q : α → ℝ) (hx : x ≠ 0)
    (henergy : ∑ j, q j*q j=2*x^2) (j : α) : ‖q j/x‖ ≤ Real.sqrt 2 := by
  have hs := sum_normalized_sq x q hx henergy
  have hle : (q j/x)*(q j/x) ≤ (2:ℝ) := by
    rw [← hs]
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (q k/x)) (Finset.mem_univ j)
  rw [Real.norm_eq_abs]
  have hsqrt := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hnonneg := Real.sqrt_nonneg (2:ℝ)
  nlinarith [sq_abs (q j/x), abs_nonneg (q j/x)]

/-- Positive continuous geometric energy has an actual canonical logarithmic
representation. Positivity and the exact energy identity are source
properties; no logarithmic decomposition or martingale limit is supplied. -/
theorem positive_geometric_log_representation
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (a : ℝ) (R : ℝ≥0 → Ω → ℝ) (hRa : StronglyAdapted ℱ R)
    (hRc : ∀ᵐ ω ∂P, Continuous (fun t => R t ω))
    (q : α → ℝ≥0 → Ω → ℝ) (hqa : ∀ j, StronglyAdapted ℱ (q j))
    (hqc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => q j t ω))
    (hRI : ∀ T, (fun ω => R T ω-R 0 ω-
      ∫ r in Ioc (0:ℝ) (T:ℝ), a*R r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (q j) (hqa j) (hqc j) T ω)
    (hpos : ∀ᵐ ω ∂P, ∀ t, 0 < R t ω)
    (henergy : ∀ᵐ ω ∂P, ∀ t, ∑ j, q j t ω*q j t ω=2*(R t ω)^2) :
    ∃ hLa : ∀ j, StronglyAdapted ℱ (fun t ω => q j t ω/R t ω),
    ∃ hLc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => q j t ω/R t ω),
      (∀ᵐ ω ∂P, ∀ t, ∑ j, (q j t ω/R t ω)*(q j t ω/R t ω)=2) ∧
      (∀ᵐ ω ∂P, ∀ t j, ‖q j t ω/R t ω‖ ≤ Real.sqrt 2) ∧
      (∀ᵐ ω ∂P, ∀ T, Real.log (R T ω)-Real.log (R 0 ω) = (a-1)*(T:ℝ)+
        ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
          (fun t ω => q j t ω/R t ω) (hLa j) (hLc j) T ω) := by
  have hLa j : StronglyAdapted ℱ (fun t ω => q j t ω/R t ω) := fun t => (hqa j t).div (hRa t)
  have hLc j : ∀ᵐ ω ∂P, Continuous (fun t => q j t ω/R t ω) := by
    filter_upwards [hRc,hqc j,hpos] with ω hr hq hp
    exact hq.div hr (fun t => (hp t).ne')
  have ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a*R r.toNNReal ω) volume s t :=
    hRc.mono fun _ hc s t => (continuous_const.mul (hc.comp continuous_real_toNNReal)).intervalIntegrable s t
  let δ := fun n : ℕ => 1/(n+1:ℝ)
  have hδ n : 0 < δ n := by dsimp only [δ]; positivity
  choose D hD using fun n => smoothLogGap_derivative_bounds (δ n) (hδ n)
  have hito n := continuous_finite_driver_scalar_ito_C2 B hB ℱ hBa hind hcross hjoint
    R (fun t ω => a*R t ω) ha hRa hRc q hqa hqc hRI
    (jacobiSmoothLogGap (δ n)) (deriv (jacobiSmoothLogGap (δ n))) (iteratedDeriv 2 (jacobiSmoothLogGap (δ n)))
    (jacobiSmoothLogGap_contDiff _ (hδ n)) (smoothLogGap_hasDerivAt _ (hδ n))
    (smoothLogGap_deriv_hasDerivAt _ (hδ n)) (D n) (D n) (hD n).1 (hD n).2
  choose hLna hLnc hformula using hito
  have hlocal n j := continuousLocalIto_prefix_locality (hB j) ℱ (hBa j) (hind j)
    (fun t ω => q j t ω/R t ω)
    (fun t ω => deriv (jacobiSmoothLogGap (δ n)) (R t ω)*q j t ω)
    (hLa j) (hLna n j) (hLc j) (hLnc n j)
  refine ⟨hLa,hLc,?_,?_,?_⟩
  · filter_upwards [hpos,henergy] with ω hp he t
    exact sum_normalized_sq _ _ (hp t).ne' (he t)
  · filter_upwards [hpos,henergy] with ω hp he t j
    exact norm_normalized_le_sqrt_two _ _ (hp t).ne' (he t) j
  · filter_upwards [hRc,hpos,henergy,ae_all_iff.mpr hformula,
      ae_all_iff.mpr fun n => ae_all_iff.mpr (hlocal n)] with ω hr hp he hf hl
    intro T
    obtain ⟨tmin,htmin,hmin⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ≥0) T)).exists_isMinOn
      ⟨0,by simp⟩ hr.continuousOn
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (hp tmin)
    have hbound t (ht : t ≤ T) : δ n ≤ R t ω := hn.le.trans (hmin ⟨bot_le,ht⟩)
    have hjets t (ht : t ≤ T) := jacobiSmoothLogGap_log_jets (δ n) (hδ n) (R t ω)
      (by rw [abs_of_pos (hp t)]; exact hbound t ht)
    have hLprefix j t (ht : t ≤ T) : q j t ω/R t ω =
        deriv (jacobiSmoothLogGap (δ n)) (R t ω)*q j t ω := by
      rw [(hjets t ht).2.1]
      ring
    have hsum : (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (fun t ω => deriv (jacobiSmoothLogGap (δ n)) (R t ω)*q j t ω) (hLna n j) (hLnc n j) T ω) =
        ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
          (fun t ω => q j t ω/R t ω) (hLa j) (hLc j) T ω :=
      Finset.sum_congr rfl fun j _ => (hl n j T (hLprefix j) T le_rfl).symm
    have htime : (∫ r in Ioc (0:ℝ) (T:ℝ), deriv (jacobiSmoothLogGap (δ n)) (R r.toNNReal ω)*
        (a*R r.toNNReal ω)) = (a:ℝ)*(T:ℝ) := by
      calc
        _ = ∫ r in Ioc (0:ℝ) (T:ℝ), a := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro r hrt
          dsimp only
          rw [(hjets r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hrt.2)).2.1]
          field_simp [(hp r.toNNReal).ne']
        _ = _ := by simp [mul_comm]
    have hquad : (∫ r in Ioc (0:ℝ) (T:ℝ), iteratedDeriv 2 (jacobiSmoothLogGap (δ n)) (R r.toNNReal ω)*
        ∑ j, q j r.toNNReal ω*q j r.toNNReal ω) = (-2:ℝ)*(T:ℝ) := by
      calc
        _ = ∫ r in Ioc (0:ℝ) (T:ℝ), (-2:ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro r hrt
          dsimp only
          rw [(hjets r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hrt.2)).2.2,he r.toNNReal]
          field_simp [(hp r.toNNReal).ne']
        _ = _ := by simp [mul_comm]
    have h := hf n T
    rw [(hjets T le_rfl).1,(hjets 0 bot_le).1,abs_of_pos (hp T),abs_of_pos (hp 0),hsum,htime,hquad] at h
    linarith only [h]

end MatrixBougerol.PositiveGeometricEnergy
