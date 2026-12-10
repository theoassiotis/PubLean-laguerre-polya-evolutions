module

public import MatrixBougerol.ContinuousPredictableL2
public import LaguerreEvolution.Internal.AdaptedTimePrimitive
public import LaguerreEvolution.Internal.MeanSquareIntegralBounds
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# A finite-driver Picard step for continuous linear-growth coefficients

The previous iterate's finite-horizon L² envelope is an iteration input.
Coefficient integrability and the next actual integral processes are produced;
no deterministic global coefficient amplitude bound is assumed.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal MatrixBougerol.ContinuousPredictableL2

namespace MatrixBougerol.L2FiniteDriverPicardStep

theorem linearGrowth_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (C A : ℝ≥0)
    (hg : ∀ z, ‖f z‖ ≤ (C : ℝ) * (1 + ‖z‖))
    (X : Ω → Fin n → ℝ) (hX : MemLp X 2 P)
    (hA : (∫ ω, ‖X ω‖ ^ 2 ∂P) ≤ (A : ℝ)) :
    MemLp (fun ω => f (X ω)) 2 P ∧
      (∫ ω, f (X ω) ^ 2 ∂P) ≤ 2 * (C : ℝ) ^ 2 * (1 + (A : ℝ)) := by
  have hdom : MemLp (fun ω => (C : ℝ) * (1 + ‖X ω‖)) 2 P :=
    ((memLp_const (1 : ℝ)).add hX.norm).const_mul C
  have h2 : MemLp (fun ω => f (X ω)) 2 P :=
    hdom.of_le (hf.comp_aestronglyMeasurable hX.aestronglyMeasurable)
      (Eventually.of_forall fun ω => by
        simpa only [norm_mul, Real.norm_of_nonneg C.coe_nonneg,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖X ω‖)] using hg (X ω))
  refine ⟨h2, ?_⟩
  have hpt (ω) : f (X ω) ^ 2 ≤ 2 * (C : ℝ) ^ 2 * (1 + ‖X ω‖ ^ 2) := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) (hg (X ω)) 2
    rw [Real.norm_eq_abs, sq_abs] at hs
    nlinarith only [hs, mul_nonneg (sq_nonneg (C : ℝ)) (sq_nonneg (‖X ω‖ - 1))]
  calc
    _ ≤ ∫ ω, 2 * (C : ℝ) ^ 2 * (1 + ‖X ω‖ ^ 2) ∂P :=
      integral_mono h2.integrable_sq (((integrable_const (1 : ℝ)).add hX.norm.integrable_sq).const_mul _) hpt
    _ = 2 * (C : ℝ) ^ 2 * (1 + ∫ ω, ‖X ω‖ ^ 2 ∂P) := by
      rw [integral_const_mul, integral_add (integrable_const _) hX.norm.integrable_sq]
      simp
    _ ≤ _ := by gcongr

/-- A uniform expected second moment on `[0,T]` produces the actual product
L² horizon integrand and its energy bound. -/
theorem horizon_memLp_and_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hK2 : ∀ t, MemLp (K t) 2 P) (T C : ℝ≥0)
    (hcap : ∀ t, t ≤ T → (∫ ω, K t ω ^ 2 ∂P) ≤ (C : ℝ)) :
    MemLp (horizonIntegrand K T) 2 (volume.prod P) ∧
      (∫ z, horizonIntegrand K T z ^ 2 ∂volume.prod P) ≤ (C : ℝ) * T := by
  let g := horizonIntegrand K T
  have hgm := horizonIntegrand_aestronglyMeasurable ℱ K hKa hK2 hKc T
  have hqm : AEStronglyMeasurable (fun z => g z ^ 2) (volume.prod P) := hgm.pow 2
  have hinner (r : ℝ) : Integrable (fun ω => g (r, ω) ^ 2) P := by
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · simpa [g, horizonIntegrand, itoTimeWindow, hr] using (hK2 r.toNNReal).integrable_sq
    · simp [g, horizonIntegrand, itoTimeWindow, hr]
  have hbound (r : ℝ) : (∫ ω, g (r, ω) ^ 2 ∂P) ≤
      (Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ => (C : ℝ)) r := by
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · simpa [g, horizonIntegrand, itoTimeWindow, hr] using
        hcap r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    · simp [g, horizonIntegrand, itoTimeWindow, hr]
  have hci : Integrable ((Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ => (C : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const _)
  have heint : Integrable (fun r : ℝ => ∫ ω, g (r, ω) ^ 2 ∂P) volume := by
    apply hci.mono' hqm.integral_prod_right'
    exact Eventually.of_forall fun r => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact hbound r
  have hqi : Integrable (fun z => g z ^ 2) (volume.prod P) := by
    apply (integrable_prod_iff hqm).mpr
    refine ⟨Eventually.of_forall hinner, ?_⟩
    simpa only [norm_pow, Real.norm_eq_abs, sq_abs] using heint
  refine ⟨(memLp_two_iff_integrable_sq hgm).mpr hqi, ?_⟩
  calc
    _ = ∫ r : ℝ, ∫ ω, g (r, ω) ^ 2 ∂P := integral_prod _ hqi
    _ ≤ ∫ r : ℝ, (Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ => (C : ℝ)) r :=
      integral_mono heint hci hbound
    _ = _ := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const,
        Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, smul_eq_mul]
      ring

theorem adaptedTimePrimitive_memLp_of_horizon_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0)
    (hprod : MemLp (horizonIntegrand K T) 2 (volume.prod P)) :
    MemLp (adaptedTimePrimitive K T) 2 P ∧
      (∫ ω, adaptedTimePrimitive K T ω ^ 2 ∂P) ≤
        (T : ℝ) * ∫ z, horizonIntegrand K T z ^ 2 ∂volume.prod P := by
  let q := fun z : ℝ × Ω => horizonIntegrand K T z ^ 2
  have hqi : Integrable q (volume.prod P) := hprod.integrable_sq
  have hqinner : Integrable (fun ω => ∫ r : ℝ, q (r, ω)) P := hqi.integral_prod_right
  have hpoint : ∀ᵐ ω ∂P, adaptedTimePrimitive K T ω ^ 2 ≤ (T : ℝ) * ∫ r : ℝ, q (r, ω) := by
    filter_upwards [hKc] with ω hc
    have htime : MemLp (fun r : ℝ => K r.toNNReal ω) 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := by
      apply (memLp_two_iff_integrable_sq (hc.comp continuous_real_toNNReal).aestronglyMeasurable).mpr
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        (((hc.comp continuous_real_toNNReal).pow 2).intervalIntegrable 0 T)
    have hs := sq_integral_le_realMeasure_mul_integral_sq
      (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) _ htime
    have hvol : (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).real univ = T := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal T.coe_nonneg]
    rw [adaptedTimePrimitive_eq_integral K ω hc T]
    have hq : (∫ r : ℝ, q (r, ω)) = ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω ^ 2 := by
      rw [← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      exact Eventually.of_forall fun r => by
        by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ) <;>
          simp [q, horizonIntegrand, itoTimeWindow, hr]
    simpa only [hvol, hq] using hs
  have hAsq : Integrable (fun ω => adaptedTimePrimitive K T ω ^ 2) P := by
    apply (hqinner.const_mul (T : ℝ)).mono'
      ((((adaptedTimePrimitive_stronglyAdapted ℱ K hKa) T).mono (ℱ.le T)).aestronglyMeasurable.pow 2)
    filter_upwards [hpoint] with ω hω
    simpa only [Pi.pow_apply, norm_pow, Real.norm_eq_abs, sq_abs] using hω
  refine ⟨(memLp_two_iff_integrable_sq
    (((adaptedTimePrimitive_stronglyAdapted ℱ K hKa) T).mono (ℱ.le T)).aestronglyMeasurable).mpr hAsq, ?_⟩
  calc
    _ ≤ ∫ ω, (T : ℝ) * (∫ r : ℝ, q (r, ω)) ∂P :=
      integral_mono_ae hAsq (hqinner.const_mul _) hpoint
    _ = (T : ℝ) * ∫ z, q z ∂volume.prod P := by
      rw [integral_const_mul, ← integral_prod_symm _ hqi]

theorem adaptedTimePrimitive_memLp_and_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hK2 : ∀ t, MemLp (K t) 2 P) (T C : ℝ≥0)
    (hcap : ∀ t, t ≤ T → (∫ ω, K t ω ^ 2 ∂P) ≤ (C : ℝ)) :
    MemLp (adaptedTimePrimitive K T) 2 P ∧
      (∫ ω, adaptedTimePrimitive K T ω ^ 2 ∂P) ≤ (C : ℝ) * (T : ℝ) ^ 2 := by
  obtain ⟨hprod, henergy⟩ := horizon_memLp_and_energy ℱ K hKa hKc hK2 T C hcap
  obtain ⟨hA2, hAe⟩ := adaptedTimePrimitive_memLp_of_horizon_memLp ℱ K hKa hKc T hprod
  refine ⟨hA2, hAe.trans ?_⟩
  calc
    _ ≤ (T : ℝ) * ((C : ℝ) * T) := mul_le_mul_of_nonneg_left henergy T.coe_nonneg
    _ = _ := by ring

/-- An actual finite-driver Picard successor for continuous linear-growth
coefficients. The previous iterate supplies a genuine finite-horizon moment
envelope. No fixed point or global SDE solution is assumed or concluded. -/
theorem exists_linearGrowth_finite_driver_picard_step
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (hbc : ∀ i, Continuous (fun z => b z i))
    (hσc : ∀ i a, Continuous (fun z => σ z i a)) (Cb Cσ : ℝ≥0)
    (hb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ) * (1 + ‖z‖))
    (hσ : ∀ z i a, ‖σ z i a‖ ≤ (Cσ : ℝ) * (1 + ‖z‖))
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hX2 : ∀ t, MemLp (X t) 2 P)
    (A : ℝ≥0 → ℝ≥0)
    (hcap : ∀ T s, s ≤ T → (∫ ω, ‖X s ω‖ ^ 2 ∂P) ≤ (A T : ℝ)) :
    ∃ Y : ℝ≥0 → Ω → Fin n → ℝ,
    ∃ I : Fin n → Fin m → ℝ≥0 → Ω → ℝ,
      StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      (∀ t, MemLp (Y t) 2 P) ∧ (Y 0 =ᵐ[P] ξ) ∧
      (∀ i a, StronglyAdapted ℱ (I i a) ∧ Martingale (I i a) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I i a t ω)) ∧
        (∀ t, MemLp (I i a t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => σ (X t ω) i a) T ∧
          I i a T =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H) ∧
        ∀ T, (∫ ω, I i a T ω ^ 2 ∂P) ≤
          2 * (Cσ : ℝ) ^ 2 * (1 + (A T : ℝ)) * T) ∧
      (∀ᵐ ω ∂P, ∀ T i, Y T ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i) + ∑ a : Fin m, I i a T ω) ∧
      ∀ i T, (∫ ω, (Y T ω i - ξ ω i) ^ 2 ∂P) ≤
        4 * (Cb : ℝ) ^ 2 * (1 + (A T : ℝ)) * (T : ℝ) ^ 2 +
        4 * (m : ℝ) ^ 2 * (Cσ : ℝ) ^ 2 * (1 + (A T : ℝ)) * T := by
  classical
  let D := fun i t ω => b (X t ω) i
  let K := fun i a t ω => σ (X t ω) i a
  let Db : ℝ≥0 → ℝ≥0 := fun T => 2 * Cb ^ 2 * (1 + A T)
  let Ds : ℝ≥0 → ℝ≥0 := fun T => 2 * Cσ ^ 2 * (1 + A T)
  have hDa (i) : StronglyAdapted ℱ (D i) := fun t => (hbc i).comp_stronglyMeasurable (hXa t)
  have hDc (i) : ∀ᵐ ω ∂P, Continuous (fun t => D i t ω) := hXc.mono fun _ h => (hbc i).comp h
  have hKa (i a) : StronglyAdapted ℱ (K i a) := fun t => (hσc i a).comp_stronglyMeasurable (hXa t)
  have hKc (i a) : ∀ᵐ ω ∂P, Continuous (fun t => K i a t ω) :=
    hXc.mono fun _ h => (hσc i a).comp h
  have hDcap (i T s) (hs : s ≤ T) :
      MemLp (D i s) 2 P ∧ (∫ ω, D i s ω ^ 2 ∂P) ≤ (Db T : ℝ) := by
    simpa only [D, Db, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add,
      NNReal.coe_ofNat, NNReal.coe_one] using
      linearGrowth_moment_bound n (fun z => b z i) (hbc i) Cb (A T)
        (fun z => hb z i) (X s) (hX2 s) (hcap T s hs)
  have hKcap (i a T s) (hs : s ≤ T) :
      MemLp (K i a s) 2 P ∧ (∫ ω, K i a s ω ^ 2 ∂P) ≤ (Ds T : ℝ) := by
    simpa only [K, Ds, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add,
      NNReal.coe_ofNat, NNReal.coe_one] using
      linearGrowth_moment_bound n (fun z => σ z i a) (hσc i a) Cσ (A T)
        (fun z => hσ z i a) (X s) (hX2 s) (hcap T s hs)
  have hD2 (i t) := (hDcap i t t le_rfl).1
  have hK2 (i a t) := (hKcap i a t t le_rfl).1
  have hKprod (i a T) : MemLp (horizonIntegrand (K i a) T) 2 (volume.prod P) :=
    (horizon_memLp_and_energy ℱ (K i a) (hKa i a) (hKc i a) (hK2 i a) T (Ds T)
      (fun s hs => (hKcap i a T s hs).2)).1
  let I := fun i a => continuousLocalIto (hB a) ℱ (hBa a) (hind a) (K i a) (hKa i a) (hKc i a)
  have hIa (i a) : StronglyAdapted ℱ (I i a) :=
    (continuousLocalIto_spec (hB a) ℱ (hBa a) (hind a) (K i a) (hKa i a) (hKc i a)).1
  have hIc (i a) : ∀ᵐ ω ∂P, Continuous (fun t => I i a t ω) :=
    (continuousLocalIto_spec (hB a) ℱ (hBa a) (hind a) (K i a) (hKa i a) (hKc i a)).2.1
  have hI2 (i a t) : MemLp (I i a t) 2 P :=
    continuousLocalIto_memLp_of_memLp (hB a) ℱ (hBa a) (hind a)
      (K i a) (hKa i a) (hKc i a) t (hKprod i a t)
  have hIe (i a T) : (∫ ω, I i a T ω ^ 2 ∂P) ≤ (Ds T : ℝ) * T := by
    rw [continuousLocalIto_energy_of_memLp (hB a) ℱ (hBa a) (hind a)
      (K i a) (hKa i a) (hKc i a) T (hKprod i a T)]
    exact (horizon_memLp_and_energy ℱ (K i a) (hKa i a) (hKc i a) (hK2 i a) T (Ds T)
      (fun s hs => (hKcap i a T s hs).2)).2
  let V := fun i => adaptedTimePrimitive (D i)
  have hVa (i) := adaptedTimePrimitive_stronglyAdapted ℱ (D i) (hDa i)
  have hVc (i) := (adaptedTimePrimitive_spec P (D i) (hDc i)).2
  have hV2 (i T) : MemLp (V i T) 2 P :=
    (adaptedTimePrimitive_memLp_and_energy ℱ (D i) (hDa i) (hDc i) (hD2 i) T (Db T)
      (fun s hs => (hDcap i T s hs).2)).1
  have hVe (i T) : (∫ ω, V i T ω ^ 2 ∂P) ≤ (Db T : ℝ) * (T : ℝ) ^ 2 :=
    (adaptedTimePrimitive_memLp_and_energy ℱ (D i) (hDa i) (hDc i) (hD2 i) T (Db T)
      (fun s hs => (hDcap i T s hs).2)).2
  let Y := fun t ω i => ξ ω i + V i t ω + ∑ a : Fin m, I i a t ω
  have hYa : StronglyAdapted ℱ Y := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    exact ((((continuous_apply i).comp_stronglyMeasurable hξa).mono
      (ℱ.mono (show (0 : ℝ≥0) ≤ t from bot_le))).add (hVa i t)).measurable.add
      (Finset.measurable_fun_sum _ fun a _ => (hIa i a t).measurable)
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
    filter_upwards [ae_all_iff.mpr hVc,
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hIc i))] with ω hv hi
    exact continuous_pi fun i => (continuous_const.add (hv i)).add
      (continuous_finsetSum _ fun a _ => hi i a)
  have hY2 (T) : MemLp (Y T) 2 P := MemLp.of_eval fun i =>
    ((hξ2.eval i).add (hV2 i T)).add (memLp_finsetSum _ fun a _ => hI2 i a T)
  have hY0 : Y 0 =ᵐ[P] ξ := by
    have hzero (i a) := continuousLocalIto_zero_time (hB a) ℱ (hBa a) (hind a)
      (K i a) (hKa i a) (hKc i a)
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hzero i))] with ω hω
    funext i
    simp only [Y, V, adaptedTimePrimitive_zero, Pi.zero_apply, add_zero]
    have hz : ∑ a : Fin m, I i a 0 ω = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact hω i a
    rw [hz, add_zero]
  refine ⟨Y, I, hYa, hYc, hY2, hY0, ?_, ?_, ?_⟩
  · intro i a
    refine ⟨hIa i a, continuousLocalIto_martingale_of_memLp (hB a) ℱ (hBa a) (hind a)
      (K i a) (hKa i a) (hKc i a) (hKprod i a), hIc i a, hI2 i a, ?_, ?_⟩
    · intro T
      exact ⟨continuousPredictableL2Input ℱ (K i a) (hKa i a) (hKc i a) T (hKprod i a T),
        continuousPredictableL2Input_coeFn ℱ (K i a) (hKa i a) (hKc i a) T (hKprod i a T),
        continuousLocalIto_terminal_of_memLp (hB a) ℱ (hBa a) (hind a)
          (K i a) (hKa i a) (hKc i a) T (hKprod i a T)⟩
    · intro T
      simpa only [Ds, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add,
        NNReal.coe_ofNat, NNReal.coe_one] using hIe i a T
  · filter_upwards [ae_all_iff.mpr (fun i => (adaptedTimePrimitive_spec P (D i) (hDc i)).1)] with ω hω T i
    exact congrArg (fun v : ℝ => ξ ω i + v + ∑ a : Fin m, I i a T ω) (hω i T)
  · intro i T
    have hsum2 : MemLp (fun ω => ∑ a : Fin m, I i a T ω) 2 P :=
      memLp_finsetSum _ fun a _ => hI2 i a T
    have hsume : (∫ ω, (∑ a : Fin m, I i a T ω) ^ 2 ∂P) ≤
        (m : ℝ) ^ 2 * (Ds T : ℝ) * T := by
      calc
        _ ≤ ∫ ω, (m : ℝ) * ∑ a : Fin m, I i a T ω ^ 2 ∂P := by
          apply integral_mono hsum2.integrable_sq
            ((integrable_finsetSum _ fun a _ => (hI2 i a T).integrable_sq).const_mul _)
          intro ω
          simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
            (fun _ => (1 : ℝ)) (fun a => I i a T ω)
        _ = (m : ℝ) * ∑ a : Fin m, ∫ ω, I i a T ω ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum _ (fun a _ => (hI2 i a T).integrable_sq)]
        _ ≤ (m : ℝ) * ∑ _a : Fin m, (Ds T : ℝ) * T :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hIe i a T) (Nat.cast_nonneg _)
        _ = _ := by simp; ring
    calc
      _ ≤ ∫ ω, 2 * V i T ω ^ 2 + 2 * (∑ a : Fin m, I i a T ω) ^ 2 ∂P := by
        apply integral_mono ((hY2 T).eval i |>.sub (hξ2.eval i)).integrable_sq
          (((hV2 i T).integrable_sq.const_mul 2).add (hsum2.integrable_sq.const_mul 2))
        intro ω
        change (ξ ω i + V i T ω + (∑ a : Fin m, I i a T ω) - ξ ω i) ^ 2 ≤
          2 * V i T ω ^ 2 + 2 * (∑ a : Fin m, I i a T ω) ^ 2
        nlinarith only [sq_nonneg (V i T ω - ∑ a : Fin m, I i a T ω)]
      _ = 2 * (∫ ω, V i T ω ^ 2 ∂P) + 2 * (∫ ω, (∑ a : Fin m, I i a T ω) ^ 2 ∂P) := by
        rw [integral_add ((hV2 i T).integrable_sq.const_mul 2) (hsum2.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
      _ ≤ 2 * ((Db T : ℝ) * (T : ℝ) ^ 2) + 2 * ((m : ℝ) ^ 2 * (Ds T : ℝ) * T) := by
        linarith only [hVe i T, hsume]
      _ = _ := by simp only [Db, Ds, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add,
        NNReal.coe_ofNat, NNReal.coe_one]; ring

end MatrixBougerol.L2FiniteDriverPicardStep
