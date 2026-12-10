module

public import LaguerreEvolution.Internal.OrderedNonnegativeMomentDeterminacy
public import LaguerreEvolution.Internal.JacobiUniformDriftL1
public import LaguerreEvolution.Internal.LaguerreItoCoefficients
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Polynomial integrability and the actual Laguerre polynomial Itô energy
follow from a uniform exponential trace moment on each finite horizon. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators NNReal ENNReal Topology
namespace LaguerreGeneral.Internal

lemma integrable_polynomial_comp_of_exp_trace
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (n : ℕ) (X : Ω → Fin n → ℝ) (hXm : AEMeasurable X P)
    (hXn : ∀ᵐ ω ∂P, 0 ≤ X ω) (ε : ℝ) (hε : 0 < ε)
    (hExp : Integrable (fun ω => Real.exp (ε * ∑ i, X ω i)) P)
    (p : MvPolynomial (Fin n) ℝ) : Integrable (fun ω => eval (X ω) p) P := by
  have hpos : ∀ᵐ x ∂P.map X, 0 ≤ x :=
    (ae_map_iff hXm isClosed_Ici.measurableSet).mpr hXn
  have hExp' : Integrable (fun x : Fin n → ℝ => Real.exp (ε * ∑ i, x i)) (P.map X) :=
    (integrable_map_measure (by fun_prop) hXm).mpr hExp
  exact (integrable_map_measure p.continuous_eval.aestronglyMeasurable hXm).mp
    (integrable_polynomial_of_exp_trace n (P.map X) hpos ε hε hExp' p)

lemma timeRestrictedProduct_eq_restrict_window
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (T : ℝ≥0) :
    (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P =
      (volume.prod P).restrict (itoTimeWindow T) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  congr 1
  ext z
  simp [itoTimeWindow]

lemma continuous_process_finite_horizon_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (n : ℕ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀ t, AEStronglyMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (T : ℝ≥0) :
    AEMeasurable (fun z : ℝ × Ω => X z.1.toNNReal z.2)
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P) := by
  apply aemeasurable_pi_iff.mpr
  intro i
  have hi := continuous_process_horizon_aestronglyMeasurable P
    (fun t ω => X t ω i)
    (fun t => (continuous_apply i).comp_aestronglyMeasurable (hXm t))
    (hXc.mono fun ω hc => (continuous_apply i).comp hc) T
  rw [timeRestrictedProduct_eq_restrict_window]
  apply hi.restrict.aemeasurable.congr
  filter_upwards [ae_restrict_mem (itoTimeWindow_measurable T)] with z hz
  exact indicator_of_mem hz _

lemma integrable_exp_trace_finite_horizon
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀ t, AEStronglyMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (T : ℝ≥0) (ε M : ℝ)
    (hExp : ∀ t ≤ T, Integrable (fun ω => Real.exp (ε * ∑ i, X t ω i)) P)
    (hMean : ∀ t ≤ T, (∫ ω, Real.exp (ε * ∑ i, X t ω i) ∂P) ≤ M) :
    Integrable (fun z : ℝ × Ω => Real.exp (ε * ∑ i, X z.1.toNNReal z.2 i))
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P) := by
  let E := fun t ω => Real.exp (ε * ∑ i, X t ω i)
  have hEm (t) : AEStronglyMeasurable (E t) P :=
    (show Continuous (fun x : Fin n → ℝ => Real.exp (ε * ∑ i, x i)) by fun_prop).comp_aestronglyMeasurable (hXm t)
  have hEc : ∀ᵐ ω ∂P, Continuous (fun t => E t ω) :=
    hXc.mono fun ω hc => (show Continuous (fun x : Fin n → ℝ => Real.exp (ε * ∑ i, x i)) by fun_prop).comp hc
  have hm := continuous_process_horizon_aestronglyMeasurable P E hEm hEc T
  have htime (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (T : ℝ)) : r.toNNReal ≤ T :=
    (Real.toNNReal_le_iff_le_coe).mpr hr.2
  have hfiber : ∀ᵐ r ∂volume, Integrable (fun ω => horizonIntegrand E T (r,ω)) P :=
    Eventually.of_forall fun r => by
      by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
      · simpa only [horizonIntegrand, indicator_of_mem (show (r, _) ∈ itoTimeWindow T from hr)]
          using hExp r.toNNReal (htime r hr)
      · have hz : (fun ω => horizonIntegrand E T (r,ω)) = 0 := by
          funext ω
          exact indicator_of_notMem (show (r,ω) ∉ itoTimeWindow T from hr) _
        rw [hz]
        exact integrable_zero _ _ _
  have hmajor : Integrable ((Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ => M)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const M)
  have hmeanInt : Integrable (fun r => ∫ ω, ‖horizonIntegrand E T (r,ω)‖ ∂P) volume := by
    apply hmajor.mono' hm.norm.integral_prod_right'
    apply Eventually.of_forall
    intro r
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · have he : (fun ω => ‖horizonIntegrand E T (r,ω)‖) = E r.toNNReal := by
        funext ω
        simp only [horizonIntegrand, indicator_of_mem (show (r,ω) ∈ itoTimeWindow T from hr),
          E, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [he, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun ω => (Real.exp_pos _).le)),
        indicator_of_mem hr]
      exact hMean r.toNNReal (htime r hr)
    · have he : (fun ω => ‖horizonIntegrand E T (r,ω)‖) = 0 := by
        funext ω
        simp only [horizonIntegrand, indicator_of_notMem (show (r,ω) ∉ itoTimeWindow T from hr), norm_zero]
        rfl
      rw [he]
      simp [indicator_of_notMem hr]
  have hi : Integrable (horizonIntegrand E T) (volume.prod P) :=
    (integrable_prod_iff hm).mpr ⟨hfiber, hmeanInt⟩
  rw [timeRestrictedProduct_eq_restrict_window]
  apply hi.restrict.congr
  filter_upwards [ae_restrict_mem (itoTimeWindow_measurable T)] with z hz
  exact indicator_of_mem hz _

lemma integrable_polynomial_finite_horizon
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀ t, AEStronglyMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXn : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (T : ℝ≥0) (ε M : ℝ) (hε : 0 < ε)
    (hExp : ∀ t ≤ T, Integrable (fun ω => Real.exp (ε * ∑ i, X t ω i)) P)
    (hMean : ∀ t ≤ T, (∫ ω, Real.exp (ε * ∑ i, X t ω i) ∂P) ≤ M)
    (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun z : ℝ × Ω => eval (X z.1.toNNReal z.2) p)
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := ⟨by simp⟩
  apply integrable_polynomial_comp_of_exp_trace _ n _
    (continuous_process_finite_horizon_aemeasurable P n X hXm hXc T) _ ε hε
    (integrable_exp_trace_finite_horizon P n X hXm hXc T ε M hExp hMean) p
  exact ((Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))) (ν := P)).ae hXn).mono fun z hz => hz _

lemma laguerre_polynomial_noise_horizon_energy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀ t, AEStronglyMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXn : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (T : ℝ≥0) (ε M : ℝ) (hε : 0 < ε)
    (hExp : ∀ t ≤ T, Integrable (fun ω => Real.exp (ε * ∑ i, X t ω i)) P)
    (hMean : ∀ t ≤ T, (∫ ω, Real.exp (ε * ∑ i, X t ω i) ∂P) ≤ M)
    (p : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    Integrable (fun z : ℝ × Ω => horizonIntegrand
      (fun t ω => eval (X t ω) (pderiv i p) * laguerreItoDiffusion (X t ω i)) T z ^ 2)
      (volume.prod P) := by
  let q : MvPolynomial (Fin n) ℝ := (pderiv i p)^2 * C 4 * MvPolynomial.X i
  have hq := integrable_polynomial_finite_horizon P n X hXm hXc hXn T ε M hε hExp hMean q
  have hsq : Integrable (fun z : ℝ × Ω =>
      (eval (X z.1.toNNReal z.2) (pderiv i p) * laguerreItoDiffusion (X z.1.toNNReal z.2 i)) ^ 2)
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P) := by
    apply hq.congr
    filter_upwards [(Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))) (ν := P)).ae hXn] with z hz
    simp only [q, map_mul, map_pow, eval_C, eval_X, mul_pow,
      laguerreItoDiffusion_sq _ (hz _ i)]
    ring
  rw [timeRestrictedProduct_eq_restrict_window] at hsq
  have hi := (integrable_indicator_iff (itoTimeWindow_measurable T)).mpr hsq
  convert hi using 1
  funext z
  by_cases hz : z ∈ itoTimeWindow T <;> simp [horizonIntegrand, hz]

end LaguerreGeneral.Internal
