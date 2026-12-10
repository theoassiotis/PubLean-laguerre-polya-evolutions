module

public import HuaPickrell.ScalarPaths
public import HuaPickrell.AmbientStoppedIto
public import LaguerreEvolution.Internal.ContinuousLocalItoFiniteEnergy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Tactic





@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace HuaPickrell
namespace ScalarMoments

open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem erase_fin_one (i : Fin 1) : Finset.univ.erase i = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr
    fun _j hj => (Finset.ne_of_mem_erase hj) (Subsingleton.elim _ _)

private theorem particle_fin_one (s : ℂ) (i : Fin 1) (x : Chamber 1) :
    particleDrift s 1 i x = drift s 1 (x.val i) := by
  rw [particleDrift, erase_fin_one, Finset.sum_empty, add_zero]

private theorem scalar_lift (D : BrownianBasis 1 Ω μ) {s : ℂ} {x : ℝ}
    {X : Time → Ω → ℝ} (hX : IsScalarSolution (drift s 1) D x X) :
    IsHPSolution s D (scalarChamber x) (fun t ω => scalarChamber (X t ω)) := by
  refine ⟨⟨hX.initial.mono (fun _ hz => congrArg scalarChamber hz),
    (fun t => continuous_scalarChamber.comp_stronglyMeasurable (hX.adapted t)),
    hX.continuous.mono (fun _ hz => continuous_scalarChamber.comp hz),
    hX.integrandAdapted, hX.integrandContinuous, ?_, ?_⟩,
    Eventually.of_forall (fun _ => Eventually.of_forall (fun _ => ?_))⟩
  · filter_upwards [hX.driftIntegrable] with ω hw
    intro t i
    simpa only [particle_fin_one, scalarChamber] using hw t i
  · filter_upwards [hX.equation] with ω hw
    intro t i
    simpa only [particle_fin_one, scalarChamber] using hw t i
  · intro i j hij
    exact ((ne_of_lt hij) (Subsingleton.elim i j)).elim

/-- Every actual affine scalar path has the bounded-drift additive Lamperti equation. -/
theorem affine_arsinh_ambient (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X) :
    IsAmbientAdditiveSolution D (lampertiRemainder (⟨-c / 2, d / 2⟩ : ℂ) 1)
      (fun _ => Real.arsinh x) (fun t ω _ => Real.arsinh (X t ω)) := by
  let s : ℂ := ⟨-c / 2, d / 2⟩
  have hs : drift s 1 = fun z => c * z + d := by
    funext z
    unfold drift
    dsimp only [s]
    norm_num
    ring
  have hX' : IsScalarSolution (drift s 1) D x X := by rwa [hs]
  have he := arsinh_equation_of_isHPSolution D (scalar_lift D hX')
  have hb (i : Fin 1) (z : ℝ) : additiveParticleDrift s i
      (arsinhChamber (scalarChamber z)) =
        lampertiRemainder s 1 i (fun _ => Real.arsinh z) := by
    rw [additiveParticleDrift, reciprocalDrift, erase_fin_one, Finset.sum_empty, zero_add]
    rfl
  refine ⟨hX.initial.mono (fun _ h => congrArg (fun z (_ : Fin 1) => Real.arsinh z) h),
    (fun t => (continuous_pi fun _ => Real.continuous_arsinh).comp_stronglyMeasurable (hX.adapted t)),
    hX.continuous.mono (fun _ h => continuous_pi fun _ => Real.continuous_arsinh.comp h), ?_⟩
  filter_upwards [he] with ω hω
  intro t i
  simpa only [additiveParticleDrift, reciprocalDrift, erase_fin_one, Finset.sum_empty,
    zero_add, arsinhChamber, scalarChamber, s] using (hω t i).2

omit [IsProbabilityMeasure μ] in
/-- The bounded additive equation has a pathwise Gaussian-increment growth bound. -/
theorem additive_growth (D : BrownianBasis 1 Ω μ)
    (b : Fin 1 → (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ)
    (Y : Time → Ω → Fin 1 → ℝ) (hY : IsAmbientAdditiveSolution D b x Y)
    (M : ℝ≥0) (hb : ∀ y, |b 0 y| ≤ (M : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ t, |Y t ω 0| ≤ |x 0| +
      Real.sqrt 2 * |D.B 0 t ω - D.B 0 0 ω| + (M : ℝ) * (t : ℝ) := by
  filter_upwards [hY.equation] with ω he
  intro t
  rw [he t 0]
  have hi : |∫ r in Ioc (0 : ℝ) (t : ℝ), b 0 (Y r.toNNReal ω)| ≤ (M : ℝ) * (t : ℝ) := by
    simpa only [Real.norm_eq_abs, Real.volume_real_Ioc_of_le t.coe_nonneg, sub_zero]
      using norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Ioc (0 : ℝ) (t : ℝ)) measure_Ioc_lt_top
        (fun r _ => show ‖b 0 (Y r.toNNReal ω)‖ ≤ (M : ℝ) from hb _)
  calc
    _ ≤ |x 0 + Real.sqrt 2 * (D.B 0 t ω - D.B 0 0 ω)| +
        |∫ r in Ioc (0 : ℝ) (t : ℝ), b 0 (Y r.toNNReal ω)| := abs_add_le _ _
    _ ≤ _ := by
      have hh := abs_add_le (x 0) (Real.sqrt 2 * (D.B 0 t ω - D.B 0 0 ω))
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
      exact add_le_add hh hi

omit [IsProbabilityMeasure μ] in
/-- Every Brownian increment has all absolute exponential moments. -/
theorem brownian_integrable_exp_abs (D : BrownianBasis 1 Ω μ) (t : Time) (q : ℝ) :
    Integrable (fun ω => Real.exp (|q| * |D.B 0 t ω - D.B 0 0 ω|)) μ := by
  have hLaw := (D.brownian 0).toIsPreBrownianReal.hasLaw_sub t 0
  have hp := hLaw.integrable_comp (integrable_exp_mul_gaussianReal q)
  have hn := hLaw.integrable_comp (integrable_exp_mul_gaussianReal (-q))
  exact integrable_exp_abs_mul_abs hp hn

omit [IsProbabilityMeasure μ] in
/-- The Gaussian absolute exponential bound is uniform on each deterministic horizon. -/
theorem brownian_integral_exp_abs_le (D : BrownianBasis 1 Ω μ) (T t : Time)
    (ht : t ≤ T) (q : ℝ) :
    (∫ ω, Real.exp (|q| * |D.B 0 t ω - D.B 0 0 ω|) ∂μ) ≤
      2 * Real.exp ((T : ℝ) * q ^ 2 / 2) := by
  have hLaw := (D.brownian 0).toIsPreBrownianReal.hasLaw_sub t 0
  have hp := hLaw.integrable_comp (integrable_exp_mul_gaussianReal q)
  have hn := hLaw.integrable_comp (integrable_exp_mul_gaussianReal (-q))
  change Integrable (fun ω => Real.exp (q * (D.B 0 t ω - D.B 0 0 ω))) μ at hp
  change Integrable (fun ω => Real.exp (-q * (D.B 0 t ω - D.B 0 0 ω))) μ at hn
  have hi := integral_mono_ae (brownian_integrable_exp_abs D t q) (hp.add hn)
    (Eventually.of_forall fun ω => by
      change Real.exp (|q| * |D.B 0 t ω - D.B 0 0 ω|) ≤
        Real.exp (q * (D.B 0 t ω - D.B 0 0 ω)) + Real.exp (-q * (D.B 0 t ω - D.B 0 0 ω))
      simpa only [abs_mul, neg_mul] using
        (Real.exp_abs_le (q * (D.B 0 t ω - D.B 0 0 ω))))
  change (∫ ω, Real.exp (|q| * |D.B 0 t ω - D.B 0 0 ω|) ∂μ) ≤
    ∫ ω, Real.exp (q * (D.B 0 t ω - D.B 0 0 ω)) +
      Real.exp (-q * (D.B 0 t ω - D.B 0 0 ω)) ∂μ at hi
  rw [integral_add hp hn] at hi
  have he (u : ℝ) : (∫ ω, Real.exp (u * (D.B 0 t ω - D.B 0 0 ω)) ∂μ) =
      Real.exp ((t : ℝ) * u ^ 2 / 2) := by
    have hh := mgf_gaussianReal hLaw u
    simpa [mgf, Real.dist_eq, abs_of_nonneg t.coe_nonneg] using hh
  rw [he q, he (-q), neg_sq, ← two_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (t : ℝ) ≤ T from ht) (sq_nonneg q)) (by norm_num))) (by norm_num))

/-- Adapted continuous horizon integrands are integrable if their absolute first
moments are uniformly bounded over the deterministic horizon. -/
theorem horizon_integrable_of_integral_norm_bound
    (ℱ : Filtration Time ‹MeasurableSpace Ω›) (H : Time → Ω → ℝ)
    (ha : StronglyAdapted ℱ H) (hc : ∀ᵐ ω ∂μ, Continuous (fun t => H t ω))
    (hi : ∀ t, Integrable (H t) μ) (T : Time) (C : ℝ)
    (_hC : 0 ≤ C) (hb : ∀ t ≤ T, (∫ ω, ‖H t ω‖ ∂μ) ≤ C) :
    Integrable (horizonIntegrand H T) (volume.prod μ) := by
  have hm := horizonIntegrand_aestronglyMeasurable_of_continuous_adapted ℱ H ha hc T
  apply (integrable_prod_iff hm).mpr
  constructor
  · apply Eventually.of_forall
    intro r
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · simpa [horizonIntegrand, itoTimeWindow, Set.indicator, hr] using hi r.toNNReal
    · simp [horizonIntegrand, itoTimeWindow, Set.indicator, hr]
  · have hci : Integrable ((Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ => C)) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
    apply hci.mono' hm.norm.integral_prod_right'
    apply Eventually.of_forall
    intro r
    by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · simp only [horizonIntegrand, itoTimeWindow, Set.indicator, mem_preimage, hr, ite_true]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hb r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    · simp [horizonIntegrand, itoTimeWindow, Set.indicator, hr]

/-- The elementary hyperbolic growth estimate used for polynomial moments. -/
theorem abs_sinh_le_exp_abs (y : ℝ) : |Real.sinh y| ≤ Real.exp |y| := by
  rw [Real.sinh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₁ : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.mpr (le_abs_self _)
  have h₂ : Real.exp (-y) ≤ Real.exp |y| := Real.exp_le_exp.mpr (neg_le_abs _)
  have h₃ := abs_add_le (Real.exp y) (-Real.exp (-y))
  rw [abs_neg, ← sub_eq_add_neg] at h₃
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at h₃
  linarith

omit [IsProbabilityMeasure μ] in
/-- Exponential moments of the bounded-drift additive coordinate at every time. -/
theorem additive_integrable_exp_abs (D : BrownianBasis 1 Ω μ)
    (b : Fin 1 → (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ)
    (Y : Time → Ω → Fin 1 → ℝ) (hY : IsAmbientAdditiveSolution D b x Y)
    (M : ℝ≥0) (hb : ∀ y, |b 0 y| ≤ (M : ℝ)) (t : Time) (q : ℝ≥0) :
    Integrable (fun ω => Real.exp ((q : ℝ) * |Y t ω 0|)) μ := by
  let A := Real.exp ((q : ℝ) * (|x 0| + (M : ℝ) * (t : ℝ)))
  have hi := (brownian_integrable_exp_abs D t ((q : ℝ) * Real.sqrt 2)).const_mul A
  have hm : AEStronglyMeasurable (fun ω => Real.exp ((q : ℝ) * |Y t ω 0|)) μ := by
    exact (show Continuous (fun y : Fin 1 → ℝ => Real.exp ((q : ℝ) * |y 0|)) by fun_prop).comp_aestronglyMeasurable
      (((hY.adapted t).mono (D.filtration.le t)).aestronglyMeasurable)
  apply hi.mono' hm
  filter_upwards [additive_growth D b x Y hY M hb] with ω hg
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle := mul_le_mul_of_nonneg_left (hg t) q.coe_nonneg
  calc
    _ ≤ Real.exp ((q : ℝ) * (|x 0| + Real.sqrt 2 *
        |D.B 0 t ω - D.B 0 0 ω| + (M : ℝ) * (t : ℝ))) := Real.exp_le_exp.mpr hle
    _ = _ := by
      rw [abs_of_nonneg (mul_nonneg q.coe_nonneg (Real.sqrt_nonneg _))]
      dsimp only [A]
      rw [← Real.exp_add]
      congr 1
      ring

omit [IsProbabilityMeasure μ] in
/-- Every polynomial moment of the inverse Lamperti coordinate is finite. -/
theorem additive_sinh_power_integrable (D : BrownianBasis 1 Ω μ)
    (b : Fin 1 → (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ)
    (Y : Time → Ω → Fin 1 → ℝ) (hY : IsAmbientAdditiveSolution D b x Y)
    (M : ℝ≥0) (hb : ∀ y, |b 0 y| ≤ (M : ℝ)) (t : Time) (k : ℕ) :
    Integrable (fun ω => Real.sinh (Y t ω 0) ^ k) μ := by
  apply (additive_integrable_exp_abs D b x Y hY M hb t k).mono'
    (((Real.continuous_sinh.comp (continuous_apply 0)).pow k).comp_aestronglyMeasurable
      (((hY.adapted t).mono (D.filtration.le t)).aestronglyMeasurable))
  apply Eventually.of_forall
  intro ω
  change ‖Real.sinh (Y t ω 0) ^ k‖ ≤ Real.exp ((k : ℝ) * |Y t ω 0|)
  rw [norm_pow, Real.norm_eq_abs, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sinh_le_exp_abs _) k

omit [IsProbabilityMeasure μ] in
/-- A deterministic bound for additive absolute exponential moments on a horizon. -/
theorem additive_integral_exp_abs_le (D : BrownianBasis 1 Ω μ)
    (b : Fin 1 → (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ)
    (Y : Time → Ω → Fin 1 → ℝ) (hY : IsAmbientAdditiveSolution D b x Y)
    (M : ℝ≥0) (hb : ∀ y, |b 0 y| ≤ (M : ℝ)) (T t : Time) (ht : t ≤ T) (q : ℝ≥0) :
    (∫ ω, Real.exp ((q : ℝ) * |Y t ω 0|) ∂μ) ≤
      Real.exp ((q : ℝ) * (|x 0| + (M : ℝ) * (T : ℝ))) *
        (2 * Real.exp ((T : ℝ) * ((q : ℝ) * Real.sqrt 2) ^ 2 / 2)) := by
  let A := Real.exp ((q : ℝ) * (|x 0| + (M : ℝ) * (T : ℝ)))
  have he := (brownian_integrable_exp_abs D t ((q : ℝ) * Real.sqrt 2)).const_mul A
  have hi := integral_mono_ae (additive_integrable_exp_abs D b x Y hY M hb t q) he
    (by
      filter_upwards [additive_growth D b x Y hY M hb] with ω hg
      have hh : |Y t ω 0| ≤ |x 0| + Real.sqrt 2 *
          |D.B 0 t ω - D.B 0 0 ω| + (M : ℝ) * (T : ℝ) :=
        (hg t).trans (add_le_add_right (mul_le_mul_of_nonneg_left
          (show (t : ℝ) ≤ T from ht) M.coe_nonneg) _)
      calc
        _ ≤ Real.exp ((q : ℝ) * (|x 0| + Real.sqrt 2 *
            |D.B 0 t ω - D.B 0 0 ω| + (M : ℝ) * (T : ℝ))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh q.coe_nonneg)
        _ = _ := by
          rw [abs_of_nonneg (mul_nonneg q.coe_nonneg (Real.sqrt_nonneg _))]
          dsimp only [A]
          rw [← Real.exp_add]
          congr 1
          ring)
  rw [integral_const_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (brownian_integral_exp_abs_le D T t ht _)
    (Real.exp_pos _).le)

/-- Polynomial powers of the inverse Lamperti coordinate have finite product
integrals on every deterministic horizon. -/
theorem additive_sinh_power_horizon_integrable (D : BrownianBasis 1 Ω μ)
    (b : Fin 1 → (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ)
    (Y : Time → Ω → Fin 1 → ℝ) (hY : IsAmbientAdditiveSolution D b x Y)
    (M : ℝ≥0) (hb : ∀ y, |b 0 y| ≤ (M : ℝ)) (T : Time) (k : ℕ) :
    Integrable (horizonIntegrand (fun t ω => Real.sinh (Y t ω 0) ^ k) T) (volume.prod μ) := by
  let C := Real.exp ((k : ℝ) * (|x 0| + (M : ℝ) * (T : ℝ))) *
    (2 * Real.exp ((T : ℝ) * ((k : ℝ) * Real.sqrt 2) ^ 2 / 2))
  apply horizon_integrable_of_integral_norm_bound D.filtration (fun t ω => Real.sinh (Y t ω 0) ^ k)
    (fun t => (show Continuous (fun z : Fin 1 → ℝ => Real.sinh (z 0) ^ k) by fun_prop).comp_stronglyMeasurable (hY.adapted t))
    (hY.continuous.mono fun _ hc => (Real.continuous_sinh.comp ((continuous_apply 0).comp hc)).pow k)
    (fun t => additive_sinh_power_integrable D b x Y hY M hb t k) T C (by positivity)
  intro t ht
  apply (integral_mono_ae (additive_sinh_power_integrable D b x Y hY M hb t k).norm
    (additive_integrable_exp_abs D b x Y hY M hb t k) (Eventually.of_forall fun ω => ?_)).trans
      (additive_integral_exp_abs_le D b x Y hY M hb T t ht k)
  change ‖Real.sinh (Y t ω 0) ^ k‖ ≤ Real.exp ((k : ℝ) * |Y t ω 0|)
  rw [norm_pow, Real.norm_eq_abs, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sinh_le_exp_abs _) k

/-- The precise common-time `arsinh` growth estimate for every affine scalar solution. -/
theorem affine_arsinh_growth (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X) :
    ∃ M : ℝ≥0, ∀ᵐ ω ∂μ, ∀ t, |Real.arsinh (X t ω)| ≤ |Real.arsinh x| +
      Real.sqrt 2 * |D.B 0 t ω - D.B 0 0 ω| + (M : ℝ) * (t : ℝ) := by
  obtain ⟨C, hC⟩ := exists_bound_lampertiRemainder (⟨-c / 2, d / 2⟩ : ℂ) 1 0
  let M : ℝ≥0 := ⟨|C|, abs_nonneg C⟩
  exact ⟨M, additive_growth D _ _ _ (affine_arsinh_ambient D c d x X hX) M
    (fun y => (hC y).trans (le_abs_self C))⟩

/-- All polynomial moments of every actual affine scalar solution are finite. -/
theorem affine_power_integrable (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X)
    (t : Time) (k : ℕ) : Integrable (fun ω => X t ω ^ k) μ := by
  obtain ⟨C, hC⟩ := exists_bound_lampertiRemainder (⟨-c / 2, d / 2⟩ : ℂ) 1 0
  let M : ℝ≥0 := ⟨|C|, abs_nonneg C⟩
  simpa only [Real.sinh_arsinh] using additive_sinh_power_integrable D _ _ _
    (affine_arsinh_ambient D c d x X hX) M (fun y => (hC y).trans (le_abs_self C)) t k

/-- The product integrability required by the actual finite-energy Itô bridge. -/
theorem affine_power_horizon_integrable (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X)
    (T : Time) (k : ℕ) :
    Integrable (horizonIntegrand (fun t ω => X t ω ^ k) T) (volume.prod μ) := by
  obtain ⟨C, hC⟩ := exists_bound_lampertiRemainder (⟨-c / 2, d / 2⟩ : ℂ) 1 0
  let M : ℝ≥0 := ⟨|C|, abs_nonneg C⟩
  simpa only [Real.sinh_arsinh] using additive_sinh_power_horizon_integrable D _ _ _
    (affine_arsinh_ambient D c d x X hX) M (fun y => (hC y).trans (le_abs_self C)) T k

omit [MeasurableSpace Ω] in
theorem horizonIntegrand_add (H J : Time → Ω → ℝ) (T : Time) :
    horizonIntegrand (fun t ω => H t ω + J t ω) T =
      fun z => horizonIntegrand H T z + horizonIntegrand J T z := by
  funext z
  by_cases hz : z ∈ itoTimeWindow T <;> simp [horizonIntegrand, hz]

omit [MeasurableSpace Ω] in
theorem horizonIntegrand_const_mul (c : ℝ) (H : Time → Ω → ℝ) (T : Time) :
    horizonIntegrand (fun t ω => c * H t ω) T = fun z => c * horizonIntegrand H T z := by
  funext z
  by_cases hz : z ∈ itoTimeWindow T <;> simp [horizonIntegrand, hz]

theorem affine_polynomial_integrable (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X)
    (t : Time) (p : Polynomial ℝ) : Integrable (fun ω => p.eval (X t ω)) μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      convert hp.add hq using 1
      funext ω
      exact Polynomial.eval_add
  | monomial k a =>
      simpa only [Polynomial.eval_monomial] using (affine_power_integrable D c d x X hX t k).const_mul a

theorem affine_polynomial_horizon_integrable (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X)
    (T : Time) (p : Polynomial ℝ) :
    Integrable (horizonIntegrand (fun t ω => p.eval (X t ω)) T) (volume.prod μ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      convert hp.add hq using 1
      funext z
      simp only [Polynomial.eval_add, horizonIntegrand_add, Pi.add_apply]
  | monomial k a =>
      simpa only [Polynomial.eval_monomial, horizonIntegrand_const_mul] using
        (affine_power_horizon_integrable D c d x X hX T k).const_mul a

theorem polynomial_product_integrable (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X)
    (T : Time) (p : Polynomial ℝ) :
    Integrable (fun z : ℝ × Ω => p.eval (X z.1.toNNReal z.2))
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod μ) := by
  have h := affine_polynomial_horizon_integrable D c d x X hX T p
  rw [Measure.restrict_prod_eq_prod_univ]
  apply (integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ)).mp
  have he : Ioc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Ω) = Prod.fst ⁻¹' Ioc 0 (T : ℝ) := by
    ext z
    simp
  rw [he]
  exact h

theorem primal_power_integrable (D : BrownianBasis 1 Ω μ) (s : ℂ) (n : ℕ) (x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (drift s n) D x X)
    (t : Time) (k : ℕ) : Integrable (fun ω => X t ω ^ k) μ :=
  affine_power_integrable D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x X hX t k

theorem dual_power_integrable (D : BrownianBasis 1 Ω μ) (s : ℂ) (n : ℕ) (x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (dualDrift s n) D x X)
    (t : Time) (k : ℕ) : Integrable (fun ω => X t ω ^ k) μ := by
  apply affine_power_integrable D (2 * (n : ℝ) + 2 * s.re) (-(2 * s.im)) x X _ t k
  simpa only [IsScalarSolution, dualDrift, sub_eq_add_neg] using hX

end ScalarMoments
end HuaPickrell
