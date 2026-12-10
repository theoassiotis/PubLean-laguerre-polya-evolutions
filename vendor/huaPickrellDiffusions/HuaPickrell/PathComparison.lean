module

public import HuaPickrell.LampertiPaths
public import HuaPickrell.ReciprocalDrift
public import LaguerreEvolution.Internal.IntegralGronwallBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic

/-! Synchronous comparison and pathwise uniqueness, including coincident starts. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace HuaPickrell

private theorem square_sub_eq_integral {u b : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hb : IntervalIntegrable b volume 0 T)
    (heq : ∀ t ∈ Icc 0 T, u t = u 0 + ∫ r in (0 : ℝ)..t, b r) :
    u T ^ 2 - u 0 ^ 2 = ∫ r in (0 : ℝ)..T, 2 * (u r * b r) := by
  let v := fun t => u 0 + ∫ r in (0 : ℝ)..t, b r
  have h0 : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => u 0) 0 T :=
    (LipschitzWith.const (u 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hv : AbsolutelyContinuousOnInterval v 0 T :=
    hconst.fun_add (hb.absolutelyContinuousOnInterval_intervalIntegral h0)
  have hsq : AbsolutelyContinuousOnInterval (fun t => v t ^ 2) 0 T := by
    simpa only [pow_two] using hv.fun_mul hv
  have hD := hsq.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hT] at hD ⊢
  have hvT : v T = u T := (heq T ⟨hT, le_rfl⟩).symm
  rw [← hvT]
  have hv0 : v 0 = u 0 := by simp [v]
  rw [← hv0]
  rw [← hD]
  apply integral_congr_ae
  have hae := ae_restrict_of_ae (μ := volume) (s := Ioc (0 : ℝ) T) hb.ae_hasDerivAt_integral
  filter_upwards [hae, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hd ht
  have htcc : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have htU : t ∈ uIcc (0 : ℝ) T := by rwa [uIcc_of_le hT]
  have := ((hd htU 0 h0).const_add (u 0)).pow 2
  change HasDerivAt (fun t => v t ^ 2) _ t at this
  have hvt : v t = u t := (heq t htcc).symm
  rw [this.deriv]
  change 2 * v t ^ (2 - 1) * b t = _
  rw [hvt]
  ring

private theorem additiveParticleDrift_energy (s : ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Chamber n, Strict x → Strict y →
      (∑ i, 2 * ((x.val i - y.val i) * (additiveParticleDrift s i x -
        additiveParticleDrift s i y))) ≤ C * ∑ i, (x.val i - y.val i) ^ 2 := by
  classical
  choose L hL using exists_lipschitz_lampertiRemainder s n
  refine ⟨2 * (∑ i, (L i : ℝ)), by positivity, fun x y hx hy => ?_⟩
  let E : ℝ := ∑ i, (x.val i - y.val i) ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hCoord (i : Fin n) : |x.val i - y.val i| ≤ Real.sqrt E := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt hE]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x.val j - y.val j)) (Finset.mem_univ i)
  have hNorm : ‖x.val - y.val‖ ≤ Real.sqrt E :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => hCoord i
  have hproduct (i : Fin n) : (x.val i - y.val i) *
      (lampertiRemainder s n i x.val - lampertiRemainder s n i y.val) ≤ (L i : ℝ) * E := by
    have hLip : |lampertiRemainder s n i x.val - lampertiRemainder s n i y.val| ≤
        (L i : ℝ) * ‖x.val - y.val‖ := by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using (hL i).dist_le_mul x.val y.val
    have h := mul_le_mul (hCoord i)
      (hLip.trans (mul_le_mul_of_nonneg_left hNorm (L i).coe_nonneg))
      (abs_nonneg _) (Real.sqrt_nonneg E)
    rw [← abs_mul] at h
    calc
      _ ≤ |(x.val i - y.val i) *
          (lampertiRemainder s n i x.val - lampertiRemainder s n i y.val)| := le_abs_self _
      _ ≤ Real.sqrt E * ((L i : ℝ) * Real.sqrt E) := h
      _ = (L i : ℝ) * E := by rw [mul_left_comm, ← pow_two, Real.sq_sqrt hE]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hproduct i)
  rw [← Finset.sum_mul] at hsum
  have hrec := reciprocalDrift_dissipative x y hx hy
  simp only [additiveParticleDrift]
  simp_rw [show ∀ c a b d e : ℝ, 2 * (c * ((a + b) - (d + e))) =
    2 * (c * (a - d)) + 2 * (c * (b - e)) by intros; ring]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change _ ≤ 2 * (∑ i, (L i : ℝ)) * E
  linarith only [hrec, hsum]

set_option backward.isDefEq.respectTransparency false in
/-- Squared-distance bound using the common-noise equations on a finite prefix. -/
theorem additiveParticleDrift_synchronous_prefix (s : ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : Time → Chamber n) (T : Time),
      Continuous X → Continuous Y →
      (∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), Strict (X r.toNNReal) ∧ Strict (Y r.toNNReal)) →
      (∀ (t : Time), t ≤ T → ∀ i, IntervalIntegrable
        (fun r : ℝ => additiveParticleDrift s i (X r.toNNReal) -
          additiveParticleDrift s i (Y r.toNNReal)) volume 0 (t : ℝ)) →
      (∀ (t : Time), t ≤ T → ∀ i, (X t).val i - (Y t).val i = (X 0).val i - (Y 0).val i +
        ∫ r in (0 : ℝ)..(t : ℝ), additiveParticleDrift s i (X r.toNNReal) -
          additiveParticleDrift s i (Y r.toNNReal)) →
      (∑ i, ((X T).val i - (Y T).val i) ^ 2) ≤
        (∑ i, ((X 0).val i - (Y 0).val i) ^ 2) * Real.exp (C * (T : ℝ)) := by
  obtain ⟨C, hC, hE⟩ := additiveParticleDrift_energy s n
  refine ⟨C, hC, fun X Y T hX hY hStrict hInt hEq => ?_⟩
  let u := fun i (r : ℝ) => (X r.toNNReal).val i - (Y r.toNNReal).val i
  let b := fun i (r : ℝ) => additiveParticleDrift s i (X r.toNNReal) -
    additiveParticleDrift s i (Y r.toNNReal)
  let E := fun r : ℝ => ∑ i, u i r ^ 2
  have hu (i : Fin n) : Continuous (u i) := by
    have hco : Continuous (fun z : Chamber n => z.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (hco.comp (hX.comp continuous_real_toNNReal)).sub
      (hco.comp (hY.comp continuous_real_toNNReal))
  have hc : Continuous E := continuous_finsetSum _ fun i _ => (hu i).pow 2
  have hnon : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), 0 ≤ E t :=
    fun _ _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hbound : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), E t ≤ E 0 + C * ∫ r in (0 : ℝ)..t, E r := by
    intro t ht
    have hti (i : Fin n) : IntervalIntegrable (b i) volume 0 t := by
      simpa only [Real.coe_toNNReal t ht.1] using hInt t.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr ht.2) i
    have heq (i : Fin n) r (hr : r ∈ Icc (0 : ℝ) t) :
        u i r = u i 0 + ∫ x in (0 : ℝ)..r, b i x := by
      simpa only [u, b, Real.toNNReal_zero, Real.coe_toNNReal r hr.1] using hEq r.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans ht.2)) i
    have hsq (i : Fin n) := square_sub_eq_integral ht.1 (hti i) (heq i)
    have hi (i : Fin n) : IntervalIntegrable (fun r => 2 * (u i r * b i r)) volume 0 t :=
      ((hti i).continuousOn_mul (hu i).continuousOn).const_mul 2
    have henergy : E t - E 0 = ∫ r in (0 : ℝ)..t, ∑ i, 2 * (u i r * b i r) := by
      dsimp only [E]
      rw [← Finset.sum_sub_distrib]
      simp_rw [hsq]
      rw [intervalIntegral.integral_finsetSum (fun i _ => hi i)]
    have hA : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) t),
        Strict (X r.toNNReal) ∧ Strict (Y r.toNNReal) :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl) hStrict
    have hI : IntegrableOn (fun r => ∑ i, 2 * (u i r * b i r)) (Ioc (0 : ℝ) t) volume :=
      integrable_finsetSum Finset.univ fun i _ => (hi i).1
    have hle : (∫ r in (0 : ℝ)..t, ∑ i, 2 * (u i r * b i r)) ≤
        C * ∫ r in (0 : ℝ)..t, E r := by
      rw [← intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_mono_ae_restrict
        hI
        ((hc.intervalIntegrable 0 t).const_mul C).1
        (hA.mono fun r hr => hE (X r.toNNReal) (Y r.toNNReal) hr.1 hr.2)
    linarith only [henergy, hle]
  have h := LaguerreGeneral.Internal.continuous_volterra_le_exp E hc (E 0) C (T : ℝ)
    (hnon 0 ⟨le_rfl, T.coe_nonneg⟩) hC hnon hbound (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
  simpa only [E, u, Real.toNNReal_coe, Real.toNNReal_zero] using h

/-- Squared-distance bound for additive Hua–Pickrell equations driven by a common noise path.
The paths may lie on the chamber boundary at exceptional times. -/
theorem additiveParticleDrift_synchronous (s : ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : Time → Chamber n),
      Continuous X → Continuous Y →
      (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (X r.toNNReal) ∧ Strict (Y r.toNNReal)) →
      (∀ (t : Time) i, IntervalIntegrable
        (fun r : ℝ => additiveParticleDrift s i (X r.toNNReal) -
          additiveParticleDrift s i (Y r.toNNReal)) volume 0 (t : ℝ)) →
      (∀ (t : Time) i, (X t).val i - (Y t).val i = (X 0).val i - (Y 0).val i +
        ∫ r in (0 : ℝ)..(t : ℝ), additiveParticleDrift s i (X r.toNNReal) -
          additiveParticleDrift s i (Y r.toNNReal)) →
      ∀ t : Time, (∑ i, ((X t).val i - (Y t).val i) ^ 2) ≤
        (∑ i, ((X 0).val i - (Y 0).val i) ^ 2) * Real.exp (C * (t : ℝ)) := by
  obtain ⟨C, hC, h⟩ := additiveParticleDrift_synchronous_prefix s n
  refine ⟨C, hC, fun X Y hX hY hStrict hInt hEq T => ?_⟩
  exact h X Y T hX hY
    (ae_mono (Measure.restrict_mono (fun _ hr => hr.1) le_rfl) hStrict)
    (fun t _ => hInt t) (fun t _ => hEq t)

/-- Synchronous stability of two original solutions, even at coinciding starts. -/
theorem isHPSolution_synchronous (s : ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (D : BrownianBasis n Ω μ) {x y : Chamber n} {X Y : Time → Ω → Chamber n},
      IsHPSolution s D x X → IsHPSolution s D y Y →
      ∀ᵐ ω ∂μ, ∀ t : Time,
        (∑ i, ((arsinhChamber (X t ω)).val i - (arsinhChamber (Y t ω)).val i) ^ 2) ≤
        (∑ i, ((arsinhChamber x).val i - (arsinhChamber y).val i) ^ 2) * Real.exp (C * (t : ℝ)) := by
  obtain ⟨C, hC, h⟩ := additiveParticleDrift_synchronous s n
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ D x y X Y hX hY
  filter_upwards [arsinh_equation_of_isHPSolution D hX, arsinh_equation_of_isHPSolution D hY,
    hX.1.initial, hY.1.initial, hX.1.continuous, hY.1.continuous, hX.2, hY.2]
      with ω hx hy hx0 hy0 hXc hYc hsX hsY
  let U := fun t => arsinhChamber (X t ω)
  let V := fun t => arsinhChamber (Y t ω)
  have hu := (continuous_arsinhChamber n).comp hXc
  have hv := (continuous_arsinhChamber n).comp hYc
  have hu0 : U 0 = arsinhChamber x := congrArg arsinhChamber hx0
  have hv0 : V 0 = arsinhChamber y := congrArg arsinhChamber hy0
  have hs : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (U r.toNNReal) ∧ Strict (V r.toNNReal) :=
    (hsX.and hsY).mono fun _ hh =>
      ⟨Real.arsinh_strictMono.comp hh.1, Real.arsinh_strictMono.comp hh.2⟩
  have hInt (t : Time) i := (hx t i).1.sub (hy t i).1
  have heq (t : Time) i : (U t).val i - (V t).val i = (U 0).val i - (V 0).val i +
      ∫ r in (0 : ℝ)..(t : ℝ), additiveParticleDrift s i (U r.toNNReal) -
        additiveParticleDrift s i (V r.toNNReal) := by
    rw [hu0, hv0, intervalIntegral.integral_sub (hx t i).1 (hy t i).1,
      intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    have h₁ := (hx t i).2
    have h₂ := (hy t i).2
    change (U t).val i = _ at h₁
    change (V t).val i = _ at h₂
    linarith only [h₁, h₂]
  intro t
  have hb := h U V hu hv hs hInt heq t
  rw [hu0, hv0] at hb
  exact hb

/-- Two Hua–Pickrell solutions on the same Brownian basis are indistinguishable. -/
theorem isHPSolution_pathwise_unique {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (D : BrownianBasis n Ω μ)
    {s : ℂ} {x : Chamber n} {X Y : Time → Ω → Chamber n}
    (hX : IsHPSolution s D x X) (hY : IsHPSolution s D x Y) :
    ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω := by
  obtain ⟨_, _, h⟩ := isHPSolution_synchronous s n
  filter_upwards [h D hX hY] with ω hω
  intro t
  apply (Function.LeftInverse.injective (@sinhChamber_arsinhChamber n))
  apply Subtype.ext
  funext i
  have hz : (∑ j, ((arsinhChamber (X t ω)).val j -
      (arsinhChamber (Y t ω)).val j) ^ 2) ≤ 0 := by simpa using hω t
  have hb := Finset.single_le_sum (s := Finset.univ)
    (fun j _ => sq_nonneg ((arsinhChamber (X t ω)).val j -
      (arsinhChamber (Y t ω)).val j)) (Finset.mem_univ i)
  have he : ((arsinhChamber (X t ω)).val i -
      (arsinhChamber (Y t ω)).val i) ^ 2 = 0 :=
    le_antisymm (hb.trans hz) (sq_nonneg _)
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)

end HuaPickrell
