module

public import HuaPickrell.AdditiveEuler
public import HuaPickrell.EndpointSemigroup
public import HuaPickrell.ScalarMoments
public import HuaPickrell.FinitePaths
import Mathlib.Tactic

/-! Canonical actual scalar affine Hua–Pickrell transition kernels, before any
analytic transition density is supplied. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HuaPickrell.ScalarEndpoint

set_option backward.isDefEq.respectTransparency false

open EndpointSemigroup

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def parameter (c d : ℝ) : ℂ := ⟨-c / 2, d / 2⟩

noncomputable def additiveDrift (c d : ℝ) (y : Fin 1 → ℝ) (i : Fin 1) : ℝ :=
  lampertiRemainder (parameter c d) 1 i y

theorem exists_lipschitz_additiveDrift (c d : ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (additiveDrift c d) := by
  obtain ⟨L, hL⟩ := exists_lipschitz_lampertiRemainder (parameter c d) 1 0
  refine ⟨L, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  apply (dist_pi_le_iff (mul_nonneg L.prop dist_nonneg)).mpr
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact hL.dist_le_mul y z

/-- The canonical scalar endpoint, with the actual variance-two additive driver. -/
noncomputable def endpoint (c d : ℝ) (t : Time) (p : ℝ × BrownianField 1) : ℝ :=
  Real.sinh (AdditiveEuler.endpoint (additiveDrift c d)
    (t, (fun _ => Real.arsinh p.1), (fun u i => Real.sqrt 2 * p.2 u i)) 0)

theorem measurable_endpoint (c d : ℝ) (t : Time) : Measurable (endpoint c d t) := by
  obtain ⟨L, hL⟩ := exists_lipschitz_additiveDrift c d
  have hx : Measurable (fun p : ℝ × BrownianField 1 => fun _ : Fin 1 => Real.arsinh p.1) :=
    Measurable.of_eval fun _ => Real.continuous_arsinh.measurable.comp measurable_fst
  have hW : Measurable (fun p : ℝ × BrownianField 1 =>
      fun u i => Real.sqrt 2 * p.2 u i) := by
    apply Measurable.of_eval
    intro u
    apply Measurable.of_eval
    intro i
    exact measurable_const.mul (measurable_snd.eval.eval)
  have he := AdditiveEuler.measurable_endpoint_comp hL (T := fun _ => t) measurable_const hx hW
  exact Real.continuous_sinh.measurable.comp (he.eval (a := 0))

/-- Real interval translation for the nonnegative-time path convention. -/
theorem translate_setIntegral (f : Time → ℝ) (r t : Time) :
    (∫ u in Ioc (0 : ℝ) (t : ℝ), f (r + u.toNNReal)) =
      ∫ u in Ioc (r : ℝ) ((r + t : Time) : ℝ), f u.toNNReal := by
  rw [← intervalIntegral.integral_of_le (μ := volume) (a := (0 : ℝ)) (b := (t : ℝ)) t.prop,
    ← intervalIntegral.integral_of_le (μ := volume) (a := (r : ℝ)) (b := ((r + t : Time) : ℝ)) (NNReal.coe_le_coe.mpr (le_self_add : r ≤ r + t))]
  calc
    _ = ∫ u in (0 : ℝ)..(t : ℝ), f (((r : ℝ) + u).toNNReal) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu0 : (0 : ℝ) ≤ u := (le_min le_rfl t.prop).trans hu.1
      change f (r + u.toNNReal) = f (((r : ℝ) + u).toNNReal)
      apply congrArg f
      symm
      have hr : (r : ℝ).toNNReal = r := Real.toNNReal_coe
      exact (Real.toNNReal_add r.prop hu0).trans
        (congrArg (fun z : Time => z + u.toNNReal) hr)
    _ = _ := by
      have H := intervalIntegral.integral_comp_add_left (f := fun v : ℝ => f v.toNNReal)
        (a := (0 : ℝ)) (b := (t : ℝ)) (r : ℝ)
      simpa only [add_zero, NNReal.coe_add] using H

/-- A deterministic additive equation restarts at every real translated time. -/
theorem restart_equation {b : (Fin 1 → ℝ) → Fin 1 → ℝ}
    {Y : Time → Fin 1 → ℝ} {B : Fin 1 → Time → ℝ} {y : Fin 1 → ℝ}
    (hb : Continuous b) (hY : Continuous Y)
    (heq : ∀ t i, Y t i = y i + Real.sqrt 2 * (B i t - B i 0) +
      ∫ u in Ioc (0 : ℝ) (t : ℝ), b (Y u.toNNReal) i)
    (r t : Time) (i : Fin 1) :
    Y (r + t) i = Y r i + Real.sqrt 2 * (B i (r + t) - B i r) +
      ∫ u in Ioc (0 : ℝ) (t : ℝ), b (Y (r + u.toNNReal)) i := by
  let f : Time → ℝ := fun u => b (Y u) i
  have hc : Continuous (fun u : ℝ => f u.toNNReal) :=
    (continuous_apply i).comp (hb.comp (hY.comp continuous_real_toNNReal))
  have hI := intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable (μ := volume) 0 ((r + t : Time) : ℝ))
    (hc.intervalIntegrable (μ := volume) 0 (r : ℝ))
  rw [intervalIntegral.integral_of_le (μ := volume) (a := (0 : ℝ)) (b := ((r + t : Time) : ℝ)) (show (0 : ℝ) ≤ ((r + t : Time) : ℝ) from (r + t).prop),
    intervalIntegral.integral_of_le (μ := volume) (a := (0 : ℝ)) (b := (r : ℝ)) r.prop,
    intervalIntegral.integral_of_le (μ := volume) (a := (r : ℝ)) (b := ((r + t : Time) : ℝ)) (NNReal.coe_le_coe.mpr (le_self_add : r ≤ r + t))] at hI
  rw [show (fun u : ℝ => b (Y (r + u.toNNReal)) i) = (fun u => f (r + u.toNNReal)) from rfl,
    translate_setIntegral, ← hI, heq (r + t) i, heq r i]
  dsimp [f]
  ring

/-- Every actual affine scalar trajectory is represented by the same endpoint
functional after every deterministic restart in its supplied filtration. -/
theorem isEndpointTrajectory (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X) :
    IsEndpointTrajectory D (endpoint c d) x X := by
  have hA := ScalarMoments.affine_arsinh_ambient D c d x X hX
  obtain ⟨L, hL⟩ := exists_lipschitz_additiveDrift c d
  refine ⟨fun t => (hX.adapted t).measurable, hX.initial, fun r t => ?_⟩
  filter_upwards [hA.continuous, hA.equation] with ω hc he
  let Y : Time → Fin 1 → ℝ := fun u _ => Real.arsinh (X u ω)
  have hY : Continuous Y := hc
  have hrestart (u : Time) (i : Fin 1) :
      Y (r + u) i = Y r i +
        ((Real.sqrt 2 * (D.B i (r + u) ω - D.B i r ω)) -
          (Real.sqrt 2 * (D.B i (r + 0) ω - D.B i r ω))) +
        ∫ v in Ioc (0 : ℝ) (u : ℝ), additiveDrift c d (Y (r + v.toNNReal)) i := by
    simpa only [add_zero, sub_self, mul_zero, sub_zero] using
      restart_equation hL.continuous hY he r u i
  have hE := AdditiveEuler.endpoint_eq_of_coordinate_equations hL
    (hY.comp (continuous_const.add continuous_id))
    (fun u _ i => hrestart u i) (T := t)
  have hh := congrArg (fun y : Fin 1 → ℝ => Real.sinh (y 0)) hE
  simpa [endpoint, futureField, Y, Function.comp_def] using hh.symm

 theorem exists_endpointTrajectory (D : BrownianBasis 1 Ω μ) (c d x : ℝ) :
    ∃ X : Time → Ω → ℝ, IsEndpointTrajectory D (endpoint c d) x X := by
  obtain ⟨X, hX, _⟩ := exists_unique_scalarSolution_affine D c d x
  exact ⟨X, isEndpointTrajectory D c d x X hX⟩

/-- A named canonical scalar affine Markov semigroup, without a density claim. -/
noncomputable def semigroup (c d : ℝ) : MarkovSemigroup ℝ :=
  canonicalMarkovSemigroup (endpoint c d) (measurable_endpoint c d)
    (exists_endpointTrajectory (referenceBasis 1) c d)

 theorem semigroup_kernel (c d : ℝ) (t : Time) :
    (semigroup c d).kernel t = endpointKernel (endpoint c d) t := rfl

/-- Full supplied-past transition law on every actual Brownian basis. -/
theorem hasTransitionLaw (D : BrownianBasis 1 Ω μ) (c d x : ℝ)
    (X : Time → Ω → ℝ) (hX : IsScalarSolution (fun z => c * z + d) D x X) :
    HasTransitionLaw D (semigroup c d) X :=
  hasTransitionLaw_canonical_of_endpoint (endpoint c d) (measurable_endpoint c d)
    (exists_endpointTrajectory (referenceBasis 1) c d) D (isEndpointTrajectory D c d x X hX)

 theorem exists_unique_scalarSolution_with_transition (D : BrownianBasis 1 Ω μ) (c d x : ℝ) :
    ∃ X : Time → Ω → ℝ, IsScalarSolution (fun z => c * z + d) D x X ∧
      (∀ Y : Time → Ω → ℝ, IsScalarSolution (fun z => c * z + d) D x Y →
        ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω) ∧ HasTransitionLaw D (semigroup c d) X := by
  obtain ⟨X, hX, huniq⟩ := exists_unique_scalarSolution_affine D c d x
  exact ⟨X, hX, huniq, hasTransitionLaw D c d x X hX⟩

universe u v

/-- Any supplied affine scalar diffusion family equals the canonical semigroup.
A single actual basis in its source universe suffices to compare marginals. -/
theorem semigroup_eq_of_isScalarDiffusion (c d : ℝ) {P : MarkovSemigroup ℝ}
    {p : TransitionDensity} (hP : IsScalarDiffusion.{u} (fun z => c * z + d) P p) :
    P = semigroup c d := by
  obtain ⟨Ξ, m, ν, hν, ⟨D⟩⟩ := exists_brownianBasis.{u} 1
  let _ : MeasurableSpace Ξ := m
  let _ : IsProbabilityMeasure ν := hν
  have hk : P.kernel = (semigroup c d).kernel := by
    funext t
    ext x : 1
    obtain ⟨X, hX, _, hPX⟩ := hP.1 Ξ ν D x
    rw [← measure_map_eq_kernel_of_initial hPX hX.initial t,
      ← measure_map_eq_kernel_of_initial (hasTransitionLaw D c d x X hX) hX.initial t]
  have hext : ∀ (A B : MarkovSemigroup ℝ), A.kernel = B.kernel → A = B := by
    intro A B h
    cases A
    cases B
    cases h
    rfl
  exact hext P (semigroup c d) hk

/-- The same affine diffusion semigroup and the same supplied density work in
every probability-space universe. No density is constructed by this theorem. -/
theorem isScalarDiffusion_changeUniverse (c d : ℝ) {P : MarkovSemigroup ℝ}
    {p : TransitionDensity} (hP : IsScalarDiffusion.{u} (fun z => c * z + d) P p) :
    IsScalarDiffusion.{v} (fun z => c * z + d) P p := by
  have hEq := semigroup_eq_of_isScalarDiffusion c d hP
  refine ⟨?_, hP.2⟩
  intro Ξ m ν hν D x
  obtain ⟨X, hX, huniq, hLaw⟩ := exists_unique_scalarSolution_with_transition D c d x
  exact ⟨X, hX, huniq, hEq ▸ hLaw⟩

 theorem isScalarDiffusion_primal_changeUniverse {s : ℂ} {n : ℕ}
    {P : MarkovSemigroup ℝ} {p : TransitionDensity}
    (hP : IsScalarDiffusion.{u} (drift s n) P p) : IsScalarDiffusion.{v} (drift s n) P p :=
  isScalarDiffusion_changeUniverse (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) hP

 theorem isScalarDiffusion_dual_changeUniverse {s : ℂ} {n : ℕ}
    {P : MarkovSemigroup ℝ} {p : TransitionDensity}
    (hP : IsScalarDiffusion.{u} (dualDrift s n) P p) : IsScalarDiffusion.{v} (dualDrift s n) P p := by
  have hb : dualDrift s n = fun z => (2 * (n : ℝ) + 2 * s.re) * z + -(2 * s.im) := by
    funext z
    simp only [dualDrift, sub_eq_add_neg]
  rw [hb] at hP ⊢
  exact isScalarDiffusion_changeUniverse _ _ hP

end HuaPickrell.ScalarEndpoint
