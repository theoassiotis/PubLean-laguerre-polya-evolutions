module

public import HuaPickrell.Definitions
public import Mathlib.Analysis.ODE.DiscreteGronwall
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Product-measurable Euler endpoint maps for additive integral equations.

The horizon is rounded down to a rational grid. This is essential for joint
product measurability on arbitrary fields: variable-time evaluation on an
uncountable product is not measurable in general. On continuous solution
paths the rounded horizons converge to the requested horizon.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HuaPickrell.AdditiveEuler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Field (n : ℕ) := Time → Row n
abbrev Input (n : ℕ) := Time × Row n × Field n

/-- Euler recursion with a fixed deterministic time step. -/
noncomputable def iterate {n : ℕ} (b : Row n → Row n) (h : Time)
    (x : Row n) (W : Field n) : ℕ → Row n
  | 0 => x
  | j + 1 => iterate b h x W j +
      (W ((j + 1 : ℕ) * h) - W ((j : ℕ) * h)) + (h : ℝ) • b (iterate b h x W j)

@[simp] theorem iterate_zero {n : ℕ} (b : Row n → Row n) (h : Time)
    (x : Row n) (W : Field n) : iterate b h x W 0 = x := rfl

@[simp] theorem iterate_succ {n : ℕ} (b : Row n → Row n) (h : Time)
    (x : Row n) (W : Field n) (j : ℕ) :
    iterate b h x W (j + 1) = iterate b h x W j +
      (W ((j + 1 : ℕ) * h) - W ((j : ℕ) * h)) + (h : ℝ) • b (iterate b h x W j) := rfl

/-- The integer coding the rounded horizon. -/
noncomputable def horizonCode (q : ℕ) (T : Time) : ℕ := ⌊(q : ℝ) * (T : ℝ)⌋₊

/-- A countably valued time step, with `q` steps ending below the requested horizon. -/
noncomputable def mesh (q k : ℕ) : Time := (k : Time) / q / q

noncomputable def approximation {n : ℕ} (b : Row n → Row n) (m : ℕ)
    (p : Input n) : Row n :=
  iterate b (mesh (m + 1) (horizonCode (m + 1) p.1)) p.2.1 p.2.2 (m + 1)

/-- An everywhere-defined measurable endpoint functional, including on arbitrary fields. -/
noncomputable def endpoint {n : ℕ} (b : Row n → Row n) (p : Input n) : Row n :=
  fun i => limsup (fun m => approximation b m p i) atTop

theorem measurable_iterate {n : ℕ} {b : Row n → Row n} (hb : Measurable b)
    (h : Time) (j : ℕ) :
    Measurable (fun p : Row n × Field n => iterate b h p.1 p.2 j) := by
  induction j with
  | zero => exact measurable_fst
  | succ j ih =>
    exact ((ih.add ((measurable_snd.eval (a := ((j + 1 : ℕ) : Time) * h)).sub
      (measurable_snd.eval (a := (j : Time) * h)))).add
      ((hb.comp ih).const_smul (h : ℝ)))

theorem measurable_horizonCode (q : ℕ) : Measurable (horizonCode q) := by
  exact (measurable_const.mul NNReal.continuous_coe.measurable).nat_floor

theorem measurable_approximation {n : ℕ} {b : Row n → Row n}
    (hb : Measurable b) (m : ℕ) : Measurable (approximation b m) := by
  have h : Measurable (fun p : (Row n × Field n) × ℕ =>
      iterate b (mesh (m + 1) p.2) p.1.1 p.1.2 (m + 1)) :=
    measurable_from_prod_countable_left (α := Row n × Field n) (β := ℕ)
      (γ := Row n) fun k => measurable_iterate hb (mesh (m + 1) k) (m + 1)
  change Measurable (fun p : Input n =>
    iterate b (mesh (m + 1) (horizonCode (m + 1) p.1)) p.2.1 p.2.2 (m + 1))
  have hg : Measurable (fun p : Input n => (p.2, horizonCode (m + 1) p.1)) :=
    (measurable_snd : Measurable (fun p : Input n => p.2)).prodMk
      ((measurable_horizonCode (m + 1)).comp measurable_fst)
  have hh := h.comp hg
  exact hh

theorem measurable_endpoint {n : ℕ} {b : Row n → Row n} (hb : Measurable b) :
    Measurable (endpoint b) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.limsup fun m => (measurable_pi_apply i).comp (measurable_approximation hb m)

/-- A finite-prefix discrete Gronwall estimate, requiring no recurrence past `q`. -/
theorem finite_gronwall {e : ℕ → ℝ} {q : ℕ} {h L ε : ℝ}
    (he : ∀ j, 0 ≤ e j) (he0 : e 0 = 0)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hstep : ∀ j < q, e (j + 1) ≤ (1 + h * L) * e j + h * ε) :
    e q ≤ ((q : ℝ) * h * ε) * Real.exp ((q : ℝ) * h * L) := by
  let u : ℕ → ℝ := fun j => e (min j q)
  have hu : ∀ j ≥ 0, u (j + 1) ≤ (1 + h * L) * u j + h * ε := by
    intro j _
    by_cases hj : j < q
    · simpa [u, Nat.min_eq_left (Nat.le_of_lt hj), Nat.min_eq_left hj] using hstep j hj
    · have hj' : q ≤ j := Nat.le_of_not_gt hj
      simp only [u, Nat.min_eq_right hj', Nat.min_eq_right (hj'.trans (Nat.le_succ j))]
      nlinarith [he q, mul_nonneg hh hL, mul_nonneg hh hε]
  have H := discrete_gronwall (u := u) (b := fun _ => h * ε)
    (c := fun _ => h * L) (n₀ := 0) (by simp [u, he0]) hu
    (fun _ _ => mul_nonneg hh hL) (fun _ _ => mul_nonneg hh hε) (n := q) (Nat.zero_le q)
  simpa [u, he0, Finset.sum_const, Nat.Ico_zero_eq_range, nsmul_eq_mul, mul_assoc] using H

/-- An actual additive integral equation. No measurability of the supplied field
is required in this deterministic predicate. -/
def IsSolutionOn {n : ℕ} (b : Row n → Row n) (x : Row n) (W : Field n)
    (X : Time → Row n) (T : Time) : Prop :=
  Continuous X ∧ ∀ t : Time, t ≤ T →
    X t = x + (W t - W 0) + ∫ r in (0 : ℝ)..(t : ℝ), b (X r.toNNReal)

theorem IsSolutionOn.initial {n : ℕ} {b : Row n → Row n} {x : Row n}
    {W : Field n} {X : Time → Row n} {T : Time} (hX : IsSolutionOn b x W X T) : X 0 = x := by
  simpa using hX.2 0 (by positivity)

/-- The exact one-step defect is an integral of the drift oscillation. -/
theorem IsSolutionOn.step {n : ℕ} {b : Row n → Row n} {x : Row n}
    {W : Field n} {X : Time → Row n} {T : Time} (hX : IsSolutionOn b x W X T)
    (hb : Continuous b) (a h : Time) (ha : a + h ≤ T) :
    X (a + h) = X a + (W (a + h) - W a) + (h : ℝ) • b (X a) +
      ∫ r in (a : ℝ)..((a + h : Time) : ℝ), (b (X r.toNNReal) - b (X a)) := by
  have hc : Continuous (fun r : ℝ => b (X r.toNNReal)) :=
    hb.comp (hX.1.comp continuous_real_toNNReal)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp only [NNReal.coe_add, add_sub_cancel_left]
  have hi := intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable (μ := volume) 0 ((a + h : Time) : ℝ)) (hc.intervalIntegrable (μ := volume) 0 (a : ℝ))
  simp only [NNReal.coe_add] at hi
  rw [← hi, hX.2 (a + h) ha, hX.2 a ((le_self_add).trans ha)]
  abel

/-- Euler error bound from exact one-step residuals. -/
theorem error_bound_of_residual {n : ℕ} {b : Row n → Row n} {L : ℝ≥0}
    (hb : LipschitzWith L b) (x : Row n) (W : Field n) (X : Time → Row n)
    (h0 : X 0 = x) (h : Time) (q : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hres : ∀ j < q, ‖X ((j + 1 : ℕ) * h) -
      (X ((j : ℕ) * h) + (W ((j + 1 : ℕ) * h) - W ((j : ℕ) * h)) +
        (h : ℝ) • b (X ((j : ℕ) * h)))‖ ≤ (h : ℝ) * ε) :
    ‖iterate b h x W q - X ((q : ℕ) * h)‖ ≤
      ((q : ℝ) * (h : ℝ) * ε) * Real.exp ((q : ℝ) * (h : ℝ) * L) := by
  apply finite_gronwall (e := fun j => ‖iterate b h x W j - X ((j : ℕ) * h)‖)
    (fun _ => norm_nonneg _) (by simp [h0]) h.prop L.prop hε
  intro j hj
  let e := iterate b h x W j - X ((j : ℕ) * h)
  let d := b (iterate b h x W j) - b (X ((j : ℕ) * h))
  let R := X ((j + 1 : ℕ) * h) -
    (X ((j : ℕ) * h) + (W ((j + 1 : ℕ) * h) - W ((j : ℕ) * h)) +
      (h : ℝ) • b (X ((j : ℕ) * h)))
  have heq : iterate b h x W (j + 1) - X ((j + 1 : ℕ) * h) =
      (e + (h : ℝ) • d) - R := by
    dsimp [e, d, R]
    rw [smul_sub]
    abel
  rw [heq]
  calc
    ‖(e + (h : ℝ) • d) - R‖ ≤ ‖e + (h : ℝ) • d‖ + ‖R‖ := norm_sub_le _ _
    _ ≤ (‖e‖ + ‖(h : ℝ) • d‖) + (h : ℝ) * ε :=
      add_le_add (norm_add_le _ _) (hres j hj)
    _ ≤ (‖e‖ + (h : ℝ) * ((L : ℝ) * ‖e‖)) + (h : ℝ) * ε := by
      simp only [norm_smul, Real.norm_eq_abs]
      gcongr
      · exact le_of_eq (abs_of_nonneg (show 0 ≤ (h : ℝ) from h.prop))
      · exact hb.norm_sub_le _ _
    _ = (1 + (h : ℝ) * L) * ‖iterate b h x W j - X ((j : ℕ) * h)‖ +
        (h : ℝ) * ε := by dsimp [e]; ring

/-- Uniform drift oscillation controls the local integral defect. -/
theorem IsSolutionOn.residual_le {n : ℕ} {b : Row n → Row n} {x : Row n}
    {W : Field n} {X : Time → Row n} {T : Time} (hX : IsSolutionOn b x W X T)
    (hb : Continuous b) (a h : Time) (ha : a + h ≤ T) {ε : ℝ}
    (hosc : ∀ r ∈ Icc (a : ℝ) ((a + h : Time) : ℝ),
      ‖b (X r.toNNReal) - b (X a)‖ ≤ ε) :
    ‖X (a + h) - (X a + (W (a + h) - W a) + (h : ℝ) • b (X a))‖ ≤
      (h : ℝ) * ε := by
  have heq : X (a + h) - (X a + (W (a + h) - W a) + (h : ℝ) • b (X a)) =
      ∫ r in (a : ℝ)..((a + h : Time) : ℝ), (b (X r.toNNReal) - b (X a)) := by
    rw [hX.step hb a h ha]
    abel
  rw [heq]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (a : ℝ)) (b := ((a + h : Time) : ℝ)) (C := ε)
    (fun r hr => hosc r (by
      rw [uIoc_of_le (by exact_mod_cast le_add_of_nonneg_right h.prop)] at hr
      exact ⟨hr.1.le, hr.2⟩))
  simpa [NNReal.coe_add, abs_of_nonneg h.prop, mul_comm] using H

/-- Continuity of an actual solution supplies uniform consistency on every
compact time interval. -/
theorem IsSolutionOn.uniform_error_bound {n : ℕ} {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (h : Time) (q : ℕ),
      (q : Time) * h ≤ T → (h : ℝ) < δ →
      ‖iterate b h x W q - X ((q : Time) * h)‖ ≤
        ((q : ℝ) * (h : ℝ) * ε) * Real.exp ((q : ℝ) * (h : ℝ) * L) := by
  have hc : Continuous (fun r : ℝ => b (X r.toNNReal)) :=
    hb.continuous.comp (hX.1.comp continuous_real_toNNReal)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ)) |>.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  refine ⟨δ, hδ, fun h q hq hh => error_bound_of_residual hb x W X hX.initial h q hε.le ?_⟩
  intro j hj
  have hgrid : ((j + 1 : ℕ) : Time) * h = (j : Time) * h + h := by
    push_cast
    ring
  rw [hgrid]
  have ha0 : 0 ≤ ((j : Time) * h : ℝ) := by positivity
  have haj : ((j : Time) * h + h : Time) ≤ T := by
    rw [← hgrid]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_iff.mpr hj) h.prop).trans hq
  apply hX.residual_le hb.continuous _ _ haj
  intro r hr
  have hajR : (((j : Time) * h + h : Time) : ℝ) ≤ (T : ℝ) := by exact_mod_cast haj
  have haT : (((j : Time) * h : Time) : ℝ) ≤ (T : ℝ) := by
    have := h.prop
    simp only [NNReal.coe_add] at hajR
    linarith
  have hm := hmod r ⟨le_trans ha0 hr.1, hr.2.trans hajR⟩
    (((j : Time) * h : Time) : ℝ) ⟨ha0, haT⟩ (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
      simp only [NNReal.coe_add] at hr
      have hbound : r ≤ (((j : Time) * h : Time) : ℝ) + (h : ℝ) := hr.2
      linarith)
  simpa only [Real.toNNReal_coe, dist_eq_norm] using hm.le

/-- The endpoint time of the `m`th rounded Euler approximation. -/
noncomputable def roundedHorizon (m : ℕ) (T : Time) : Time :=
  (m + 1 : ℕ) * mesh (m + 1) (horizonCode (m + 1) T)

@[simp] theorem coe_roundedHorizon (m : ℕ) (T : Time) :
    (roundedHorizon m T : ℝ) =
      (⌊(m + 1 : ℝ) * (T : ℝ)⌋₊ : ℝ) / (m + 1 : ℝ) := by
  simp only [roundedHorizon, mesh, horizonCode, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
  push_cast
  field_simp

 theorem roundedHorizon_le (m : ℕ) (T : Time) : roundedHorizon m T ≤ T := by
  rw [← NNReal.coe_le_coe, coe_roundedHorizon, div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)]
  simpa [mul_comm] using Nat.floor_le (by positivity : 0 ≤ ((m : ℝ) + 1) * (T : ℝ))

 theorem tendsto_roundedHorizon (T : Time) :
    Tendsto (fun m => roundedHorizon m T) atTop (𝓝 T) := by
  apply NNReal.tendsto_coe.mp
  simp_rw [coe_roundedHorizon]
  have H := (tendsto_nat_floor_mul_div_atTop T.prop).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  simpa [Function.comp_def, Nat.cast_add, mul_comm] using H

 theorem step_le (m : ℕ) (T : Time) :
    (mesh (m + 1) (horizonCode (m + 1) T) : ℝ) ≤ (T : ℝ) / (m + 1 : ℝ) := by
  apply (le_div_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mpr
  have H := roundedHorizon_le m T
  rw [← NNReal.coe_le_coe] at H
  simp only [roundedHorizon, NNReal.coe_mul] at H
  push_cast at H
  nlinarith

 theorem tendsto_step (T : Time) :
    Tendsto (fun m => (mesh (m + 1) (horizonCode (m + 1) T) : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero (fun m => (mesh (m + 1) (horizonCode (m + 1) T)).prop)
    (fun m => step_le m T)
  simpa [div_eq_mul_inv] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)

/-- Rounded Euler approximations converge to every actual continuous solution. -/
theorem IsSolutionOn.tendsto_approximation {n : ℕ} {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b) :
    Tendsto (fun m => approximation b m (T, x, W)) atTop (𝓝 (X T)) := by
  have herr : Tendsto (fun m => approximation b m (T, x, W) - X (roundedHorizon m T))
      atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    let K : ℝ := (T : ℝ) * Real.exp ((T : ℝ) * L)
    have hK : 0 ≤ K := by positivity
    let η : ℝ := ε / (K + 1)
    have hη : 0 < η := div_pos hε (by linarith)
    obtain ⟨δ, hδ, hbound⟩ := hX.uniform_error_bound hb hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_step T).eventually (gt_mem_nhds hδ))
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_zero_right]
    have H := hbound (mesh (m + 1) (horizonCode (m + 1) T)) (m + 1)
      (roundedHorizon_le m T) (hN m hm)
    change ‖iterate b (mesh (m + 1) (horizonCode (m + 1) T)) x W (m + 1) -
      X (roundedHorizon m T)‖ < ε
    have ht : ((m + 1 : ℕ) : ℝ) * (mesh (m + 1) (horizonCode (m + 1) T) : ℝ) ≤
        (T : ℝ) := by
      have H := roundedHorizon_le m T
      exact_mod_cast H
    calc
      _ ≤ (((m + 1 : ℕ) : ℝ) * (mesh (m + 1) (horizonCode (m + 1) T) : ℝ) * η) *
          Real.exp (((m + 1 : ℕ) : ℝ) *
            (mesh (m + 1) (horizonCode (m + 1) T) : ℝ) * L) := H
      _ ≤ ((T : ℝ) * η) * Real.exp ((T : ℝ) * L) := by gcongr
      _ = η * K := by dsimp [K]; ring
      _ < ε := by
        dsimp [η]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < K + 1)]
        nlinarith
  have htime := hX.1.tendsto T |>.comp (tendsto_roundedHorizon T)
  have H := herr.add htime
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using H

/-- The product-measurable endpoint agrees with the endpoint of every actual
continuous additive integral-equation solution. Global boundedness is unnecessary. -/
theorem IsSolutionOn.endpoint_eq {n : ℕ} {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hX : IsSolutionOn b x W X T) (hb : LipschitzWith L b) :
    endpoint b (T, x, W) = X T := by
  ext i
  exact ((continuous_apply i).tendsto (X T) |>.comp
    (hX.tendsto_approximation hb)).limsup_eq

 theorem measurable_endpoint_of_lipschitz {n : ℕ} {b : Row n → Row n} {L : ℝ≥0}
    (hb : LipschitzWith L b) : Measurable (endpoint b) :=
  measurable_endpoint hb.continuous.measurable

/-- Coordinate-wise set-integral equations on a single prefix suffice for
endpoint identification. The field and the path after `T` are unrestricted. -/
theorem endpoint_eq_of_coordinate_equations {n : ℕ} {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n} {T : Time}
    (hb : LipschitzWith L b) (hX : Continuous X)
    (heq : ∀ t : Time, t ≤ T → ∀ i : Fin n,
      X t i = x i + (W t i - W 0 i) +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal) i) :
    endpoint b (T, x, W) = X T := by
  apply IsSolutionOn.endpoint_eq (hb := hb)
  refine ⟨hX, fun t ht => ?_⟩
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [heq t ht i]
  congr 1
  have hF : Continuous (fun r : ℝ => b (X r.toNNReal)) :=
    hb.continuous.comp (hX.comp continuous_real_toNNReal)
  have hp := (ContinuousLinearMap.proj i : Row n →L[ℝ] ℝ).intervalIntegral_comp_comm
    (hF.intervalIntegrable (μ := volume) 0 (t : ℝ))
  rw [← intervalIntegral.integral_of_le (a := (0 : ℝ)) (b := (t : ℝ)) t.prop]
  exact hp

/-- Global additive solutions, retained as a convenient special case. -/
def IsSolution {n : ℕ} (b : Row n → Row n) (x : Row n) (W : Field n)
    (X : Time → Row n) : Prop :=
  Continuous X ∧ ∀ t : Time,
    X t = x + (W t - W 0) + ∫ r in (0 : ℝ)..(t : ℝ), b (X r.toNNReal)

 theorem IsSolution.toOn {n : ℕ} {b : Row n → Row n} {x : Row n}
    {W : Field n} {X : Time → Row n} (hX : IsSolution b x W X) (T : Time) :
    IsSolutionOn b x W X T := ⟨hX.1, fun t _ => hX.2 t⟩

 theorem IsSolution.endpoint_eq {n : ℕ} {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n}
    (hX : IsSolution b x W X) (hb : LipschitzWith L b) (T : Time) :
    endpoint b (T, x, W) = X T := (hX.toOn T).endpoint_eq hb

 theorem IsSolution.tendsto_approximation {n : ℕ} {b : Row n → Row n} {L : ℝ≥0}
    {x : Row n} {W : Field n} {X : Time → Row n}
    (hX : IsSolution b x W X) (hb : LipschitzWith L b) (T : Time) :
    Tendsto (fun m => approximation b m (T, x, W)) atTop (𝓝 (X T)) :=
  (hX.toOn T).tendsto_approximation hb

/-- The endpoint can be applied jointly to arbitrary measurable inputs. -/
theorem measurable_endpoint_comp {n : ℕ} {b : Row n → Row n} {L : ℝ≥0}
    (hb : LipschitzWith L b) {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → Time} {x : Ω → Row n} {W : Ω → Field n}
    (hT : Measurable T) (hx : Measurable x) (hW : Measurable W) :
    Measurable (fun ω => endpoint b (T ω, x ω, W ω)) :=
  (measurable_endpoint_of_lipschitz hb).comp (hT.prodMk (hx.prodMk hW))

 theorem measurable_endpoint_fixedTime {n : ℕ} {b : Row n → Row n} {L : ℝ≥0}
    (hb : LipschitzWith L b) (T : Time) :
    Measurable (fun p : Row n × Field n => endpoint b (T, p.1, p.2)) :=
  measurable_endpoint_comp hb measurable_const measurable_fst measurable_snd

end HuaPickrell.AdditiveEuler
