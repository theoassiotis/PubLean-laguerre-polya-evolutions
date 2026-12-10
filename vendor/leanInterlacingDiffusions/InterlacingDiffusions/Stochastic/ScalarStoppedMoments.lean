module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinPrefix
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! High even displacement moments. Coefficient bounds are compact scalar
bounds, never positivity or submass bounds for a determinant kernel. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStoppedMoments

/-- The literal smooth displacement polynomial. -/
def displacement (x : ℝ) (m : ℕ) (z : ℝ) : ℝ := (z-x)^(2*m)

lemma displacement_nonneg (x z : ℝ) (m : ℕ) : 0 ≤ displacement x m z := by
  exact even_two_mul m |>.pow_nonneg _

lemma deriv_displacement_succ (x : ℝ) (m : ℕ) :
    deriv (displacement x (m+1)) = fun z => (2*(m+1):ℕ) * (z-x)^(2*m+1) := by
  funext z
  change deriv (fun z : ℝ => (z-x)^(2*(m+1))) z = _
  have h := (((hasDerivAt_id z).sub_const x).pow (2*(m+1)))
  simp only [id_eq] at h
  have heq : ((fun z : ℝ => z-x) ^ (2*(m+1))) = (fun z : ℝ => (z-x)^(2*(m+1))) := by
    ext z; rfl
  rw [heq] at h
  simp [show 2*(m+1)-1=2*m+1 by omega] at h
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h.deriv


lemma deriv2_displacement_succ (x : ℝ) (m : ℕ) :
    deriv (deriv (displacement x (m+1))) =
      fun z => (2*(m+1):ℕ) * (2*m+1:ℕ) * (z-x)^(2*m) := by
  rw [deriv_displacement_succ]
  funext z
  simp [show 2*m+1-1=2*m by omega, mul_assoc]


/-- A generator coefficient consuming only scalar compact bounds. -/
def generatorCoeff (A B D : ℝ) (m : ℕ) : ℝ :=
  (2*(m+1):ℕ) * ((2*m+1:ℕ)*A+B*D)

lemma generatorCoeff_nonneg {A B D : ℝ} (hA : 0≤A) (hB : 0≤B) (hD : 0≤D) (m : ℕ) :
    0 ≤ generatorCoeff A B D m := by unfold generatorCoeff; positivity

lemma generator_displacement_le {a b : ℝ → ℝ} {A B D x z : ℝ}
    (_hA : 0≤A) (hB : 0≤B) (_hD : 0≤D)
    (_ha : 0≤a z) (haA : a z≤A) (hb : |b z|≤B) (hz : |z-x|≤D) (m : ℕ) :
    scalarDiffusionGenerator a b (displacement x (m+1)) z ≤
      generatorCoeff A B D m * displacement x m z := by
  rw [scalarDiffusionGenerator, deriv2_displacement_succ, deriv_displacement_succ]
  dsimp only [generatorCoeff, displacement]
  have hp : 0≤(z-x)^(2*m) := even_two_mul m |>.pow_nonneg _
  have hbz : b z*(z-x) ≤ B*D := calc
    _ ≤ |b z*(z-x)| := le_abs_self _
    _ = |b z| * |z-x| := abs_mul _ _
    _ ≤ B*D := mul_le_mul hb hz (abs_nonneg _) hB
  rw [pow_succ]
  have h1 := mul_le_mul_of_nonneg_right haA
    (show 0≤(2*(m+1):ℕ)*(2*m+1:ℕ)*(z-x)^(2*m) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hbz
    (show 0≤(2*(m+1):ℕ)*(z-x)^(2*m) by positivity)
  nlinarith only [h1,h2]

/-- Recursively computed constants, including the integration factor 1/(m+1). -/
def momentConstant (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => c m * momentConstant c m / (m+1:ℕ)

lemma momentConstant_nonneg {c : ℕ → ℝ} (hc : ∀m,0≤c m) (m : ℕ) :
    0≤momentConstant c m := by
  induction m with
  | zero => norm_num [momentConstant]
  | succ m ih => simpa [momentConstant] using div_nonneg (mul_nonneg (hc m) ih) (by positivity : (0:ℝ)≤(m+1:ℕ))

/-- Integration of the actual moment recursion. This deterministic lemma adds
no probability or stochastic formula premise. -/
theorem moment_bound_of_recursion {M : ℕ → ℝ≥0 → ℝ} {c : ℕ → ℝ} {T : ℝ≥0}
    (hc : ∀m,0≤c m) (hM : ∀m, Continuous (M m))
    (hzero : ∀t≤T,M 0 t≤1)
    (hstep : ∀m t, t≤T → M (m+1) t ≤
      c m * ∫ r in Ioc (0:ℝ) (t:ℝ), M m r.toNNReal) :
    ∀m t, t≤T → M m t ≤ momentConstant c m * (t:ℝ)^m := by
  intro m
  induction m with
  | zero => intro t ht; simpa [momentConstant] using hzero t ht
  | succ m ih =>
    intro t ht
    calc
      M (m+1) t ≤ c m * ∫ r in Ioc (0:ℝ) (t:ℝ), M m r.toNNReal := hstep m t ht
      _ ≤ c m * ∫ r in Ioc (0:ℝ) (t:ℝ), momentConstant c m * r^m := by
        apply mul_le_mul_of_nonneg_left _ (hc m)
        apply setIntegral_mono_on
          (((hM m).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          ((continuous_const.mul (continuous_id.pow m)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          measurableSet_Ioc
        intro r hr
        have hrt : r.toNNReal≤T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
        simpa [Real.coe_toNNReal r hr.1.le] using ih r.toNNReal hrt
      _ = momentConstant c (m+1) * (t:ℝ)^(m+1) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le t.coe_nonneg, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
        simp only [momentConstant, Nat.cast_add, Nat.cast_one]
        ring

/-- Fixed-time Markov tail of an actual even displacement moment. The event
is literal and can include atoms. -/
theorem tail_of_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (x δ K t : ℝ) (m : ℕ)
    (hδ : 0<δ) (hi : Integrable (fun ω => displacement x m (Z ω)) P)
    (hm : (∫ω, displacement x m (Z ω) ∂P) ≤ K*t^m) :
    δ^(2*m) * P.real {ω | δ≤|Z ω-x|} ≤ K*t^m := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => displacement_nonneg x (Z ω) m) hi (δ^(2*m))
  have he : {ω | δ≤|Z ω-x|} ⊆ {ω | δ^(2*m)≤displacement x m (Z ω)} := by
    intro ω hω
    have hpow := pow_le_pow_left₀ hδ.le hω (2*m)
    rw [← abs_pow, abs_of_nonneg (show 0≤(Z ω-x)^(2*m) from displacement_nonneg x (Z ω) m)] at hpow
    exact hpow
  exact (mul_le_mul_of_nonneg_left (measureReal_mono he) (by positivity)).trans (h.trans hm)

end InterlacingDiffusions.Stochastic.ScalarStoppedMoments
