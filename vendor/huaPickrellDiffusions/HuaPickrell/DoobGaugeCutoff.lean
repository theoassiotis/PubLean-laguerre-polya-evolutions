module

public import HuaPickrell.DoobGenerator
public import HuaPickrell.ScalarGaugeSmooth
public import HuaPickrell.StrictDensityTests
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-! Exact additive Doob gauge potentials and compact smooth localizations. -/

@[expose] public section

open Filter Set
open scoped BigOperators Topology NNReal ContDiff

namespace HuaPickrell.DoobGaugeCutoff

open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

noncomputable def F0 (s : ℂ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, ScalarGauge.primitive (ScalarGauge.primalSlope s n) (ScalarGauge.primalIntercept s) (y i)

noncomputable def F1 (s : ℂ) (y : Fin n → ℝ) : ℝ :=
  F0 s y + Real.log (DoobGenerator.sinhVandermonde y)

noncomputable def energy (F : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (vectorSecondPartial F i i y + vectorPartial F i y ^ 2)

 theorem contDiff_F0 (s : ℂ) : ContDiff ℝ ∞ (@F0 n s) := by
  unfold F0
  apply ContDiff.sum
  intro i _
  exact (ScalarGauge.contDiff_primitive _ _).comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

 theorem contDiff_sinhVandermonde : ContDiff ℝ ∞ (@DoobGenerator.sinhVandermonde n) := by
  unfold DoobGenerator.sinhVandermonde vandermonde
  apply contDiff_prod
  intro i _
  apply contDiff_prod
  intro j _
  exact (Real.contDiff_sinh.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) j)).sub
    (Real.contDiff_sinh.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i))

 theorem contDiffAt_F1 (s : ℂ) {y : Fin n → ℝ} (hy : StrictMono y) :
    ContDiffAt ℝ ∞ (F1 s) y := by
  have hp : 0 < DoobGenerator.sinhVandermonde y :=
    vandermonde_pos_of_strictMono (Real.sinh_strictMono.comp hy)
  exact (contDiff_F0 s).contDiffAt.add (contDiff_sinhVandermonde.contDiffAt.log hp.ne')

/-- Local C² regularity is enough for the actual diagonal Fréchet jet. -/
theorem vectorSecondPartial_line_at (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ)
    (i : Fin n) (hf : ContDiffAt ℝ 2 f y) :
    vectorSecondPartial f i i y = deriv (deriv (fun t => f (Function.update y i t))) (y i) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) y := hf.fderiv_right (by norm_num)
  have heval := (hd.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single i (1 : ℝ)) y)
  have hiter : vectorSecondPartial f i i y = vectorPartial (vectorPartial f i) i y := by
    have h := heval.fderiv
    change _ = (fderiv ℝ (fun z => fderiv ℝ f z (Pi.single i 1)) y) (Pi.single i 1)
    rw [h]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, map_zero, ContinuousLinearMap.flip_apply, zero_add,
      vectorSecondPartial]
  have hp : ContDiffAt ℝ 1 (vectorPartial f i) y := hd.clm_apply contDiffAt_const
  rw [hiter, endpoint_vectorPartial_line n (vectorPartial f i) y i (hp.differentiableAt (by norm_num))]
  have ht : Tendsto (fun t => Function.update y i t) (𝓝 (y i)) (𝓝 y) := by
    simpa only [Function.update_eq_self] using (contDiff_update (𝕜 := ℝ) 2 y i).continuous.tendsto (y i)
  have hline : (fun t => deriv (fun u => f (Function.update y i u)) t) =ᶠ[𝓝 (y i)]
      fun t => vectorPartial f i (Function.update y i t) := by
    filter_upwards [ht.eventually (hf.eventually (by norm_num))] with t htf
    simpa only [Function.update_idem, Function.update_self] using
      (endpoint_vectorPartial_line n f (Function.update y i t) i
        (htf.differentiableAt (by norm_num))).symm
  exact hline.deriv_eq.symm

/-- Exact scalar coordinate jets of adding the logarithm of a nonzero smooth eigenfunction. -/
theorem add_log_jets (f h : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (x : ℝ) (hne : h x ≠ 0) :
    deriv (fun t => f t + Real.log (h t)) x = deriv f x + deriv h x / h x ∧
    deriv (deriv (fun t => f t + Real.log (h t))) x =
      deriv (deriv f) x + deriv (deriv h) x / h x - deriv h x ^ 2 / h x ^ 2 := by
  have hd (t : ℝ) (ht : h t ≠ 0) :=
    (((hf.differentiable (by norm_num)) t).hasDerivAt.add
      (((hh.differentiable (by norm_num)) t).hasDerivAt.log ht)).deriv
  refine ⟨hd x hne, ?_⟩
  have he : deriv (fun t => f t + Real.log (h t)) =ᶠ[𝓝 x]
      fun t => deriv f t + deriv h t / h t := by
    filter_upwards [hh.continuous.continuousAt.eventually_ne hne] with t ht
    exact hd t ht
  rw [he.deriv_eq]
  have hd2 := ((hf.differentiable_deriv_two x).hasDerivAt.add
    ((hh.differentiable_deriv_two x).hasDerivAt.div
      (((hh.differentiable (by norm_num)) x).hasDerivAt) hne)).deriv
  change deriv (fun t => deriv f t + deriv h t / h t) x = _ at hd2
  rw [hd2]
  field_simp [hne]
  ring

/-- Coordinate jets use the same actual Fréchet derivatives as the vector Itô API. -/
theorem F1_jets (s : ℂ) (y : Fin n → ℝ) (hy : StrictMono y) (i : Fin n) :
    vectorPartial (F1 s) i y = vectorPartial (F0 s) i y +
      vectorPartial DoobGenerator.sinhVandermonde i y / DoobGenerator.sinhVandermonde y ∧
    vectorSecondPartial (F1 s) i i y = vectorSecondPartial (F0 s) i i y +
      vectorSecondPartial DoobGenerator.sinhVandermonde i i y / DoobGenerator.sinhVandermonde y -
      vectorPartial DoobGenerator.sinhVandermonde i y ^ 2 / DoobGenerator.sinhVandermonde y ^ 2 := by
  have hf : ContDiff ℝ 2 (@F0 n s) := (contDiff_F0 s).of_le (by norm_num)
  have hh : ContDiff ℝ 2 (@DoobGenerator.sinhVandermonde n) :=
    contDiff_sinhVandermonde.of_le (by norm_num)
  have hF : ContDiffAt ℝ 2 (F1 s) y := (contDiffAt_F1 s hy).of_le (by norm_num)
  have hp : 0 < DoobGenerator.sinhVandermonde y :=
    vandermonde_pos_of_strictMono (Real.sinh_strictMono.comp hy)
  have H := add_log_jets (fun t => F0 s (Function.update y i t))
    (fun t => DoobGenerator.sinhVandermonde (Function.update y i t))
    (hf.comp (contDiff_update 2 y i)) (hh.comp (contDiff_update 2 y i)) (y i)
    (by simpa only [Function.update_eq_self] using hp.ne')
  rw [endpoint_vectorPartial_line n _ y i (hF.differentiableAt (by norm_num)),
    endpoint_vectorPartial_line n _ y i (hf.differentiable (by norm_num)).differentiableAt,
    endpoint_vectorPartial_line n _ y i (hh.differentiable (by norm_num)).differentiableAt,
    vectorSecondPartial_line_at _ _ _ hF,
    vectorSecondPartial_line_at _ _ _ hf.contDiffAt,
    vectorSecondPartial_line_at _ _ _ hh.contDiffAt]
  simpa only [F1, Function.update_eq_self] using H

theorem F0_line_hasDerivAt (s : ℂ) (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun u => F0 s (Function.update y i u))
      (ScalarGauge.beta (ScalarGauge.primalSlope s n) (ScalarGauge.primalIntercept s) t / 2) t := by
  classical
  let P := ScalarGauge.primitive (ScalarGauge.primalSlope s n) (ScalarGauge.primalIntercept s)
  let B := ScalarGauge.beta (ScalarGauge.primalSlope s n) (ScalarGauge.primalIntercept s)
  have hd (j : Fin n) : HasDerivAt (fun u => P (Function.update y i u j))
      (if j = i then B t / 2 else 0) t := by
    by_cases hj : j = i
    · subst j
      simpa [P, B] using ScalarGauge.hasDerivAt_primitive
        (ScalarGauge.primalSlope s n) (ScalarGauge.primalIntercept s) t
    · simpa only [Function.update_of_ne hj, ite_eq_right hj] using hasDerivAt_const t (P (y j))
  have H := HasDerivAt.sum (u := Finset.univ) (fun j _ => hd j)
  have hfun : (∑ j : Fin n, fun u => P (Function.update y i u j)) =
      (fun u => F0 s (Function.update y i u)) := by
    funext u
    simp only [Finset.sum_apply, F0, P]
  rw [hfun] at H
  simpa only [B, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using H

 theorem F0_jets (s : ℂ) (y : Fin n → ℝ) (i : Fin n) :
    vectorPartial (F0 s) i y =
      ScalarGauge.beta (ScalarGauge.primalSlope s n) (ScalarGauge.primalIntercept s) (y i) / 2 ∧
    vectorSecondPartial (F0 s) i i y =
      ScalarGauge.betaDerivative (ScalarGauge.primalSlope s n) (ScalarGauge.primalIntercept s) (y i) / 2 := by
  have hf : ContDiff ℝ 2 (@F0 n s) := (contDiff_F0 s).of_le (by norm_num)
  rw [endpoint_vectorPartial_line n _ y i (hf.differentiable (by norm_num)).differentiableAt,
    vectorSecondPartial_line_at _ _ _ hf.contDiffAt]
  refine ⟨(F0_line_hasDerivAt s y i (y i)).deriv, ?_⟩
  rw [funext fun t => (F0_line_hasDerivAt s y i t).deriv]
  exact ((ScalarGauge.hasDerivAt_beta _ _ (y i)).div_const 2).deriv

 theorem beta_primal_eq (s : ℂ) (n : ℕ) (z : ℝ) :
    ScalarGauge.beta (ScalarGauge.primalSlope s n) (ScalarGauge.primalIntercept s) z =
      ScalarSiegmund.hpLampertiDrift s n z := by
  rw [ScalarGauge.beta_eq_tanh]
  unfold ScalarGauge.primalSlope ScalarGauge.primalIntercept ScalarSiegmund.hpLampertiDrift
  congr 2
  ring

/-- The transformed drift is twice the actual gradient of F₁ on strict rows. -/
theorem drift_eq_two_gradient (s : ℂ) (y : Chamber n) (hy : Strict y) (i : Fin n) :
    additiveParticleDrift s i y = 2 * vectorPartial (F1 s) i y.val := by
  rw [(F1_jets s y.val hy i).1, (F0_jets s y.val i).1, beta_primal_eq]
  rw [endpoint_vectorPartial_line n DoobGenerator.sinhVandermonde y.val i
    ((contDiff_sinhVandermonde.differentiable (by norm_num)).differentiableAt)]
  rw [DoobGenerator.additiveParticleDrift_eq_doob_drift s y hy i]
  ring

/-- The original gauge energy is the sum of the checked scalar potentials. -/
theorem energy_F0 (s : ℂ) (y : Fin n → ℝ) :
    energy (F0 s) y = ∑ i, ScalarGauge.potential
      (ScalarGauge.primalSlope s n) (ScalarGauge.primalIntercept s) (y i) := by
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  rw [(F0_jets s y i).1, (F0_jets s y i).2]
  unfold ScalarGauge.potential
  ring

/-- The exact transformed gauge energy differs by the Vandermonde eigenvalue. -/
theorem energy_F1 (s : ℂ) (y : Fin n → ℝ) (hy : StrictMono y) :
    energy (F1 s) y = energy (F0 s) y + eigenvalue s n := by
  let H := DoobGenerator.sinhVandermonde y
  have hne : H ≠ 0 := (vandermonde_pos_of_strictMono (Real.sinh_strictMono.comp hy)).ne'
  have hrow (i : Fin n) :
      vectorSecondPartial (F1 s) i i y + vectorPartial (F1 s) i y ^ 2 =
        (vectorSecondPartial (F0 s) i i y + vectorPartial (F0 s) i y ^ 2) +
        (vectorSecondPartial DoobGenerator.sinhVandermonde i i y +
          ScalarSiegmund.hpLampertiDrift s n (y i) * vectorPartial DoobGenerator.sinhVandermonde i y) / H := by
    rw [(F1_jets s y hy i).1, (F1_jets s y hy i).2, (F0_jets s y i).1, beta_primal_eq]
    dsimp [H]
    field_simp [hne]
    ring
  unfold energy
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  congr 1
  have he := DoobGenerator.additiveGenerator_sinhVandermonde s y
  have hh : ContDiff ℝ 2 (@DoobGenerator.sinhVandermonde n) :=
    contDiff_sinhVandermonde.of_le (by norm_num)
  have hs : (∑ i, (vectorSecondPartial DoobGenerator.sinhVandermonde i i y +
      ScalarSiegmund.hpLampertiDrift s n (y i) * vectorPartial DoobGenerator.sinhVandermonde i y)) =
      eigenvalue s n * H := by
    simp_rw [vectorSecondPartial_line_at _ _ _ hh.contDiffAt,
      endpoint_vectorPartial_line n _ y _ (hh.differentiable (by norm_num)).differentiableAt]
    exact he
  rw [hs, mul_div_cancel_right₀ _ hne]

/-- Every compact strict set admits a globally smooth compactly supported
potential that is exactly F₁ on an open neighborhood of that set. -/
theorem exists_smooth_cutoff (s : ℂ) (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (hstrict : K ⊆ {y | StrictMono y}) :
    ∃ (G : (Fin n → ℝ) → ℝ) (V : Set (Fin n → ℝ)),
      ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ IsOpen V ∧ K ⊆ V ∧
        V ⊆ {y | StrictMono y} ∧ EqOn G (F1 s) V := by
  obtain ⟨B, hBo, hKB, hBc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  have hUo : IsOpen (B ∩ {y : Fin n → ℝ | StrictMono y}) := hBo.inter (isOpen_strictRows n)
  have hKU : K ⊆ B ∩ {y : Fin n → ℝ | StrictMono y} := fun y hy => ⟨hKB hy, hstrict hy⟩
  obtain ⟨V, hVo, hKV, hV⟩ := hK.exists_isOpen_closure_subset (hUo.mem_nhdsSet.mpr hKU)
  obtain ⟨W, hWo, hKW, hW⟩ := hK.exists_isOpen_closure_subset (hVo.mem_nhdsSet.mpr hKV)
  obtain ⟨χ, hχ, _, hχsupp, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo isClosed_closure hW
  have hχc : HasCompactSupport χ := by
    change IsCompact (closure (Function.support χ))
    rw [hχsupp]
    exact hBc.of_isClosed_subset isClosed_closure
      (fun y hy => subset_closure (hV hy).1)
  have hcut : ContDiff ℝ ∞ (fun y => χ y * F1 s y) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport χ
    · have hyV : y ∈ closure V := by simpa only [tsupport, hχsupp] using hy
      exact hχ.contDiffAt.mul (contDiffAt_F1 s (hV hyV).2)
    · have he : (fun z => χ z * F1 s z) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
        change χ z = (0 : ℝ) at hz
        rw [hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨(fun y => χ y * F1 s y), W, hcut, hχc.mul_right, hWo, hKW, ?_, ?_⟩
  · exact fun y hy => (hV (subset_closure (hW (subset_closure hy)))).2
  · intro y hy
    change χ y * F1 s y = F1 s y
    rw [(hχone y).mp (subset_closure hy), one_mul]

/-- Compactly supported C¹ maps have a globally bounded derivative. -/
theorem compact_fderiv_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) :
    ∃ C : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ C := by
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  exact (hc.fderiv ℝ).exists_bound_of_continuous hd

set_option backward.isDefEq.respectTransparency true

/-- Compact support and smoothness give global first/second derivative
bounds and a globally Lipschitz twice-gradient drift. -/
theorem compact_gradient_control (G : (Fin n → ℝ) → ℝ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    ∃ (C1 C2 : ℝ) (L : ℝ≥0),
      (∀ y, ‖fderiv ℝ G y‖ ≤ C1) ∧
      (∀ y, ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ C2) ∧
      LipschitzWith L (fun y i => 2 * vectorPartial G i y) := by
  have hd : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  obtain ⟨C1, hC1⟩ := (hGc.fderiv ℝ).exists_bound_of_continuous (hG.continuous_fderiv (by norm_num))
  have hcs1 : HasCompactSupport (fderiv ℝ G) := hGc.fderiv ℝ
  obtain ⟨C2, hC2⟩ := compact_fderiv_bound (fderiv ℝ G) hcs1 (hd.of_le (by norm_num))
  let C : ℝ≥0 := ⟨max C2 0, le_max_right _ _⟩
  have hLip : LipschitzWith C (fderiv ℝ G) :=
    lipschitzWith_of_nnnorm_fderiv_le (hd.differentiable (by norm_num)) (fun y => by
      apply NNReal.coe_le_coe.mp
      exact (hC2 y).trans (le_max_left _ _))
  have hpartial (i : Fin n) : LipschitzWith C (fun y => vectorPartial G i y) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(fderiv ℝ G y - fderiv ℝ G z) (Pi.single i 1)‖ ≤ (C : ℝ) * ‖y - z‖
    calc
      _ ≤ ‖fderiv ℝ G y - fderiv ℝ G z‖ * ‖Pi.single i (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ G y - fderiv ℝ G z‖ := by simp only [Pi.norm_single, norm_one, mul_one]
      _ ≤ _ := hLip.norm_sub_le y z
  let L : ℝ≥0 := ‖(2 : ℝ)‖₊ * C
  have hcoord (i : Fin n) : LipschitzWith L (fun y => 2 * vectorPartial G i y) := by
    simpa only [L, Function.comp_def, smul_eq_mul] using
      (lipschitzWith_smul (β := ℝ) (2 : ℝ)).comp (hpartial i)
  refine ⟨C1, C2, L, hC1, hC2, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  exact (dist_pi_le_iff (mul_nonneg L.prop dist_nonneg)).mpr fun i => (hcoord i).dist_le_mul y z

set_option backward.isDefEq.respectTransparency false

/-- A compact strict domain admits a single smooth potential cutoff, with
all global derivative bounds and a globally Lipschitz drift. -/
theorem exists_cutoff (s : ℂ) (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (hstrict : K ⊆ {y | StrictMono y}) :
    ∃ (G : (Fin n → ℝ) → ℝ) (V : Set (Fin n → ℝ)) (C1 C2 : ℝ) (L : ℝ≥0),
      ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ IsOpen V ∧ K ⊆ V ∧
        V ⊆ {y | StrictMono y} ∧ EqOn G (F1 s) V ∧
        (∀ y, ‖fderiv ℝ G y‖ ≤ C1) ∧
        (∀ y, ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ C2) ∧
        LipschitzWith L (fun y i => 2 * vectorPartial G i y) := by
  obtain ⟨G, V, hG, hGc, hVo, hKV, hVs, hEq⟩ := exists_smooth_cutoff s K hK hstrict
  obtain ⟨C1, C2, L, hC1, hC2, hL⟩ := compact_gradient_control G hG hGc
  exact ⟨G, V, C1, C2, L, hG, hGc, hVo, hKV, hVs, hEq, hC1, hC2, hL⟩

/-- The literal two-sum Schrödinger energy has the exact source shift. -/
theorem potential_shift (s : ℂ) (y : Fin n → ℝ) (hy : StrictMono y) :
    (∑ i, vectorSecondPartial (F1 s) i i y) + (∑ i, vectorPartial (F1 s) i y ^ 2) =
      (∑ i, ScalarGauge.potential (ScalarGauge.primalSlope s n)
        (ScalarGauge.primalIntercept s) (y i)) + eigenvalue s n := by
  calc
    _ = energy (F1 s) y := by simp only [energy, Finset.sum_add_distrib]
    _ = energy (F0 s) y + eigenvalue s n := energy_F1 s y hy
    _ = _ := by rw [energy_F0]

/-- Exponentiating the potential difference recovers exactly the source
Vandermonde ratio on strict rows. -/
theorem exp_potential_ratio (s : ℂ) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) :
    Real.exp (F1 s y - F1 s x) = Real.exp (F0 s y - F0 s x) *
      (DoobGenerator.sinhVandermonde y / DoobGenerator.sinhVandermonde x) := by
  have hxpos : 0 < DoobGenerator.sinhVandermonde x :=
    vandermonde_pos_of_strictMono (Real.sinh_strictMono.comp hx)
  have hypos : 0 < DoobGenerator.sinhVandermonde y :=
    vandermonde_pos_of_strictMono (Real.sinh_strictMono.comp hy)
  rw [F1, F1, show F0 s y + Real.log (DoobGenerator.sinhVandermonde y) -
      (F0 s x + Real.log (DoobGenerator.sinhVandermonde x)) =
      (F0 s y - F0 s x) + (Real.log (DoobGenerator.sinhVandermonde y) -
        Real.log (DoobGenerator.sinhVandermonde x)) by ring,
    Real.exp_add]
  congr 1
  rw [Real.exp_sub, Real.exp_log hypos, Real.exp_log hxpos]

/-- Equality on an open neighborhood transfers the exact first and second
Fréchet coordinate jets, without a global regularity assumption on the original. -/
theorem jets_eq_of_eqOn {G F : (Fin n → ℝ) → ℝ} {V : Set (Fin n → ℝ)}
    (hVo : IsOpen V) (hEq : EqOn G F V) {y : Fin n → ℝ} (hy : y ∈ V) (i j : Fin n) :
    vectorPartial G i y = vectorPartial F i y ∧
      vectorSecondPartial G i j y = vectorSecondPartial F i j y := by
  have hloc (z : Fin n → ℝ) (hz : z ∈ V) : G =ᶠ[𝓝 z] F := by
    filter_upwards [hVo.mem_nhds hz] with u hu
    exact hEq hu
  have hd : fderiv ℝ G =ᶠ[𝓝 y] fderiv ℝ F := by
    filter_upwards [hVo.mem_nhds hy] with z hz
    exact (hloc z hz).fderiv_eq
  exact ⟨congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) (hloc y hy).fderiv_eq,
    congrArg (fun L : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) =>
      L (Pi.single i 1) (Pi.single j 1)) hd.fderiv_eq⟩

end HuaPickrell.DoobGaugeCutoff
