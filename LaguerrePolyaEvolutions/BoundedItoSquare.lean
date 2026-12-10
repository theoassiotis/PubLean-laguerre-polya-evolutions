module

public import LaguerrePolyaEvolutions.BoundedIto
public import LaguerrePolyaEvolutions.BoundedItoShift
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! The square compensator of a bounded finite-dimensional Itô residual, reconstructed
from the martingale tests for `f` and `f²` on the same filtration. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology
namespace LaguerrePolyaEvolutions
open GLNSpde.Draft

/-- First coordinate derivative of the square of a smooth real test. -/
theorem itoFirstOrder_square {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : ι → ℝ) (i : ι) :
    itoFirstOrder (fun y => f y ^ 2) x i = 2 * f x * itoFirstOrder f x i := by
  have hd := (hf.differentiable (by norm_num) x).hasFDerivAt
  have he : (fun y => f y ^ 2) = (fun y => f y * f y) := by funext y; ring
  rw [itoFirstOrder, he, (hd.fun_mul hd).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, itoFirstOrder]
  ring

/-- Every ordered Hessian coordinate of the square test. -/
theorem itoSecondOrder_square {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : ι → ℝ) (i j : ι) :
    itoSecondOrder (fun y => f y ^ 2) x i j =
      2 * f x * itoSecondOrder f x i j + 2 * itoFirstOrder f x i * itoFirstOrder f x j := by
  have hd := (hf.differentiable (by norm_num) x).hasFDerivAt
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdd := (hdf.differentiable (by norm_num) x).hasFDerivAt
  have heq : fderiv ℝ (fun y => f y ^ 2) =
      fun y => f y • fderiv ℝ f y + f y • fderiv ℝ f y := by
    funext y
    have hy := (hf.differentiable (by norm_num) y).hasFDerivAt
    simpa only [pow_two] using (hy.fun_mul hy).fderiv
  rw [itoSecondOrder, heq, ((hd.fun_smul hdd).fun_add (hd.fun_smul hdd)).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, itoFirstOrder, itoSecondOrder]
  ring

/-- The carré-du-champ contraction uses all ordered coordinate pairs. -/
def itoSquareDensity {Ω ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (X : Process Ω (ι → ℝ)) (q : ι → ι → Process Ω ℝ)
    (t : Time) (ω : Ω) : ℝ :=
  ∑ i, ∑ j, itoFirstOrder f (X t ω) i * itoFirstOrder f (X t ω) j * q i j t ω

/-- The deterministic generator product identity, without a symmetry assumption on `q`. -/
theorem itoGenerator_square {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x a : ι → ℝ) (q : ι → ι → ℝ) :
    itoGenerator (fun y => f y ^ 2) x a q = 2 * f x * itoGenerator f x a q +
      ∑ i, ∑ j, itoFirstOrder f x i * itoFirstOrder f x j * q i j := by
  unfold itoGenerator
  simp_rw [itoFirstOrder_square hf, itoSecondOrder_square hf, add_mul,
    Finset.sum_add_distrib, mul_assoc]
  simp_rw [← Finset.mul_sum]
  ring

/-- Ordinary primitive-square identity for any interval-integrable real density. -/
theorem integral_primitive_sq_of_intervalIntegrable {f : ℝ → ℝ} {T : ℝ}
    (hf : IntervalIntegrable f volume 0 T) :
    (∫ r in (0 : ℝ)..T, f r) ^ 2 =
      2 * ∫ r in (0 : ℝ)..T, f r * (∫ u in (0 : ℝ)..r, f u) := by
  let A (r : ℝ) := ∫ u in (0 : ℝ)..r, f u
  have hA := hf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hp := hA.integral_deriv_mul_eq_sub hA
  have he : (∫ r in (0 : ℝ)..T, deriv A r * A r + A r * deriv A r) =
      ∫ r in (0 : ℝ)..T, 2 * (f r * A r) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ae_hasDerivAt_integral] with r hr hmem
    have hd := (hr (uIoc_subset_uIcc hmem) 0 (by simp)).deriv
    change deriv A r = f r at hd
    rw [hd]
    ring
  change (∫ r in (0 : ℝ)..T, deriv A r * A r + A r * deriv A r) = A T * A T - A 0 * A 0 at hp
  rw [he, intervalIntegral.integral_const_mul] at hp
  simpa [A, pow_two] using hp.symm

/-- Bounded progressive densities satisfy primitive-square integration by parts pointwise,
even when the density has a stopping-time jump. -/
theorem primitive_sq_of_progressive {Ω : Type} [m : MeasurableSpace Ω]
    {F : Filtration Time m} {b : Process Ω ℝ} (hb : IsStronglyProgressive F b)
    {C : ℝ} (hC : ∀ t ω, ‖b t ω‖ ≤ C) (t : Time) (ω : Ω) :
    primitive b t ω ^ 2 = 2 * primitive (fun r ω => b r ω * primitive b r ω) t ω := by
  have h := integral_primitive_sq_of_intervalIntegrable
    (intervalIntegrable_progressive_density hb hC ω 0 (t : ℝ))
  change (∫ r in (0 : ℝ)..(t : ℝ), b r.toNNReal ω) ^ 2 =
    2 * ∫ r in (0 : ℝ)..(t : ℝ), b r.toNNReal ω * primitive b r.toNNReal ω
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.coe_nonneg] at hr
  simp only [primitive, timeIntegral, Real.coe_toNNReal _ hr.1]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Reconstruct the square compensator from the true tests for `f` and `f²`.
The named bound on the residual is supplied by a capped bounded-horizon application. -/
theorem BoundedItoData.itoResidual_square_martingale_of_tests
    {Ω ι : Type} [m : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    {X : Process Ω (ι → ℝ)} {a : ι → Process Ω ℝ} {q : ι → ι → Process Ω ℝ}
    {K : Set (ι → ℝ)} (h : BoundedItoData P F X a q K) (hK : IsCompact K)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (h_f : Martingale (itoResidual f X a q) F P)
    (h_f2 : Martingale (itoResidual (fun x => f x ^ 2) X a q) F P)
    {C : ℝ} (hC : ∀ t ω, ‖itoResidual f X a q t ω‖ ≤ C) :
    Martingale (fun t ω => itoResidual f X a q t ω ^ 2 - primitive (itoSquareDensity f X q) t ω) F P := by
  let Y (t : Time) (ω : Ω) := f (X t ω)
  let Z (ω : Ω) := f (X 0 ω)
  let M := itoResidual f X a q
  let b := itoDensity f X a q
  let b2 := itoDensity (fun x => f x ^ 2) X a q
  obtain ⟨hbp, B₀, hB₀⟩ := h.density_progressive_bounded hK hf
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hb : ∀ t ω, ‖b t ω‖ ≤ B := fun t ω => (hB₀ t ω).trans (le_max_left _ _)
  obtain ⟨hb2p, B2, hb2⟩ := h.density_progressive_bounded hK (hf.pow 2)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hZ : StronglyMeasurable[F 0] Z := hf.continuous.comp_stronglyMeasurable (h.state_adapted 0)
  have hZb : ∀ ω, ‖Z ω‖ ≤ D := fun ω => hD _ (h.state_mem 0 ω)
  have hYc (ω : Ω) : Continuous (fun t => Y t ω) := hf.continuous.comp (h.state_continuous ω)
  have hAc (ω : Ω) : Continuous (fun t => primitive b t ω) :=
    (intervalIntegral.continuous_primitive
      (fun s t => intervalIntegrable_progressive_density hbp hb ω s t) 0).comp NNReal.continuous_coe
  have hMc (ω : Ω) : Continuous (fun t => M t ω) :=
    ((hYc ω).sub continuous_const).sub (hAc ω)
  have hZM := martingale_mul_initial h_f Z hZ hZb
  have hAM := martingale_finiteVariationProduct h_f hbp hMc hB hb hC
  have hsplit (t : Time) (ω : Ω) : Y t ω = Z ω + M t ω + primitive b t ω := by
    dsimp [Y, Z, M, itoResidual, b]
    ring
  have hΓ : itoSquareDensity f X q = fun t ω => b2 t ω - 2 * b t ω * Y t ω := by
    funext t ω
    dsimp [itoSquareDensity, b2, b, itoDensity, Y]
    rw [itoGenerator_square hf]
    ring
  have hint (t : Time) (ω : Ω) :
      primitive (fun r ω => b r ω * Y r ω) t ω = Z ω * primitive b t ω +
        primitive (fun r ω => b r ω * M r ω) t ω +
        primitive (fun r ω => b r ω * primitive b r ω) t ω := by
    have hi : IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume 0 (t : ℝ) :=
      intervalIntegrable_progressive_density hbp hb ω 0 (t : ℝ)
    have hiZ := hi.const_mul (Z ω)
    have hiM : IntervalIntegrable (fun r : ℝ => b r.toNNReal ω * M r.toNNReal ω) volume 0 (t : ℝ) := by
      simpa only [Function.comp_def] using hi.mul_continuousOn ((hMc ω).comp continuous_real_toNNReal).continuousOn
    have hiA : IntervalIntegrable (fun r : ℝ => b r.toNNReal ω * primitive b r.toNNReal ω) volume 0 (t : ℝ) := by
      simpa only [Function.comp_def] using hi.mul_continuousOn ((hAc ω).comp continuous_real_toNNReal).continuousOn
    have he : (fun r : ℝ => b r.toNNReal ω * Y r.toNNReal ω) =
        fun r => Z ω * b r.toNNReal ω + b r.toNNReal ω * M r.toNNReal ω +
          b r.toNNReal ω * primitive b r.toNNReal ω := by
      funext r
      rw [hsplit]
      ring
    change (∫ r in (0 : ℝ)..(t : ℝ), b r.toNNReal ω * Y r.toNNReal ω) =
      Z ω * (∫ r in (0 : ℝ)..(t : ℝ), b r.toNNReal ω) +
        (∫ r in (0 : ℝ)..(t : ℝ), b r.toNNReal ω * M r.toNNReal ω) +
        ∫ r in (0 : ℝ)..(t : ℝ), b r.toNNReal ω * primitive b r.toNNReal ω
    rw [he, intervalIntegral.integral_add (f := fun r => Z ω * b r.toNNReal ω + b r.toNNReal ω * M r.toNNReal ω)
      (g := fun r => b r.toNNReal ω * primitive b r.toNNReal ω) (hiZ.add hiM) hiA,
      intervalIntegral.integral_add (f := fun r => Z ω * b r.toNNReal ω)
        (g := fun r => b r.toNNReal ω * M r.toNNReal ω) hiZ hiM,
      intervalIntegral.integral_const_mul]
  have hΓprim (t : Time) (ω : Ω) : primitive (itoSquareDensity f X q) t ω =
      primitive b2 t ω - 2 * (Z ω * primitive b t ω +
        primitive (fun r ω => b r ω * M r ω) t ω +
        primitive (fun r ω => b r ω * primitive b r ω) t ω) := by
    rw [hΓ]
    have hi2 : IntervalIntegrable (fun r : ℝ => b2 r.toNNReal ω) volume 0 (t : ℝ) :=
      intervalIntegrable_progressive_density hb2p hb2 ω 0 (t : ℝ)
    have hiY : IntervalIntegrable (fun r : ℝ => b r.toNNReal ω * Y r.toNNReal ω) volume 0 (t : ℝ) := by
      simpa only [Function.comp_def] using
        (intervalIntegrable_progressive_density hbp hb ω 0 (t : ℝ)).mul_continuousOn
          ((hYc ω).comp continuous_real_toNNReal).continuousOn
    have he : primitive (fun r ω => b2 r ω - 2 * b r ω * Y r ω) t ω =
        primitive b2 t ω - 2 * primitive (fun r ω => b r ω * Y r ω) t ω := by
      unfold primitive timeIntegral
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_sub (f := fun r => b2 r.toNNReal ω)
        (g := fun r => 2 * (b r.toNNReal ω * Y r.toNNReal ω)) hi2 (hiY.const_mul 2),
        intervalIntegral.integral_const_mul]
    rw [he, hint]
  convert (h_f2.sub (Martingale.smul 2 hZM)).sub (Martingale.smul 2 hAM) using 1
  funext t ω
  have hAsq := primitive_sq_of_progressive hbp hb t ω
  rw [hΓprim]
  change M t ω ^ 2 - (primitive b2 t ω - _) =
    (Y t ω ^ 2 - Z ω ^ 2 - primitive b2 t ω) - 2 * (Z ω * M t ω) -
      2 * (primitive b t ω * M t ω - primitive (fun r ω => b r ω * M r ω) t ω)
  rw [hsplit]
  nlinarith [hAsq]

/-- The full square-compensator theorem once the bounded Itô tests are available. -/
theorem BoundedItoData.itoResidual_square_martingale
    {Ω ι : Type} [m : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time m}
    {X : Process Ω (ι → ℝ)} {a : ι → Process Ω ℝ} {q : ι → ι → Process Ω ℝ}
    {K : Set (ι → ℝ)} (h : BoundedItoData P F X a q K) (hK : IsCompact K) (hKc : Convex ℝ K)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {C : ℝ} (hC : ∀ t ω, ‖itoResidual f X a q t ω‖ ≤ C) :
    Martingale (fun t ω => itoResidual f X a q t ω ^ 2 - primitive (itoSquareDensity f X q) t ω) F P :=
  h.itoResidual_square_martingale_of_tests hK hf (h.itoResidual_martingale hK hKc hf)
    (h.itoResidual_martingale hK hKc (hf.pow 2)) hC

end LaguerrePolyaEvolutions
