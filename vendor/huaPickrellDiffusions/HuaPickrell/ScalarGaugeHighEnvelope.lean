module

public import HuaPickrell.ScalarGaugeSmooth
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-! Gaussian envelopes for arbitrary finite-order scalar start derivatives.
Differentiating a density preserves its gauged Gaussian factor. After that
factor is removed, every derivative has polynomial growth in the Lamperti
target, uniformly on compact sets of physical starts. The Gaussian tail
absorbs every polynomial moment of the physical target. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology ContDiff

namespace HuaPickrell.ScalarGauge

private def StartPolynomialGrowth (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ,
    ∀ x y : ℝ, |x| ≤ R → ‖f (x, y)‖ ≤ C * (1 + |y|) ^ m

private def PolynomialAlgebraMember (s : Set ((ℝ × ℝ) → ℝ)) (f : ℝ × ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ y, Differentiable ℝ (fun x => f (x, y))) ∧
    StartPolynomialGrowth f ∧ startD f ∈ Algebra.adjoin ℝ s

private theorem polynomialAlgebraMember_adjoin (s : Set ((ℝ × ℝ) → ℝ))
    (hgen : ∀ g ∈ s, PolynomialAlgebraMember s g)
    {f : ℝ × ℝ → ℝ} (hf : f ∈ Algebra.adjoin ℝ s) : PolynomialAlgebraMember s f := by
  induction hf using Algebra.adjoin_induction with
  | mem f h => exact hgen f h
  | algebraMap r =>
      have h : algebraMap ℝ ((ℝ × ℝ) → ℝ) r = (fun _ => r) := rfl
      rw [h]
      refine ⟨continuous_const, fun _ => differentiable_const _, ?_, ?_⟩
      · exact fun _ _ => ⟨‖r‖, norm_nonneg _, 0, fun _ _ _ => by rw [pow_zero, mul_one]⟩
      · have hD : startD (fun _ : ℝ × ℝ => r) = 0 := by
          funext p
          simp [startD]
        rw [hD]
        exact (Algebra.adjoin ℝ s).zero_mem
  | add f g hf hg ihf ihg =>
      obtain ⟨hcf, hdf, hgf, haf⟩ := ihf
      obtain ⟨hcg, hdg, hgg, hag⟩ := ihg
      refine ⟨hcf.add hcg, fun y => (hdf y).add (hdg y), ?_, ?_⟩
      · intro R hR
        obtain ⟨C, hC, m, hfm⟩ := hgf R hR
        obtain ⟨D, hD, n, hgn⟩ := hgg R hR
        refine ⟨C + D, add_nonneg hC hD, max m n, fun x y hx => ?_⟩
        have hy : 1 ≤ 1 + |y| := by linarith only [abs_nonneg y]
        have hm := pow_le_pow_right₀ hy (le_max_left m n)
        have hn := pow_le_pow_right₀ hy (le_max_right m n)
        calc
          _ ≤ ‖f (x, y)‖ + ‖g (x, y)‖ := norm_add_le _ _
          _ ≤ C * (1 + |y|) ^ m + D * (1 + |y|) ^ n := add_le_add (hfm x y hx) (hgn x y hx)
          _ ≤ C * (1 + |y|) ^ max m n + D * (1 + |y|) ^ max m n :=
            add_le_add (mul_le_mul_of_nonneg_left hm hC) (mul_le_mul_of_nonneg_left hn hD)
          _ = _ := by ring
      · have hD : startD (f + g) = startD f + startD g := by
          funext p
          exact deriv_add (hdf p.2 p.1) (hdg p.2 p.1)
        rw [hD]
        exact add_mem haf hag
  | mul f g hf hg ihf ihg =>
      obtain ⟨hcf, hdf, hgf, haf⟩ := ihf
      obtain ⟨hcg, hdg, hgg, hag⟩ := ihg
      refine ⟨hcf.mul hcg, fun y => (hdf y).mul (hdg y), ?_, ?_⟩
      · intro R hR
        obtain ⟨C, hC, m, hfm⟩ := hgf R hR
        obtain ⟨D, hD, n, hgn⟩ := hgg R hR
        refine ⟨C * D, mul_nonneg hC hD, m + n, fun x y hx => ?_⟩
        change ‖f (x, y) * g (x, y)‖ ≤ _
        rw [norm_mul]
        calc
          _ ≤ (C * (1 + |y|) ^ m) * (D * (1 + |y|) ^ n) :=
            mul_le_mul (hfm x y hx) (hgn x y hx) (norm_nonneg _) (by positivity)
          _ = _ := by rw [pow_add]; ring
      · have hD : startD (f * g) = startD f * g + f * startD g := by
          funext p
          exact deriv_mul (hdf p.2 p.1) (hdg p.2 p.1)
        rw [hD]
        exact add_mem (mul_mem haf hg) (mul_mem hf hag)

private def startFunctions : Set ((ℝ × ℝ) → ℝ) :=
  {f | ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ f = g ∘ Prod.fst}

private def physicalBridgeOrder (c d : ℝ) (t : Time) (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  bridgeExpectationIteratedStartDerivative c d t m (Real.arsinh p.1) p.2

private def densityGenerators (c d : ℝ) (t : Time) : Set ((ℝ × ℝ) → ℝ) :=
  startFunctions ∪ {Prod.snd} ∪ Set.range (physicalBridgeOrder c d t)

private def densityDerivativeAlgebra (c d : ℝ) (t : Time) : Subalgebra ℝ ((ℝ × ℝ) → ℝ) :=
  Algebra.adjoin ℝ (densityGenerators c d t)

private theorem smoothStart_mem (c d : ℝ) (t : Time) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    g ∘ Prod.fst ∈ densityDerivativeAlgebra c d t :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨g, hg, rfl⟩))

private theorem targetCoordinate_mem (c d : ℝ) (t : Time) :
    (Prod.snd : ℝ × ℝ → ℝ) ∈ densityDerivativeAlgebra c d t :=
  Algebra.subset_adjoin (Or.inl (Or.inr (mem_singleton _)))

private theorem physicalBridgeOrder_mem (c d : ℝ) (t : Time) (m : ℕ) :
    physicalBridgeOrder c d t m ∈ densityDerivativeAlgebra c d t :=
  Algebra.subset_adjoin (Or.inr (mem_range_self _))

private theorem density_generators_regular (c d : ℝ) (t : Time) (f : ℝ × ℝ → ℝ)
    (hf : f ∈ densityGenerators c d t) : PolynomialAlgebraMember (densityGenerators c d t) f := by
  rcases (show f ∈ startFunctions ∨ f ∈ ({Prod.snd} : Set ((ℝ × ℝ) → ℝ)) ∨
      f ∈ Set.range (physicalBridgeOrder c d t) from by
        simpa only [densityGenerators, Set.mem_union, or_assoc] using hf) with hstart | htarget | hbridge
  · obtain ⟨g, hg, rfl⟩ := hstart
    have hd := (contDiff_infty_iff_deriv.mp hg)
    refine ⟨hg.continuous.comp continuous_fst, fun _ => hd.1, ?_, ?_⟩
    · intro R _
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image hg.continuous.norm.continuousOn
      refine ⟨|M|, abs_nonneg _, 0, fun x y hx => ?_⟩
      rw [pow_zero, mul_one]
      exact (hM ⟨x, abs_le.mp hx, rfl⟩).trans (le_abs_self _)
    · have hD : startD (g ∘ (Prod.fst : ℝ × ℝ → ℝ)) = deriv g ∘ Prod.fst := rfl
      rw [hD]
      exact smoothStart_mem c d t hd.2
  · rw [Set.mem_singleton_iff.mp htarget]
    refine ⟨continuous_snd, fun y => differentiable_const y, ?_, ?_⟩
    · exact fun _ _ => ⟨1, zero_le_one, 1, fun x y _ => by
        simp only [Real.norm_eq_abs, pow_one, one_mul]; linarith⟩
    · have hD : startD (Prod.snd : ℝ × ℝ → ℝ) = 0 := by
        funext p
        simp [startD]
      rw [hD]
      exact (densityDerivativeAlgebra c d t).zero_mem
  · obtain ⟨m, rfl⟩ := hbridge
    have hc := continuous_bridgeExpectationIteratedStartDerivative c d t m
    obtain ⟨C, hC, hb⟩ := bridgeExpectationIteratedStartDerivative_bound c d t m
    have hder (x y : ℝ) := (hasDerivAt_bridgeExpectationIteratedStartDerivative c d t m
      (Real.arsinh x) y).comp x (hasDerivAt_arsinh_jacobian x)
    refine ⟨hc.comp ((Real.continuous_arsinh.comp continuous_fst).prodMk continuous_snd),
      fun y x => (hder x y).differentiableAt, ?_, ?_⟩
    · exact fun _ _ => ⟨C, hC, 0, fun x y _ => by
        simpa only [physicalBridgeOrder, pow_zero, mul_one] using hb (Real.arsinh x) y⟩
    · have hJac :
          (deriv Real.arsinh) ∘ (Prod.fst : ℝ × ℝ → ℝ) ∈ densityDerivativeAlgebra c d t :=
        smoothStart_mem c d t ((contDiff_infty_iff_deriv.mp Real.contDiff_arsinh).2)
      have hD :
          startD (physicalBridgeOrder c d t m) =
            physicalBridgeOrder c d t (m + 1) * ((deriv Real.arsinh) ∘ Prod.fst) := by
        funext p
        change deriv (fun x => physicalBridgeOrder c d t m (x, p.2)) p.1 =
          physicalBridgeOrder c d t (m + 1) p * deriv Real.arsinh p.1
        rw [(hasDerivAt_arsinh_jacobian p.1).deriv]
        exact (hder p.1 p.2).deriv
      rw [hD]
      exact mul_mem (physicalBridgeOrder_mem c d t (m + 1)) hJac

private theorem densityAlgebra_regular (c d : ℝ) (t : Time)
    {f : ℝ × ℝ → ℝ} (hf : f ∈ densityDerivativeAlgebra c d t) :
    PolynomialAlgebraMember (densityGenerators c d t) f :=
  polynomialAlgebraMember_adjoin _ (density_generators_regular c d t) hf

private def gaussianGaugeBase (c d : ℝ) (t : Time) (p : ℝ × ℝ) : ℝ :=
  Real.exp (primitive c d p.2 - primitive c d (Real.arsinh p.1)) *
      heatDensity t (Real.arsinh p.1) p.2 / Real.cosh p.2

private def densityLogSlope (c d : ℝ) (t : Time) (p : ℝ × ℝ) : ℝ :=
  (-beta c d (Real.arsinh p.1) / 2 + (p.2 - Real.arsinh p.1) / (2 * (t : ℝ))) *
    (Real.cosh (Real.arsinh p.1))⁻¹

private theorem contDiff_beta (c d : ℝ) : ContDiff ℝ ∞ (beta c d) := by
  unfold beta
  have hf : ContDiff ℝ ∞ Real.sinh := Real.contDiff_sinh
  have hg : ContDiff ℝ ∞ Real.cosh := Real.contDiff_cosh
  exact ((contDiff_const.mul hf).add contDiff_const).div hg (fun x => (Real.cosh_pos x).ne')

private theorem densityLogSlope_mem (c d : ℝ) (t : Time) :
    densityLogSlope c d t ∈ densityDerivativeAlgebra c d t := by
  let g := fun x => -beta c d (Real.arsinh x) / 2 - Real.arsinh x / (2 * (t : ℝ))
  let B : ℝ := (2 * (t : ℝ))⁻¹
  let A := densityDerivativeAlgebra c d t
  have hg : ContDiff ℝ ∞ g := by
    unfold g
    simp only [div_eq_mul_inv]
    exact ((((contDiff_beta c d).comp Real.contDiff_arsinh).neg).mul contDiff_const).sub
      (Real.contDiff_arsinh.mul contDiff_const)
  have hj : ContDiff ℝ ∞ (deriv Real.arsinh) :=
    (contDiff_infty_iff_deriv.mp Real.contDiff_arsinh).2
  have h : ((g ∘ Prod.fst) + B • (Prod.snd : ℝ × ℝ → ℝ)) * (deriv Real.arsinh ∘ Prod.fst) ∈ A :=
    mul_mem (add_mem (smoothStart_mem c d t hg) (A.smul_mem (targetCoordinate_mem c d t) B))
      (smoothStart_mem c d t hj)
  convert h using 1
  funext p
  simp only [densityLogSlope, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
    (hasDerivAt_arsinh_jacobian p.1).deriv]
  unfold g B
  ring

private theorem hasDerivAt_gaussianGaugeBase (c d : ℝ) {t : Time} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => gaussianGaugeBase c d t (z, y))
      (gaussianGaugeBase c d t (x, y) * densityLogSlope c d t (x, y)) x := by
  let u := Real.arsinh x
  let G := fun z => Real.exp (primitive c d y - primitive c d z) * heatDensity t z y
  have hP := ((hasDerivAt_const u (primitive c d y)).sub (hasDerivAt_primitive c d u)).exp
  have hH := hasDerivAt_heatDensity_start ht u y
  have hG : HasDerivAt G (G u * (-beta c d u / 2 + (y - u) / (2 * (t : ℝ)))) u := by
    convert hP.mul hH using 1
    simp only [G, Pi.sub_apply]
    ring
  have h := ((hG.comp x (hasDerivAt_arsinh_jacobian x)).div_const (Real.cosh y))
  convert h using 1 <;> try rfl
  unfold gaussianGaugeBase densityLogSlope G u
  ring

private theorem iterated_density_factored (c d : ℝ) {t : Time} (ht : 0 < t) (m : ℕ) :
    ∃ f ∈ densityDerivativeAlgebra c d t, ∀ x v : ℝ,
      iteratedDeriv m (fun z => density c d t z (Real.sinh v)) x =
        gaussianGaugeBase c d t (x, v) * f (x, v) := by
  induction m with
  | zero =>
      refine ⟨physicalBridgeOrder c d t 0, physicalBridgeOrder_mem c d t 0, fun x v => ?_⟩
      simp only [iteratedDeriv_zero, density, Real.arsinh_sinh, additiveDensity,
        gaussianGaugeBase, physicalBridgeOrder, bridgeExpectationIteratedStartDerivative_zero]
      ring
  | succ m ih =>
      obtain ⟨f, hf, hfEq⟩ := ih
      have hFr := densityAlgebra_regular c d t hf
      refine ⟨densityLogSlope c d t * f + startD f,
        add_mem (mul_mem (densityLogSlope_mem c d t) hf) hFr.2.2.2, fun x v => ?_⟩
      rw [iteratedDeriv_succ, show iteratedDeriv m (fun z => density c d t z (Real.sinh v)) =
        (fun z => gaussianGaugeBase c d t (z, v) * f (z, v)) from funext fun z => hfEq z v]
      have hG := hasDerivAt_gaussianGaugeBase c d ht x v
      have hF : HasDerivAt (fun z => f (z, v)) (startD f (x, v)) x :=
        (hFr.2.1 v x).hasDerivAt
      change deriv ((fun z => gaussianGaugeBase c d t (z, v)) * fun z => f (z, v)) x = _
      rw [(hG.mul hF).deriv]
      simp only [Pi.add_apply, Pi.mul_apply]
      ring

private theorem gaussianGaugeBase_nonneg (c d : ℝ) {t : Time} (ht : 0 < t) (x v : ℝ) :
    0 ≤ gaussianGaugeBase c d t (x, v) :=
  div_nonneg (mul_nonneg (Real.exp_nonneg _) (heatDensity_pos ht _ _).le) (Real.cosh_pos _).le

private theorem gaussianGaugeBase_bound (c d : ℝ) {t : Time} (ht : 0 < t) (x v : ℝ) :
    gaussianGaugeBase c d t (x, v) ≤ densityEnvelopeConstant c d t *
      Real.exp (-(v - Real.arsinh x) ^ 2 / (8 * (t : ℝ))) / Real.cosh v := by
  apply div_le_div_of_nonneg_right _ (Real.cosh_pos _).le
  refine (le_mul_of_one_le_right
    (mul_nonneg (Real.exp_nonneg _) (heatDensity_pos ht _ _).le) ?_).trans
    (gaugeGaussian_bound c d ht (Real.arsinh x) v)
  apply Real.one_le_exp_iff.mpr
  apply mul_nonneg t.coe_nonneg
  unfold potentialBound driftBound
  positivity

private theorem abs_mem_interval_le (g : ℝ → ℝ) (hg : Monotone g) {a b x : ℝ}
    (hx : x ∈ Icc a b) : |g x| ≤ |g a| + |g b| := by
  apply abs_le.mpr
  constructor
  · exact (by linarith only [abs_nonneg (g b)] : -(|g a| + |g b|) ≤ -|g a|).trans
      ((neg_abs_le _).trans (hg hx.1))
  · exact (hg hx.2).trans ((le_abs_self _).trans
      (by linarith only [abs_nonneg (g a)] : |g b| ≤ |g a| + |g b|))

private theorem abs_sinh_le_exp_abs (u : ℝ) : |Real.sinh u| ≤ Real.exp |u| := by
  have hS : |Real.sinh u| ≤ Real.cosh u := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos _).le).mp
    rw [sq_abs, Real.cosh_sq']
    linarith
  refine hS.trans ?_
  rw [← Real.cosh_abs (x := u), Real.cosh_eq]
  have := Real.exp_le_exp.mpr (neg_le_self (abs_nonneg u))
  linarith

private theorem complete_square_exponential {κ : ℝ} (hκ : 0 < κ) (L u : ℝ) :
    L * |u| - κ * u ^ 2 ≤ L ^ 2 / (2 * κ) - (κ / 2) * u ^ 2 := by
  have h₂ : 0 < 2 * κ := by positivity
  apply le_of_mul_le_mul_right (a := 2 * κ) ?_ h₂
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h₂.ne', ← sq_abs u]
  nlinarith only [sq_nonneg (κ * |u| - L)]

private theorem integrable_sinh_polynomial_gaussian (m n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun u : ℝ =>
      (1 + |Real.sinh u|) ^ m * (1 + |u|) ^ n * Real.exp (-κ * u ^ 2)) volume := by
  let L : ℝ := (m : ℝ) + (n : ℝ)
  let C : ℝ := 2 ^ m * Real.exp (L ^ 2 / (2 * κ))
  have hi := (integrable_exp_neg_mul_sq (b := κ / 2) (by positivity)).const_mul C
  apply hi.mono'
  · exact (show Continuous (fun u : ℝ =>
        (1 + |Real.sinh u|) ^ m * (1 + |u|) ^ n * Real.exp (-κ * u ^ 2)) by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro u
    rw [Real.norm_of_nonneg (by positivity)]
    have h₂ : (1 + |Real.sinh u|) ^ m ≤ (2 : ℝ) ^ m * Real.exp ((m : ℝ) * |u|) := by
      have h : 1 + |Real.sinh u| ≤ 2 * Real.exp |u| := by
        linarith only [abs_sinh_le_exp_abs u, Real.one_le_exp_iff.mpr (abs_nonneg u)]
      exact (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |Real.sinh u|) h m).trans_eq (by
        rw [mul_pow, Real.exp_nat_mul])
    have h₃ : (1 + |u|) ^ n ≤ Real.exp ((n : ℝ) * |u|) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp |u|) n
    calc
      _ ≤ ((2 : ℝ) ^ m * Real.exp ((m : ℝ) * |u|) * Real.exp ((n : ℝ) * |u|)) *
          Real.exp (-κ * u ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h₂ h₃ (by positivity) (by positivity)) (Real.exp_nonneg _)
      _ = (2 : ℝ) ^ m * Real.exp (L * |u| - κ * u ^ 2) := by
        rw [sub_eq_add_neg, show L * |u| = (m : ℝ) * |u| + (n : ℝ) * |u| by unfold L; ring,
          Real.exp_add, Real.exp_add]
        simp only [neg_mul]
        ac_rfl
      _ ≤ (2 : ℝ) ^ m * Real.exp (L ^ 2 / (2 * κ) - (κ / 2) * u ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (complete_square_exponential hκ L u)) (by positivity)
      _ = C * Real.exp (-(κ / 2) * u ^ 2) := by
        unfold C
        rw [show L ^ 2 / (2 * κ) - (κ / 2) * u ^ 2 =
          L ^ 2 / (2 * κ) + (-(κ / 2) * u ^ 2) by ring, Real.exp_add]
        ring

/-- Each finite-order physical start derivative is dominated on a compact
interval of starts by one nonnegative envelope with every polynomial moment
in the physical target. -/
theorem density_iteratedDeriv_envelope (c d : ℝ) {t : Time} (ht : 0 < t)
    (k : ℕ) (a b : ℝ) :
    ∃ G : ℝ → ℝ, (∀ y, 0 ≤ G y) ∧
      (∀ m : ℕ, Integrable (fun y => (1 + |y|) ^ m * G y) volume) ∧
      ∀ x ∈ Icc a b, ∀ y, ‖iteratedDeriv k (fun z => density c d t z y) x‖ ≤ G y := by
  obtain ⟨f, hf, hfEq⟩ := iterated_density_factored c d ht k
  let R := |a| + |b|
  let S := |Real.arsinh a| + |Real.arsinh b|
  let τ : ℝ := t
  let ρ : ℝ := (8 * τ)⁻¹
  let K := densityEnvelopeConstant c d t
  have hR : 0 ≤ R := by unfold R; positivity
  have hτ : 0 < τ := ht
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hK : 0 ≤ K := densityEnvelopeConstant_nonneg c d t
  obtain ⟨C, hC, n, hn⟩ := (densityAlgebra_regular c d t hf).2.2.1 R hR
  let M := K * Real.exp (ρ * S ^ 2) * C
  let G₀ := fun v : ℝ => (1 + |v|) ^ n * Real.exp (-(ρ / 2) * v ^ 2)
  let G := fun y : ℝ => M * (G₀ (Real.arsinh y) / Real.cosh (Real.arsinh y))
  refine ⟨G, fun y => ?_, ?_, ?_⟩
  · unfold G G₀ M
    positivity
  · intro m
    let H := fun v : ℝ => (1 + |Real.sinh v|) ^ m * G₀ v
    have hH : Integrable H volume := by
      simpa only [H, G₀, mul_assoc] using
        integrable_sinh_polynomial_gaussian m n (show 0 < ρ / 2 by positivity)
    have h := (integrable_arsinh_jacobian hH).const_mul M
    convert h using 1
    funext y
    simp only [G, H, Real.sinh_arsinh, div_eq_mul_inv]
    ring
  · intro x hx y
    obtain ⟨v, rfl⟩ := Real.sinh_surjective y
    have hxR : |x| ≤ R := abs_mem_interval_le id monotone_id hx
    have huS : |Real.arsinh x| ≤ S :=
      abs_mem_interval_le Real.arsinh Real.arsinh_strictMono.monotone hx
    have hshift : Real.exp (-(v - Real.arsinh x) ^ 2 / (8 * τ)) ≤
        Real.exp (ρ * S ^ 2) * Real.exp (-(ρ / 2) * v ^ 2) := by
      convert gaussian_shift ρ hρ.le S (Real.arsinh x) v huS using 2
      unfold ρ
      ring
    have hG : gaussianGaugeBase c d t (x, v) ≤
        (K * (Real.exp (ρ * S ^ 2) * Real.exp (-(ρ / 2) * v ^ 2))) / Real.cosh v :=
      (gaussianGaugeBase_bound c d ht x v).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hshift hK) (Real.cosh_pos _).le)
    rw [hfEq x v, norm_mul, Real.norm_of_nonneg (gaussianGaugeBase_nonneg c d ht x v)]
    calc
      _ ≤ ((K * (Real.exp (ρ * S ^ 2) * Real.exp (-(ρ / 2) * v ^ 2))) / Real.cosh v) *
          (C * (1 + |v|) ^ n) :=
        mul_le_mul hG (hn x v hxR) (norm_nonneg _) (by positivity)
      _ = G (Real.sinh v) := by
        simp only [G, M, G₀, Real.arsinh_sinh, div_eq_mul_inv]
        ring

end HuaPickrell.ScalarGauge
