import CauchyMoments.CauchyBesselProfileWronskian
import CauchyMoments.CauchyScalingWeight
import ISDE.HuaPickrellBesselAnalysis
import ISDE.Intertwiners.HuaPickrellFiniteCorrelations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The Christoffel–Darboux contraction and signed profile convergence
used in the proof of Borodin–Olshanski §2. -/

open Filter Polynomial Set
open scoped BigOperators ContDiff Topology

namespace ISDE

open CauchyMoments

noncomputable def pseudoJacobiContraction (A : ℝ) (N : ℕ) (hN : (N : ℝ) < A)
    (x y : ℝ) : ℝ :=
  ∑ j : Fin N, (pseudoJacobiNorm A j.val (by
    have hj : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
    linarith))⁻¹ *
      (pseudoJacobiPolynomial A j.val (by exact lt_trans (by exact_mod_cast j.isLt) hN)).eval x *
      (pseudoJacobiPolynomial A j.val (by exact lt_trans (by exact_mod_cast j.isLt) hN)).eval y

private theorem pseudoJacobiContraction_succ (A : ℝ) (N : ℕ)
    (hN : ((N + 1 : ℕ) : ℝ) < A) (x y : ℝ) :
    pseudoJacobiContraction A (N + 1) hN x y =
      pseudoJacobiContraction A N (by push_cast at hN; linarith) x y +
        (pseudoJacobiNorm A N (by push_cast at hN; linarith))⁻¹ *
        (pseudoJacobiPolynomial A N (by push_cast at hN; linarith)).eval x *
        (pseudoJacobiPolynomial A N (by push_cast at hN; linarith)).eval y := by
  unfold pseudoJacobiContraction
  rw [Fin.sum_univ_castSucc]
  rfl

theorem pseudoJacobiContraction_mul_sub (A : ℝ) (N : ℕ)
    (hN : ((N + 1 : ℕ) : ℝ) < A) (x y : ℝ) :
    (x - y) * pseudoJacobiContraction A (N + 1) hN x y =
      (pseudoJacobiNorm A N (by push_cast at hN; linarith))⁻¹ *
        ((pseudoJacobiPolynomial A (N + 1) hN).eval x *
          (pseudoJacobiPolynomial A N (by push_cast at hN; linarith)).eval y -
        (pseudoJacobiPolynomial A N (by push_cast at hN; linarith)).eval x *
          (pseudoJacobiPolynomial A (N + 1) hN).eval y) := by
  induction N with
  | zero =>
    rw [pseudoJacobiContraction_succ]
    have h0 : pseudoJacobiContraction A 0 (by push_cast at hN ⊢; linarith) x y = 0 := by
      simp [pseudoJacobiContraction]
    have hP : pseudoJacobiPolynomial A 0 (by push_cast at hN ⊢; linarith) = 1 := by
      simp [pseudoJacobiPolynomial]
    have hQ : pseudoJacobiPolynomial A 1 hN = X := by simp [pseudoJacobiPolynomial]
    rw [h0, hP, hQ]
    simp only [eval_one, eval_X, mul_one, zero_add]
    ring
  | succ n ih =>
    have hprev : ((n + 1 : ℕ) : ℝ) < A := by push_cast at hN ⊢; linarith
    have hn : (n : ℝ) < A := by push_cast at hprev; linarith
    have hnL2 : (n : ℝ) < A - 1 / 2 := by push_cast at hprev; linarith
    have hn1L2 : ((n + 1 : ℕ) : ℝ) < A - 1 / 2 := by push_cast at hN ⊢; linarith
    have hrec := pseudoJacobiPolynomial_recurrence_all A (n + 1) hprev (by
      push_cast at hN ⊢; linarith)
    have hrec' : pseudoJacobiPolynomial A (n + 1 + 1) (by push_cast at hN ⊢; linarith) =
        X * pseudoJacobiPolynomial A (n + 1) hprev -
          C (pseudoJacobiBeta A (n + 1)) * pseudoJacobiPolynomial A n hn := by
      simpa only [Nat.add_sub_cancel] using hrec
    have hrec_eval (z : ℝ) :
        (pseudoJacobiPolynomial A (n + 1 + 1) (by push_cast at hN ⊢; linarith)).eval z =
          z * (pseudoJacobiPolynomial A (n + 1) hprev).eval z -
            pseudoJacobiBeta A (n + 1) * (pseudoJacobiPolynomial A n hn).eval z := by
      rw [hrec']
      simp only [eval_sub, eval_mul, eval_X, eval_C]
    have hnorm := pseudoJacobiNorm_recurrence A (n + 1) hn1L2
      (by simpa only [Nat.add_sub_cancel] using hnL2) (by push_cast at hN ⊢; linarith) (by omega)
    have hscale : (pseudoJacobiNorm A (n + 1) hn1L2)⁻¹ * pseudoJacobiBeta A (n + 1) =
        (pseudoJacobiNorm A n hnL2)⁻¹ := by
      rw [inv_mul_eq_div, inv_eq_one_div]
      apply (div_eq_div_iff (pseudoJacobiNorm_ne_zero A (n + 1) hn1L2)
        (pseudoJacobiNorm_ne_zero A n hnL2)).mpr
      simpa only [one_mul, Nat.add_sub_cancel] using hnorm.symm
    rw [pseudoJacobiContraction_succ, mul_add, ih hprev]
    let a (z : ℝ) := (pseudoJacobiPolynomial A n hn).eval z
    let b (z : ℝ) := (pseudoJacobiPolynomial A (n + 1) hprev).eval z
    let c := pseudoJacobiBeta A (n + 1)
    let m := (pseudoJacobiNorm A (n + 1) hn1L2)⁻¹
    change (pseudoJacobiNorm A n hnL2)⁻¹ * (b x * a y - a x * b y) +
      (x - y) * (m * b x * b y) =
      m * ((pseudoJacobiPolynomial A (n + 1 + 1) _).eval x * b y -
        b x * (pseudoJacobiPolynomial A (n + 1 + 1) _).eval y)
    rw [hrec_eval, hrec_eval, ← hscale]
    change m * c * (b x * a y - a x * b y) + (x - y) * (m * b x * b y) =
      m * ((x * b x - c * a x) * b y - b x * (y * b y - c * a y))
    ring

private theorem abs_dslope_sub_lt_of_deriv {f g : ℝ → ℝ} {a b u v ε : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ Icc a b, DifferentiableAt ℝ g x)
    (hε : ∀ x ∈ Icc a b, |deriv f x - deriv g x| < ε) :
    |dslope f u v - dslope g u v| < ε := by
  rcases eq_or_ne v u with rfl | hne
  · simpa only [dslope_same] using hε v hv
  rw [dslope_of_ne _ hne, dslope_of_ne _ hne]
  let l := min u v
  let r := max u v
  have hab : l < r := min_lt_max.mpr hne.symm
  have hsub : Icc l r ⊆ Icc a b :=
    Icc_subset_Icc (le_min hu.1 hv.1) (max_le hu.2 hv.2)
  have hcont : ContinuousOn (f - g) (Icc l r) := fun x hx =>
    ((hf x (hsub hx)).sub (hg x (hsub hx))).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (f - g) (Ioo l r) := by
    intro x hx
    have hxi := hsub (Ioo_subset_Icc_self hx)
    exact ((hf x hxi).sub (hg x hxi)).differentiableWithinAt
  obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope' (f - g) hab hcont hdiff
  have hcm := hsub (Ioo_subset_Icc_self hc)
  have hvalue : slope (f - g) l r = slope f u v - slope g u v := by
    have hswap (h : ℝ → ℝ) : slope h l r = slope h u v := by
      unfold l r
      rcases le_total u v with huv | hvu
      · rw [min_eq_left huv, max_eq_right huv]
      · rw [min_eq_right hvu, max_eq_left hvu, slope_comm]
    rw [hswap]
    simp only [slope_def_field, Pi.sub_apply]
    ring
  rw [deriv_sub (hf c hcm) (hg c hcm), hvalue] at heq
  rw [← heq]
  exact hε c hcm

/-- The mean value theorem controls the moving diagonal from local uniform
convergence of the derivatives. Away from the diagonal the denominator is
locally bounded away from zero. -/
theorem tendstoLocallyUniformlyOn_dslope {ι : Type*} {p : Filter ι}
    {U : Set ℝ} (hU : IsOpen U) {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : TendstoLocallyUniformlyOn F f p U)
    (hD : TendstoLocallyUniformlyOn (fun n => deriv (F n)) (deriv f) p U)
    (hFdiff : ∀ n x, x ∈ U → DifferentiableAt ℝ (F n) x)
    (hfdiff : ∀ x ∈ U, DifferentiableAt ℝ f x) :
    TendstoLocallyUniformlyOn (fun n (q : ℝ × ℝ) => dslope (F n) q.2 q.1)
      (fun q => dslope f q.2 q.1) p (U ×ˢ U) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε q hq
  rcases q with ⟨z, w⟩
  rcases (show z ∈ U ∧ w ∈ U from hq) with ⟨hz, hw⟩
  rw [(hU.prod hU).nhdsWithin_eq hq]
  rcases eq_or_ne z w with rfl | hzw
  · obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
    let J := Metric.closedBall z (R / 2)
    have hJU : J ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hRU
    have hJ : J ∈ 𝓝 z := Metric.closedBall_mem_nhds z (by linarith)
    refine ⟨J ×ˢ J, prod_mem_nhds hJ hJ, ?_⟩
    have hDJ := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hD J hJU
      (isCompact_closedBall z (R / 2))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hDJ ε hε] with n hn q hq'
    change q.1 ∈ J ∧ q.2 ∈ J at hq'
    rw [Real.dist_eq]
    have hJE : J = Icc (z - R / 2) (z + R / 2) := Real.closedBall_eq_Icc
    refine abs_dslope_sub_lt_of_deriv (hJE ▸ hq'.2) (hJE ▸ hq'.1)
      (fun x hx => hfdiff x (hJU (hJE.symm ▸ hx)))
      (fun x hx => hFdiff n x (hJU (hJE.symm ▸ hx))) ?_
    intro x hx
    simpa only [Real.dist_eq] using hn x (hJE.symm ▸ hx)
  · let δ := |z - w| / 2
    have hδ : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hzw))
    have hsep₀ : δ < |z - w| := half_lt_self (abs_pos.mpr (sub_ne_zero.mpr hzw))
    have hsep : {q : ℝ × ℝ | δ < |q.1 - q.2|} ∈ 𝓝 (z, w) :=
      (isOpen_lt continuous_const ((continuous_fst.sub continuous_snd).abs)).mem_nhds hsep₀
    obtain ⟨V, hVz, hV⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hF (ε * δ / 2)
      (half_pos (mul_pos hε hδ)) z hz
    obtain ⟨W, hWw, hW⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hF (ε * δ / 2)
      (half_pos (mul_pos hε hδ)) w hw
    rw [hU.nhdsWithin_eq hz] at hVz
    rw [hU.nhdsWithin_eq hw] at hWw
    refine ⟨(V ×ˢ W) ∩ {q | δ < |q.1 - q.2|}, inter_mem (prod_mem_nhds hVz hWw) hsep, ?_⟩
    filter_upwards [hV, hW] with n hnV hnW q hq'
    have hgap : δ < |q.1 - q.2| := hq'.2
    have hne : q.1 ≠ q.2 := sub_ne_zero.mp (abs_pos.mp (hδ.trans hgap))
    have hv := hnV q.1 hq'.1.1
    have hw' := hnW q.2 hq'.1.2
    rw [Real.dist_eq] at hv hw'
    rw [Real.dist_eq, dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field,
      slope_def_field, ← sub_div, abs_div, div_lt_iff₀ (hδ.trans hgap)]
    calc
      |f q.1 - f q.2 - (F n q.1 - F n q.2)| = |(f q.1 - F n q.1) - (f q.2 - F n q.2)| := by
        congr 1
        ring
      _ ≤ |f q.1 - F n q.1| + |f q.2 - F n q.2| := abs_sub _ _
      _ < ε * δ := by linarith
      _ ≤ ε * |q.1 - q.2| := mul_le_mul_of_nonneg_left hgap.le hε.le

theorem locallyUniformly_fixed {ι X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {p : Filter ι} {U : Set X} (f : X → Y) :
    TendstoLocallyUniformlyOn (fun _ => f) f p U := by
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  intro V hV
  exact Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV

theorem locallyUniformly_constant {ι X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {p : Filter ι} {a : ι → Y} {b : Y} {U : Set X} (h : Tendsto a p (𝓝 b)) :
    TendstoLocallyUniformlyOn (fun n _ => a n) (fun _ => b) p U := by
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn x hx
  rw [dist_comm]
  exact hn

theorem tendstoLocallyUniformlyOn_mul_deriv {ι : Type*} {p : Filter ι}
    {U : Set ℝ} {F : ι → ℝ → ℝ} {f g : ℝ → ℝ}
    (hF : TendstoLocallyUniformlyOn F f p U)
    (hD : TendstoLocallyUniformlyOn (fun n => deriv (F n)) (deriv f) p U)
    (hFdiff : ∀ n x, x ∈ U → DifferentiableAt ℝ (F n) x)
    (hfdiff : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hcD : ContinuousOn (deriv f) U)
    (hg : ∀ x ∈ U, ContDiffAt ℝ 1 g x) :
    TendstoLocallyUniformlyOn (fun n => deriv (g * F n)) (deriv (g * f)) p U := by
  have hcf : ContinuousOn f U := fun x hx => (hfdiff x hx).continuousAt.continuousWithinAt
  have hcg : ContinuousOn g U := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hcDg : ContinuousOn (deriv g) U := fun x hx =>
    (continuousAt_deriv_of_contDiffAt_one (hg x hx)).continuousWithinAt
  have h₁ := (locallyUniformly_fixed (p := p) (U := U) (deriv g)).mul₀ hF hcDg hcf
  have h₂ := (locallyUniformly_fixed (p := p) (U := U) g).mul₀ hD hcg hcD
  apply (h₁.add h₂).congr_right ?_ |>.congr ?_
  · intro x hx
    exact (deriv_mul ((hg x hx).differentiableAt one_ne_zero) (hfdiff x hx)).symm
  · intro n x hx
    exact (deriv_mul ((hg x hx).differentiableAt one_ne_zero) (hFdiff n x hx)).symm

private theorem contDiffAt_scaledPseudoJacobiRatio (r : ℝ) (N d : ℕ) (hr : 0 < r)
    {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 (scaledPseudoJacobiRatio r N d hr) x := by
  unfold scaledPseudoJacobiRatio
  have hM : ContDiffAt ℝ 1 (fun t : ℝ => ((N + 1 : ℕ) : ℝ) * t) x :=
    contDiffAt_const.mul contDiffAt_id
  apply ContDiffAt.div
  · let hp := pseudoJacobiPolynomial (r + ((N + d : ℕ) : ℝ)) (N + d) (by linarith)
    have hc (p : ℝ[X]) : ContDiff ℝ 1 (fun t : ℝ => p.eval t) := by
      induction p using Polynomial.induction_on' with
      | add f g hf hg => simpa only [Polynomial.eval_add] using hf.add hg
      | monomial k a =>
        simpa only [Polynomial.eval_monomial, id_eq] using
          (contDiff_const (c := a)).mul (contDiff_id.pow k)
    change ContDiffAt ℝ 1 ((fun t : ℝ => hp.eval t) ∘ fun t : ℝ => ((N + 1 : ℕ) : ℝ) * t) x
    exact (hc hp).contDiffAt.comp x hM
  · exact hM.pow _
  · exact pow_ne_zero _ (mul_pos (by positivity) hx).ne'

private theorem differentiableAt_jacobiBesselProfile (r : ℝ) (hr : 0 < r)
    {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (jacobiBesselProfile r) x := by
  have h := ((differentiable_jacobiBesselLimit r hr) ((x⁻¹ : ℝ) : ℂ)).hasDerivAt.real_of_complex
  have hc := h.comp x (hasDerivAt_inv hx.ne')
  have he : jacobiBesselProfile r =ᶠ[𝓝 x]
      (fun y : ℝ => (jacobiBesselLimit r ((y⁻¹ : ℝ) : ℂ)).re) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [← jacobiBesselProfile_eq_limit r y hy, Complex.ofReal_re]
  exact (hc.congr_of_eventuallyEq he).differentiableAt

private theorem contDiffAt_jacobiBesselProfile (r : ℝ) (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 1 (jacobiBesselProfile r) x := by
  apply ContDiffOn.contDiffAt (s := Ioi 0) _ (isOpen_Ioi.mem_nhds hx)
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun _ hy => (differentiableAt_jacobiBesselProfile r hr hy).differentiableWithinAt,
    by simp, contDiffOn_zero.mpr (continuousOn_deriv_jacobiBesselProfile r hr)⟩

noncomputable def besselPower (s r x : ℝ) : ℝ := (2 : ℝ) ^ s * x ^ (-r)

theorem contDiffAt_besselPower (s r : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 1 (besselPower s r) x :=
  (contDiffAt_const (c := (2 : ℝ) ^ s)).mul (contDiffAt_id.rpow_const_of_ne hx.ne')

noncomputable def normalizedFiniteBesselProfile (s r : ℝ) (N d : ℕ) (hr : 0 < r) :
    ℝ → ℝ := besselPower s r * scaledPseudoJacobiRatio r N d hr

noncomputable def normalizedLimitBesselProfile (s r : ℝ) : ℝ → ℝ :=
  besselPower s r * jacobiBesselProfile r

theorem contDiffAt_normalizedFiniteBesselProfile (s r : ℝ) (N d : ℕ) (hr : 0 < r)
    {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 (normalizedFiniteBesselProfile s r N d hr) x :=
  (contDiffAt_besselPower s r hx).mul (contDiffAt_scaledPseudoJacobiRatio r N d hr hx)

private theorem contDiffAt_normalizedLimitBesselProfile (s r : ℝ) (hr : 0 < r)
    {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 (normalizedLimitBesselProfile s r) x :=
  (contDiffAt_besselPower s r hx).mul (contDiffAt_jacobiBesselProfile r hr hx)

private theorem tendstoLocallyUniformlyOn_normalizedBesselProfile (s r : ℝ) (d : ℕ)
    (hr : 0 < r) (hd : d ≤ 1) :
    TendstoLocallyUniformlyOn (fun N => normalizedFiniteBesselProfile s r N d hr)
      (normalizedLimitBesselProfile s r) atTop (Ioi 0) :=
  (locallyUniformly_fixed (besselPower s r)).mul₀
    (tendstoLocallyUniformlyOn_scaledPseudoJacobiRatio r d hr hd)
    (fun _ hx => (contDiffAt_besselPower s r hx).continuousAt.continuousWithinAt)
    (continuousOn_jacobiBesselProfile r hr)

private theorem tendstoLocallyUniformlyOn_deriv_normalizedBesselProfile (s r : ℝ) (d : ℕ)
    (hr : 0 < r) (hd : d ≤ 1) :
    TendstoLocallyUniformlyOn (fun N => deriv (normalizedFiniteBesselProfile s r N d hr))
      (deriv (normalizedLimitBesselProfile s r)) atTop (Ioi 0) :=
  tendstoLocallyUniformlyOn_mul_deriv
    (tendstoLocallyUniformlyOn_scaledPseudoJacobiRatio r d hr hd)
    (tendstoLocallyUniformlyOn_deriv_scaledPseudoJacobiRatio r d hr hd)
    (fun N _ hx => (contDiffAt_scaledPseudoJacobiRatio r N d hr hx).differentiableAt one_ne_zero)
    (fun _ hx => differentiableAt_jacobiBesselProfile r hr hx)
    (continuousOn_deriv_jacobiBesselProfile r hr) (fun _ hx => contDiffAt_besselPower s r hx)

noncomputable def signExtension (e : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sign x ^ e * f |x|

theorem contDiffAt_signExtension {f : ℝ → ℝ} (e : ℕ) {x : ℝ} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ 1 f |x|) : ContDiffAt ℝ 1 (signExtension e f) x :=
  ((contDiffAt_sign_of_ne_zero hx).pow e).mul (hf.comp x (contDiffAt_abs hx))

private theorem deriv_signExtension {f : ℝ → ℝ} (e : ℕ) {x : ℝ} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ f |x|) :
    deriv (signExtension e f) x = Real.sign x ^ e * (Real.sign x * deriv f |x|) := by
  have hpower : HasDerivAt (fun t => Real.sign t ^ e) 0 x := by
    refine (hasDerivAt_const x (Real.sign x ^ e)).congr_of_eventuallyEq ?_
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [eventually_lt_nhds h] with y hy
      rw [Real.sign_of_neg hy, Real.sign_of_neg h]
    · filter_upwards [eventually_gt_nhds h] with y hy
      rw [Real.sign_of_pos hy, Real.sign_of_pos h]
  have habs : HasDerivAt (fun t : ℝ => |t|) (Real.sign x) x := by
    rcases lt_or_gt_of_ne hx with h | h
    · simpa only [Real.sign_of_neg h] using hasDerivAt_abs_neg h
    · simpa only [Real.sign_of_pos h] using hasDerivAt_abs_pos h
  have hcomp : HasDerivAt (fun t => f |t|) (deriv f |x| * Real.sign x) x :=
    hf.hasDerivAt.comp x habs
  have hh := (hpower.mul hcomp).deriv
  simp only [zero_mul, zero_add] at hh
  change deriv (signExtension e f) x = _ at hh
  rw [hh]
  ring

private theorem continuousOn_sign_power (e : ℕ) :
    ContinuousOn (fun x => Real.sign x ^ e) huaPickrellPointSpace :=
  fun _ hx => ((contDiffAt_sign_of_ne_zero hx).pow e).continuousAt.continuousWithinAt

private theorem abs_mapsTo_positive : MapsTo (fun x : ℝ => |x|) huaPickrellPointSpace (Ioi 0) :=
  fun _ hx => abs_pos.mpr hx

theorem tendstoLocallyUniformlyOn_signExtension {ι : Type*} {p : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (e : ℕ)
    (h : TendstoLocallyUniformlyOn F f p (Ioi 0)) (hc : ContinuousOn f (Ioi 0)) :
    TendstoLocallyUniformlyOn (fun n => signExtension e (F n)) (signExtension e f)
      p huaPickrellPointSpace :=
  (locallyUniformly_fixed _).mul₀
    (h.comp _ abs_mapsTo_positive continuous_abs.continuousOn) (continuousOn_sign_power e)
    (hc.comp continuous_abs.continuousOn abs_mapsTo_positive)

theorem tendstoLocallyUniformlyOn_deriv_signExtension {ι : Type*} {p : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (e : ℕ)
    (h : TendstoLocallyUniformlyOn (fun n => deriv (F n)) (deriv f) p (Ioi 0))
    (hFc : ∀ n x, 0 < x → DifferentiableAt ℝ (F n) x)
    (hfc : ∀ x, 0 < x → DifferentiableAt ℝ f x)
    (hdc : ContinuousOn (deriv f) (Ioi 0)) :
    TendstoLocallyUniformlyOn (fun n => deriv (signExtension e (F n)))
      (deriv (signExtension e f)) p huaPickrellPointSpace := by
  apply (tendstoLocallyUniformlyOn_signExtension (e + 1) h hdc).congr_right ?_ |>.congr ?_
  · intro x hx
    rw [deriv_signExtension e hx (hfc _ (abs_mapsTo_positive hx))]
    unfold signExtension
    rw [pow_succ, mul_assoc]
  · intro n x hx
    rw [deriv_signExtension e hx (hFc n _ (abs_mapsTo_positive hx))]
    unfold signExtension
    rw [pow_succ, mul_assoc]

theorem signExtension_limit_eq_Y1 (s x : ℝ) (hx : x ≠ 0) :
    signExtension 0 (normalizedLimitBesselProfile s s) x = huaPickrellBesselY1 s x := by
  have h := abs_pos.mpr hx
  rw [signExtension, pow_zero, one_mul]
  change (2 : ℝ) ^ s * |x| ^ (-s) * jacobiBesselProfile s |x| = huaPickrellBesselY1 s x
  rw [← besselLimitP_eq_profile s |x| h, ← huaPickrellBesselY1_eq_besselLimitP s |x| h]
  simp only [huaPickrellBesselY1, abs_abs]

theorem signExtension_limit_eq_Y2 (s x : ℝ) (hx : x ≠ 0) :
    signExtension 1 (normalizedLimitBesselProfile s (s + 1)) x = huaPickrellBesselY2 s x := by
  have h := abs_pos.mpr hx
  rw [signExtension, pow_one]
  change Real.sign x * ((2 : ℝ) ^ s * |x| ^ (-(s + 1)) * jacobiBesselProfile (s + 1) |x|) = _
  rw [show -(s + 1) = -s - 1 by ring, ← besselLimitQ_eq_profile s |x| h,
    ← huaPickrellBesselY2_eq_besselLimitQ s |x| h]
  simp only [huaPickrellBesselY2, Real.sign_of_pos h, abs_abs]
  ring

theorem tendstoLocallyUniformlyOn_signedNormalizedBesselProfile (s r : ℝ) (d e : ℕ)
    (hr : 0 < r) (hd : d ≤ 1) (f : ℝ → ℝ)
    (heq : huaPickrellPointSpace.EqOn (signExtension e (normalizedLimitBesselProfile s r)) f) :
    TendstoLocallyUniformlyOn (fun N => signExtension e (normalizedFiniteBesselProfile s r N d hr))
      f atTop huaPickrellPointSpace ∧
    TendstoLocallyUniformlyOn
      (fun N => deriv (signExtension e (normalizedFiniteBesselProfile s r N d hr)))
      (deriv f) atTop huaPickrellPointSpace := by
  have hF N x (hx : 0 < x) := contDiffAt_normalizedFiniteBesselProfile s r N d hr hx
  have hf x (hx : 0 < x) := contDiffAt_normalizedLimitBesselProfile s r hr hx
  refine ⟨(tendstoLocallyUniformlyOn_signExtension e
    (tendstoLocallyUniformlyOn_normalizedBesselProfile s r d hr hd)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)).congr_right heq, ?_⟩
  have h := tendstoLocallyUniformlyOn_deriv_signExtension e
    (tendstoLocallyUniformlyOn_deriv_normalizedBesselProfile s r d hr hd)
    (fun n x hx => (hF n x hx).differentiableAt one_ne_zero)
    (fun x hx => (hf x hx).differentiableAt one_ne_zero)
    (fun x hx => (continuousAt_deriv_of_contDiffAt_one (hf x hx)).continuousWithinAt)
  apply h.congr_right
  intro x hx
  have he : signExtension e (normalizedLimitBesselProfile s r) =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_huaPickrellPointSpace.mem_nhds hx] with y hy
    exact heq hy
  exact he.deriv_eq

noncomputable def finiteBesselWeight (s : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (cauchyScalingWeight s N x)

private theorem cauchyScalingWeight_abs (s : ℝ) (N : ℕ) (x : ℝ) :
    cauchyScalingWeight s N |x| = cauchyScalingWeight s N x := by
  simp only [cauchyScalingWeight, mul_pow, sq_abs]

theorem tendstoLocallyUniformlyOn_finiteBesselWeight (s : ℝ) (hs : 0 ≤ s) :
    TendstoLocallyUniformlyOn (finiteBesselWeight s) (fun _ => 1) atTop huaPickrellPointSpace := by
  have h := ((tendstoLocallyUniformlyOn_cauchyScalingWeight s hs).comp _ abs_mapsTo_positive
    continuous_abs.continuousOn).congr (fun N x _ => cauchyScalingWeight_abs s N x)
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε x hx
  obtain ⟨δ, hδ, hδsqrt⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_sqrt.continuousAt (x := 1)) ε hε
  obtain ⟨U, hU, hclose⟩ := h δ hδ x hx
  refine ⟨U, hU, ?_⟩
  filter_upwards [hclose] with N hN y hy
  rw [finiteBesselWeight, ← Real.sqrt_one, dist_comm]
  exact hδsqrt (by rw [dist_comm]; exact hN y hy)

theorem continuousAt_finiteBesselWeight (s : ℝ) (N : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (finiteBesselWeight s N) x := by
  let M : ℝ := ((N + 1 : ℕ) : ℝ)
  have hMx : M * x ≠ 0 := mul_ne_zero (by positivity) hx
  have hbase : ContinuousAt (fun y : ℝ => 1 + ((M * y) ^ 2)⁻¹) x :=
    continuousAt_const.add ((((continuous_const.mul continuous_id).pow 2).continuousAt).inv₀
      (pow_ne_zero 2 hMx))
  have hp : ContinuousAt (fun y : ℝ => (1 + ((M * y) ^ 2)⁻¹) ^ (-s - M)) x := by
    apply hbase.rpow_const
    exact Or.inl (by positivity)
  exact Real.continuous_sqrt.continuousAt.comp hp

theorem besselCoefficient_eq_scaleLimit (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    huaPickrellBesselCoefficient s = cauchyDensityScaleLimit s * (2 : ℝ) ^ (-(2 * s)) := by
  have hg := Real.Gamma_mul_Gamma_add_half (s + 1 / 2)
  rw [show s + 1 / 2 + 1 / 2 = s + 1 by ring, show 2 * (s + 1 / 2) = 2 * s + 1 by ring,
    show 1 - (2 * s + 1) = -(2 * s) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hg
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : (2 : ℝ) ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hG : Real.Gamma (s + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have he : Real.Gamma (2 * s + 1) =
      Real.Gamma (s + 1 / 2) * Real.Gamma (s + 1) * (2 : ℝ) ^ (2 * s) / Real.sqrt Real.pi := by
    apply (eq_div_iff hp).mpr
    rw [hg]
    field_simp
  rw [huaPickrellBesselCoefficient, he, cauchyDensityScaleLimit,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  nth_rw 1 [← Real.sq_sqrt Real.pi_pos.le]
  field_simp

theorem sqrt_cauchyWeight_factor (A t : ℝ) (ht : t ≠ 0) :
    Real.sqrt (cauchyWeight A t) =
      |t| ^ (-A) * Real.sqrt ((1 + (t ^ 2)⁻¹) ^ (-A)) := by
  have he : 1 + t ^ 2 = t ^ 2 * (1 + (t ^ 2)⁻¹) := by
    rw [mul_add, mul_one, mul_inv_cancel₀ (pow_ne_zero 2 ht), add_comm]
  have hr : Real.sqrt ((t ^ 2) ^ (-A)) = |t| ^ (-A) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg t), ← sq_abs t,
      ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
    congr 1
    norm_num
    ring
  change Real.sqrt ((1 + t ^ 2) ^ (-A)) = _
  rw [he, Real.mul_rpow (sq_nonneg t) (by positivity), Real.sqrt_mul (by positivity), hr]

private theorem normalizedFiniteBesselProfile_weight_positive (s r : ℝ) (N d : ℕ)
    (hr : 0 < r) (hA : r + ((N + d : ℕ) : ℝ) = s + ((N + 1 : ℕ) : ℝ))
    (x : ℝ) (hx : 0 < x) :
    let M : ℝ := ((N + 1 : ℕ) : ℝ)
    let p := pseudoJacobiPolynomial (r + ((N + d : ℕ) : ℝ)) (N + d) (by linarith)
    finiteBesselWeight s N x * normalizedFiniteBesselProfile s r N d hr x =
      (2 : ℝ) ^ s * M ^ r * Real.sqrt (cauchyWeight (s + M) (M * x)) * p.eval (M * x) := by
  dsimp only
  let M : ℝ := ((N + 1 : ℕ) : ℝ)
  let k := N + d
  let p := pseudoJacobiPolynomial (r + (k : ℝ)) k (by linarith)
  have hM : 0 < M := by dsimp [M]; positivity
  have ht := mul_pos hM hx
  have hco : M ^ r * (M * x) ^ (-(s + M)) = x ^ (-r) / (M * x) ^ k := by
    have he : -(s + M) = -r - (k : ℝ) := by dsimp [M, k]; linarith
    rw [he, Real.rpow_sub ht, Real.rpow_natCast, ← mul_div_assoc,
      Real.mul_rpow hM.le hx.le, ← mul_assoc, ← Real.rpow_add hM, add_neg_cancel,
      Real.rpow_zero, one_mul]
  have hw : Real.sqrt (cauchyWeight (s + M) (M * x)) =
      (M * x) ^ (-(s + M)) * finiteBesselWeight s N x := by
    rw [sqrt_cauchyWeight_factor _ _ ht.ne', abs_of_pos ht]
    unfold finiteBesselWeight cauchyScalingWeight
    change _ * √((1 + ((M * x) ^ 2)⁻¹) ^ (-(s + M))) =
      _ * √((1 + ((M * x) ^ 2)⁻¹) ^ (-s - M))
    rw [show -(s + M) = -s - M by ring]
  change finiteBesselWeight s N x * ((2 : ℝ) ^ s * x ^ (-r) * (p.eval (M * x) / (M * x) ^ k)) =
    (2 : ℝ) ^ s * M ^ r * Real.sqrt (cauchyWeight (s + M) (M * x)) * p.eval (M * x)
  rw [hw]
  calc
    _ = (2 : ℝ) ^ s * (x ^ (-r) / (M * x) ^ k) * finiteBesselWeight s N x * p.eval (M * x) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    _ = _ := by rw [← hco]; ring

theorem pseudoJacobiPolynomial_eval_abs_mul (A M : ℝ) (k : ℕ) (hA : (k : ℝ) < A)
    {x : ℝ} (hx : x ≠ 0) :
    (pseudoJacobiPolynomial A k hA).eval (M * |x|) =
    Real.sign x ^ k * (pseudoJacobiPolynomial A k hA).eval (M * x) := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · have h := congrArg (fun p : ℝ[X] => p.eval (M * x)) (pseudoJacobiPolynomial_parity A k hA)
    simp only [eval_comp, eval_neg, eval_X, eval_mul, eval_C] at h
    simpa only [abs_of_neg hn, Real.sign_of_neg hn, mul_neg] using h
  · simp only [abs_of_pos hp, Real.sign_of_pos hp, one_pow, one_mul]

theorem normalizedFiniteBesselProfile_weight_signed (s r : ℝ) (N d e : ℕ)
    (hr : 0 < r) (hA : r + ((N + d : ℕ) : ℝ) = s + ((N + 1 : ℕ) : ℝ))
    {x : ℝ} (hx : x ≠ 0) :
    let M : ℝ := ((N + 1 : ℕ) : ℝ)
    let p := pseudoJacobiPolynomial (r + ((N + d : ℕ) : ℝ)) (N + d) (by linarith)
    finiteBesselWeight s N x * signExtension e (normalizedFiniteBesselProfile s r N d hr) x =
      (2 : ℝ) ^ s * M ^ r * Real.sign x ^ (e + (N + d)) *
        Real.sqrt (cauchyWeight (s + M) (M * x)) * p.eval (M * x) := by
  dsimp only
  let M : ℝ := ((N + 1 : ℕ) : ℝ)
  let p := pseudoJacobiPolynomial (r + ((N + d : ℕ) : ℝ)) (N + d) (by linarith)
  have hp := normalizedFiniteBesselProfile_weight_positive s r N d hr hA |x| (abs_pos.mpr hx)
  have hw : finiteBesselWeight s N |x| = finiteBesselWeight s N x := by
    rw [finiteBesselWeight, cauchyScalingWeight_abs, ← finiteBesselWeight]
  have hw' : cauchyWeight (s + M) (M * |x|) = cauchyWeight (s + M) (M * x) := by
    simp only [cauchyWeight, mul_pow, sq_abs]
  dsimp only at hp
  rw [hw, hw', pseudoJacobiPolynomial_eval_abs_mul _ _ _ _ hx] at hp
  change finiteBesselWeight s N x * (Real.sign x ^ e *
    normalizedFiniteBesselProfile s r N d hr |x|) = (2 : ℝ) ^ s * M ^ r *
    Real.sign x ^ (e + (N + d)) * Real.sqrt (cauchyWeight (s + M) (M * x)) * p.eval (M * x)
  rw [pow_add]
  calc
    _ = Real.sign x ^ e * (finiteBesselWeight s N x *
        normalizedFiniteBesselProfile s r N d hr |x|) := by ring
    _ = _ := by rw [hp]; ring

/-- A two-profile kernel with the moving diagonal supplied by `dslope`. -/
noncomputable def besselKernelFormula (C : ℝ) (H F G : ℝ → ℝ) (z w : ℝ) : ℝ :=
  (C * (H z * H w)) * (G w * dslope F w z - F w * dslope G w z)

theorem besselKernelFormula_of_ne (C : ℝ) (H F G : ℝ → ℝ) (z w : ℝ) (hzw : z ≠ w) :
    besselKernelFormula C H F G z w =
      C * (((H z * F z) * (H w * G w) - (H w * F w) * (H z * G z)) / (z - w)) := by
  unfold besselKernelFormula
  rw [dslope_of_ne _ hzw, dslope_of_ne _ hzw, slope_def_field, slope_def_field]
  simp only [div_eq_mul_inv]
  ring

theorem continuousAt_besselKernelFormula (C : ℝ) {H F G : ℝ → ℝ} {z w : ℝ}
    (hWz : ContinuousAt H z) (hWw : ContinuousAt H w)
    (hFz : ContDiffAt ℝ 1 F z) (hFw : ContDiffAt ℝ 1 F w)
    (hGz : ContDiffAt ℝ 1 G z) (hGw : ContDiffAt ℝ 1 G w) :
    ContinuousAt (fun p : ℝ × ℝ => besselKernelFormula C H F G p.1 p.2) (z, w) := by
  have hf : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (z, w) := continuous_fst.continuousAt
  have hg : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (z, w) := continuous_snd.continuousAt
  exact (continuousAt_const.mul ((hWz.comp hf).mul (hWw.comp hg))).mul
    (((hGw.continuousAt.comp hg).mul (continuousAt_joint_dslope hFz hFw)).sub
      ((hFw.continuousAt.comp hg).mul (continuousAt_joint_dslope hGz hGw)))

theorem eqOn_punctured_product_of_eq_off_diagonal {K L : ℝ → ℝ → ℝ}
    (hK : ∀ z w : ℝ, z ≠ 0 → w ≠ 0 → ContinuousAt (fun p : ℝ × ℝ => K p.1 p.2) (z, w))
    (hL : ∀ z w : ℝ, z ≠ 0 → w ≠ 0 → ContinuousAt (fun p : ℝ × ℝ => L p.1 p.2) (z, w))
    (hEq : ∀ z w : ℝ, z ≠ 0 → w ≠ 0 → z ≠ w → K z w = L z w)
    {z w : ℝ} (hz : z ≠ 0) (hw : w ≠ 0) : K z w = L z w := by
  rcases eq_or_ne z w with rfl | hzw
  · have hpair : ContinuousAt (fun x : ℝ => (x, z)) z := continuousAt_id.prodMk continuousAt_const
    have hf : ContinuousAt (fun x : ℝ => K x z) z :=
      (hK z z hz hz).comp (f := fun x : ℝ => (x, z)) hpair
    have hg : ContinuousAt (fun x : ℝ => L x z) z :=
      (hL z z hz hz).comp (f := fun x : ℝ => (x, z)) hpair
    have hNear : (fun x : ℝ => K x z) =ᶠ[𝓝[≠] z] (fun x : ℝ => L x z) := by
      have hne : ∀ᶠ x : ℝ in 𝓝[≠] z, x ≠ z := eventually_nhdsWithin_of_forall (by simp)
      have h0 : ∀ᶠ x : ℝ in 𝓝[≠] z, x ≠ 0 := (eventually_ne_nhds hz).filter_mono nhdsWithin_le_nhds
      filter_upwards [hne, h0] with x hxz hx0
      exact hEq x z hx0 hz hxz
    exact ((hf.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hg).mp hNear).eq_of_nhds
  · exact hEq z w hz hw hzw

/-- The signed Bessel kernel limit follows from convergence of the two
profiles with their first derivatives, the scalar factor, and the weights. -/
theorem tendstoLocallyUniformlyOn_besselKernelFormula (s : ℝ)
    {C : ℕ → ℝ} {H F G : ℕ → ℝ → ℝ}
    (h₁ : TendstoLocallyUniformlyOn F (huaPickrellBesselY1 s) atTop huaPickrellPointSpace ∧
      TendstoLocallyUniformlyOn (fun N => deriv (F N)) (deriv (huaPickrellBesselY1 s)) atTop
        huaPickrellPointSpace)
    (h₂ : TendstoLocallyUniformlyOn G (huaPickrellBesselY2 s) atTop huaPickrellPointSpace ∧
      TendstoLocallyUniformlyOn (fun N => deriv (G N)) (deriv (huaPickrellBesselY2 s)) atTop
        huaPickrellPointSpace)
    (hF₁ : ∀ N x, x ∈ huaPickrellPointSpace → ContDiffAt ℝ 1 (F N) x)
    (hF₂ : ∀ N x, x ∈ huaPickrellPointSpace → ContDiffAt ℝ 1 (G N) x)
    (hW : TendstoLocallyUniformlyOn H (fun _ => 1) atTop huaPickrellPointSpace)
    (hcoef : Tendsto C atTop (𝓝 (huaPickrellBesselCoefficient s))) :
    TendstoLocallyUniformlyOn (fun N (p : ℝ × ℝ) => besselKernelFormula (C N) (H N) (F N) (G N) p.1 p.2)
      (fun p => huaPickrellBesselKernel s p.1 p.2) atTop
      (huaPickrellPointSpace ×ˢ huaPickrellPointSpace) := by
  let U := huaPickrellPointSpace
  let T := U ×ˢ U
  let u := huaPickrellBesselY1 s
  let v := huaPickrellBesselY2 s
  have hfst : MapsTo (Prod.fst : ℝ × ℝ → ℝ) T U := fun _ hx => hx.1
  have hsnd : MapsTo (Prod.snd : ℝ × ℝ → ℝ) T U := fun _ hx => hx.2
  have h₁w := h₁.1.comp Prod.snd hsnd continuous_snd.continuousOn
  have h₂w := h₂.1.comp Prod.snd hsnd continuous_snd.continuousOn
  have h₁div := tendstoLocallyUniformlyOn_dslope isOpen_huaPickrellPointSpace h₁.1 h₁.2
    (fun N _ hx => (hF₁ N _ hx).differentiableAt one_ne_zero)
    (fun _ hx => (contDiffAt_huaPickrellBesselY1 s hx).differentiableAt one_ne_zero)
  have h₂div := tendstoLocallyUniformlyOn_dslope isOpen_huaPickrellPointSpace h₂.1 h₂.2
    (fun N _ hx => (hF₂ N _ hx).differentiableAt one_ne_zero)
    (fun _ hx => (contDiffAt_huaPickrellBesselY2 s hx).differentiableAt one_ne_zero)
  have hu : ContinuousOn (u ∘ Prod.snd) T :=
    (contDiffOn_huaPickrellBesselY1 s).continuousOn.comp continuous_snd.continuousOn hsnd
  have hv : ContinuousOn (v ∘ Prod.snd) T :=
    (contDiffOn_huaPickrellBesselY2 s).continuousOn.comp continuous_snd.continuousOn hsnd
  have hud : ContinuousOn (fun q : ℝ × ℝ => dslope u q.2 q.1) T := by
    rintro ⟨z, w⟩ h
    exact (continuousAt_joint_dslope (contDiffAt_huaPickrellBesselY1 s h.1)
      (contDiffAt_huaPickrellBesselY1 s h.2)).continuousWithinAt
  have hvd : ContinuousOn (fun q : ℝ × ℝ => dslope v q.2 q.1) T := by
    rintro ⟨z, w⟩ h
    exact (continuousAt_joint_dslope (contDiffAt_huaPickrellBesselY2 s h.1)
      (contDiffAt_huaPickrellBesselY2 s h.2)).continuousWithinAt
  have hprofile := (h₂w.mul₀ h₁div hv hud).sub (h₁w.mul₀ h₂div hu hvd)
  have hprofCont := (hv.mul hud).sub (hu.mul hvd)
  have hWp₁ := hW.comp Prod.fst hfst continuous_fst.continuousOn
  have hWp₂ := hW.comp Prod.snd hsnd continuous_snd.continuousOn
  have hWprod := hWp₁.mul₀ hWp₂ continuousOn_const continuousOn_const
  have hm := (locallyUniformly_constant (U := T) hcoef).mul₀ hWprod continuousOn_const
    (continuousOn_const.mul continuousOn_const)
  apply (hm.mul₀ hprofile (continuousOn_const.mul (continuousOn_const.mul continuousOn_const))
    hprofCont).congr_right ?_
  intro p _
  simpa only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, mul_one] using
    (huaPickrellBesselKernel_eq_dslope s p.1 p.2).symm

end ISDE
