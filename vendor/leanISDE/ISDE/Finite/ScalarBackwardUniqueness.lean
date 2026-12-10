import ISDE.Finite.ScalarGeneratorIntertwining
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Bounded classical backward solutions for the scalar generator (77).
This is the smooth-data uniqueness step in the argument for (103), on
the full real line where the affine coefficients are defined. -/

open Filter Set
open scoped ContDiff Topology

namespace ISDE.Finite

private theorem secondDerivative_nonpos_of_localMax {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiff ℝ 2 f) (hx : IsLocalMax f x) : iteratedDeriv 2 f x ≤ 0 := by
  by_contra! hp
  have hd : ∀ᶠ y in 𝓝 x, 0 < iteratedDeriv 2 f y :=
    ((ContDiff.continuous_iteratedDeriv 2 hf (by simp)).tendsto x).eventually (Ioi_mem_nhds hp)
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.mp (hx.and hd)
  let y := x + δ/2
  have hxy : x < y := by dsimp [y]; linarith
  have hball : Icc x y ⊆ Metric.ball x δ := by
    intro z hz
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
    have hzy : z ≤ y := hz.2
    dsimp [y] at hzy
    linarith
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  obtain ⟨c, hc, heqc⟩ := exists_deriv_eq_slope f hxy hf.continuous.continuousOn hfd.differentiableOn
  have hfy : f y ≤ f x := (hnear (hball ⟨hxy.le, le_rfl⟩)).1
  have hdc : deriv f c ≤ 0 := heqc ▸ div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfy)
    (sub_nonneg.mpr hxy.le)
  have hd' : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using ContDiff.differentiable_iteratedDeriv 1 hf (by simp)
  obtain ⟨a, ha, heqa⟩ := exists_deriv_eq_slope (deriv f) hc.1
    hd'.continuous.continuousOn hd'.differentiableOn
  have hdx : deriv f x = 0 := hx.deriv_eq_zero
  have hda : 0 < iteratedDeriv 2 f a :=
    (hnear (hball ⟨ha.1.le, (ha.2.trans hc.2).le⟩)).2
  rw [show iteratedDeriv 2 f = deriv (deriv f) by rw [iteratedDeriv_succ, iteratedDeriv_one], heqa, hdx,
    sub_zero] at hda
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hdc (sub_nonneg.mpr hc.1.le))) hda

private noncomputable def barrierRate (η : ℝ) (N : ℕ) : ℝ :=
  3 + 2 * |1 - η / 2 - (N : ℝ)|

private noncomputable def barrier (η : ℝ) (N : ℕ) (t x : ℝ) : ℝ :=
  Real.exp (barrierRate η N * t) * (1 + x^2)

private theorem barrierRate_pos (η : ℝ) (N : ℕ) : 0 < barrierRate η N := by
  unfold barrierRate
  positivity

private theorem barrier_pos (η : ℝ) (N : ℕ) (t x : ℝ) : 0 < barrier η N t x := by
  unfold barrier
  positivity

private theorem one_add_sq_le_barrier (η : ℝ) (N : ℕ) {t x : ℝ} (ht : 0 ≤ t) :
    1 + x^2 ≤ barrier η N t x := by
  apply le_mul_of_one_le_left (by positivity)
  exact Real.one_le_exp (mul_nonneg (barrierRate_pos η N).le ht)

private theorem contDiff_barrier (η : ℝ) (N : ℕ) (t : ℝ) : ContDiff ℝ 2 (barrier η N t) := by
  unfold barrier
  fun_prop

private theorem hasDerivAt_barrier (η : ℝ) (N : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => barrier η N s x) (barrierRate η N * barrier η N t x) t := by
  convert ((((hasDerivAt_id t).const_mul (barrierRate η N)).exp).mul_const (1+x^2)) using 1 <;>
    simp [barrier] <;> ring

private theorem scalarGenerator_barrier_lt (η : ℝ) (N : ℕ) (t x : ℝ) :
    scalarGenerator η N (barrier η N t) x < barrierRate η N * barrier η N t x := by
  let b := 1 - η / 2 - (N : ℝ)
  let C := Real.exp (barrierRate η N * t)
  have hC : 0 < C := Real.exp_pos _
  have hfirst : deriv (fun y : ℝ => 1 + y^2) = fun y => 2*y := by
    funext y
    simp [((hasDerivAt_pow 2 y).const_add (1 : ℝ)).deriv]
  have hsecond : iteratedDeriv 2 (fun y : ℝ => 1 + y^2) x = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfirst]
    simp [((hasDerivAt_id x).const_mul (2 : ℝ)).deriv]
  change x^2 / 2 * iteratedDeriv 2 (fun y : ℝ => C * (1 + y^2)) x +
    (b*x+1/2) * iteratedDeriv 1 (fun y : ℝ => C * (1+y^2)) x <
      (3 + 2*|b|) * (C * (1 + x^2))
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_one,
    hfirst, hsecond]
  have h : (1+2*b)*x^2+x < (3+2*|b|)*(1+x^2) := by
    nlinarith [abs_nonneg b, mul_nonneg (sub_nonneg.mpr (le_abs_self b)) (sq_nonneg x),
      sq_nonneg (x-1/2)]
  convert mul_lt_mul_of_pos_left h hC using 1 <;> ring

private theorem scalarGenerator_subScaled (η : ℝ) (N : ℕ) (f g : ℝ → ℝ) (c x : ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    scalarGenerator η N (fun y => f y - c*g y) x =
      scalarGenerator η N f x - c * scalarGenerator η N g x := by
  have hg' : ContDiff ℝ 2 (fun y => c*g y) := contDiff_const.mul hg
  unfold scalarGenerator
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg'.contDiffAt,
    iteratedDeriv_fun_sub (hf.contDiffAt.of_le (by simp : (1 : ℕ∞ω) ≤ 2))
      (hg'.contDiffAt.of_le (by simp : (1 : ℕ∞ω) ≤ 2)),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  ring

set_option maxHeartbeats 1000000 in
private theorem scalarBackward_nonpos_of_zero (η : ℝ) (N : ℕ) (u : ℝ → ℝ → ℝ) {T : ℝ}
    (hc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (hspace : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (u t))
    (htime : ∀ t ∈ Ioc 0 T, ∀ x, HasDerivAt (fun s => u s x) (scalarGenerator η N (u t) x) t)
    (hbound : ∃ M, ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ M)
    (hzero : ∀ x, u 0 x = 0) (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : u t x ≤ 0 := by
  by_contra! hpos
  obtain ⟨M, hM⟩ := hbound
  let ε := u t x / (2 * barrier η N t x)
  have hε : 0 < ε := div_pos hpos (mul_pos zero_lt_two (barrier_pos η N t x))
  let v := fun s y => u s y - ε * barrier η N s y
  have htarget : 0 < v t x := by
    have h : ε * barrier η N t x = u t x / 2 := by
      dsimp [ε]
      field_simp [(barrier_pos η N t x).ne']
    dsimp [v]
    linarith
  obtain ⟨R, hR⟩ := exists_gt (max (max |x| 1) (M / ε))
  have hRx : |x| < R := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hR)
  have hR1 : 1 < R := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hR)
  have hRM : M < ε * R := by
    have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hR)
    simpa [mul_comm] using h
  let D := Icc (0 : ℝ) T ×ˢ Icc (-R) R
  have htD : (t, x) ∈ D := ⟨ht, abs_le.mp hRx.le⟩
  have hvc : ContinuousOn (Function.uncurry v) D := by
    apply (hc.mono (fun _ hw => ⟨hw.1, mem_univ _⟩)).sub
    exact (show Continuous (fun p : ℝ × ℝ => ε * barrier η N p.1 p.2) by unfold barrier; fun_prop).continuousOn
  obtain ⟨⟨s,y⟩, ⟨hs,hy⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(t,x), htD⟩ hvc
  have hv : 0 < v s y := htarget.trans_le (hmax htD)
  have hs0 : 0 < s := by
    by_contra! h
    have hs' : s = 0 := le_antisymm h hs.1
    rw [hs'] at hv
    have he := mul_pos hε (barrier_pos η N 0 y)
    exact (not_lt_of_ge (by simpa [v, hzero] using he.le)) hv
  have hyR : y ∈ Ioo (-R) R := by
    have hsmall (he : y = -R ∨ y = R) : v s y < 0 := by
      have hsq : y^2 = R^2 := by rcases he with rfl | rfl <;> ring
      have hR' : R ≤ barrier η N s y := by
        apply le_trans _ (one_add_sq_le_barrier η N hs.1)
        rw [hsq]
        nlinarith [sq_nonneg (R-1)]
      exact sub_neg.mpr ((hM s hs y).trans_lt (hRM.trans_le (mul_le_mul_of_nonneg_left hR' hε.le)))
    exact ⟨lt_of_le_of_ne hy.1 (fun h => (not_lt_of_ge hv.le) (hsmall (Or.inl h.symm))),
      lt_of_le_of_ne hy.2 (fun h => (not_lt_of_ge hv.le) (hsmall (Or.inr h)))⟩
  have hymax' : IsMaxOn (v s) (Icc (-R) R) y := by
    intro z hz
    exact hmax (show (s,z) ∈ D from ⟨hs, hz⟩)
  have hymax : IsLocalMax (v s) y := hymax'.isLocalMax (Icc_mem_nhds hyR.1 hyR.2)
  have hvspace : ContDiff ℝ 2 (v s) := (hspace s ⟨hs0, hs.2⟩).sub (contDiff_const.mul (contDiff_barrier η N s))
  have hL : scalarGenerator η N (v s) y ≤ 0 := by
    rw [scalarGenerator, iteratedDeriv_one, hymax.deriv_eq_zero, mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (secondDerivative_nonpos_of_localMax hvspace hymax)
  have hvtime := (htime s ⟨hs0, hs.2⟩ y).sub ((hasDerivAt_barrier η N s y).const_mul ε)
  have hsmax : IsMaxOn (fun r => v r y) (Icc 0 T) s := by
    intro r hr
    exact hmax (show (r,y) ∈ D from ⟨hr, hy⟩)
  have htan : (0 : ℝ) - s ∈ posTangentConeAt (Icc 0 T) s := by
    apply sub_mem_posTangentConeAt_of_segment_subset
    rw [segment_symm, segment_eq_Icc hs.1]
    exact Icc_subset_Icc le_rfl hs.2
  have hdt := hsmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hvtime.hasFDerivAt.hasFDerivWithinAt htan
  have htimeNonneg : 0 ≤ scalarGenerator η N (u s) y - ε * (barrierRate η N * barrier η N s y) := by
    change ((0 : ℝ) - s) * (scalarGenerator η N (u s) y -
      ε * (barrierRate η N * barrier η N s y)) ≤ 0 at hdt
    exact nonneg_of_mul_nonpos_right hdt (sub_neg.mpr hs0)
  have hscalar := scalarGenerator_subScaled η N (u s) (barrier η N s) ε y
    (hspace s ⟨hs0, hs.2⟩) (contDiff_barrier η N s)
  have hstrict := mul_lt_mul_of_pos_left (scalarGenerator_barrier_lt η N s y) hε
  change scalarGenerator η N (v s) y = _ at hscalar
  linarith

/-- A bounded classical solution on the whole real line of the backward equation
for (77) is determined by its initial function. The affine diffusion is defined on
this line. The statement concerns smooth test data and includes the degenerate
coefficient at `x = 0`. -/
theorem scalarBackward_unique_bounded (η : ℝ) (N : ℕ) (u v : ℝ → ℝ → ℝ) {T : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (hus : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (u t)) (hvs : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (v t))
    (hut : ∀ t ∈ Ioc 0 T, ∀ x, HasDerivAt (fun s => u s x) (scalarGenerator η N (u t) x) t)
    (hvt : ∀ t ∈ Ioc 0 T, ∀ x, HasDerivAt (fun s => v s x) (scalarGenerator η N (v t) x) t)
    (hb : ∃ M, ∀ t ∈ Icc 0 T, ∀ x, |u t x - v t x| ≤ M) (hstart : ∀ x, u 0 x = v 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x = v t x := by
  have hle (f g : ℝ → ℝ → ℝ)
      (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set ℝ)))
      (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ (univ : Set ℝ)))
      (hfs : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (f t)) (hgs : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (g t))
      (hft : ∀ t ∈ Ioc 0 T, ∀ x, HasDerivAt (fun s => f s x) (scalarGenerator η N (f t) x) t)
      (hgt : ∀ t ∈ Ioc 0 T, ∀ x, HasDerivAt (fun s => g s x) (scalarGenerator η N (g t) x) t)
      (hb' : ∃ M, ∀ t ∈ Icc 0 T, ∀ x, f t x - g t x ≤ M) (hstart' : ∀ x, f 0 x = g 0 x) :
      ∀ t ∈ Icc 0 T, ∀ x, f t x ≤ g t x := by
    intro t ht x
    apply sub_nonpos.mp
    apply scalarBackward_nonpos_of_zero η N (fun s y => f s y - g s y) (hf.sub hg)
      (fun s hs => (hfs s hs).sub (hgs s hs)) _ hb' (fun y => sub_eq_zero.mpr (hstart' y)) t ht x
    intro s hs y
    have he := scalarGenerator_subScaled η N (f s) (g s) 1 y (hfs s hs) (hgs s hs)
    simp only [one_mul] at he
    exact he ▸ (hft s hs y).sub (hgt s hs y)
  obtain ⟨M, hM⟩ := hb
  intro t ht x
  exact le_antisymm
    (hle u v hu hv hus hvs hut hvt ⟨M, fun s hs y => (le_abs_self _).trans (hM s hs y)⟩ hstart t ht x)
    (hle v u hv hu hvs hus hvt hut ⟨M, fun s hs y => by linarith [(abs_le.mp (hM s hs y)).1]⟩
      (fun y => (hstart y).symm) t ht x)

end ISDE.Finite
