module

public import HuaPickrell.LampertiBarrier
public import LaguerreEvolution.Internal.CompactVectorCutoff
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! A radial logarithm and log Vandermonde give a common exit test on the open chamber. -/

@[expose] public section

open Filter Set
open scoped BigOperators NNReal Topology

namespace HuaPickrell

variable {n : ℕ}

/-- The squared Euclidean radius in additive coordinates. -/
def additiveRadiusSq (z : Fin n → ℝ) : ℝ := ∑ i, z i ^ 2

theorem additiveRadiusSq_nonneg (z : Fin n → ℝ) : 0 ≤ additiveRadiusSq z :=
  Finset.sum_nonneg fun i _ => sq_nonneg (z i)

theorem additiveRadiusSq_contDiff : ContDiff ℝ 2 (additiveRadiusSq : (Fin n → ℝ) → ℝ) := by
  unfold additiveRadiusSq
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).pow 2

theorem abs_coord_le_one_add_radius (z : Fin n → ℝ) (i : Fin n) :
    |z i| ≤ 1 + additiveRadiusSq z := by
  have h := Finset.single_le_sum (f := fun i => z i ^ 2) (fun i _ => sq_nonneg (z i))
    (Finset.mem_univ i)
  change z i ^ 2 ≤ additiveRadiusSq z at h
  nlinarith only [h, sq_abs (z i), sq_nonneg (|z i| - 1 / 2)]

abbrev gapPairs (n : ℕ) : Finset (Σ _ : Fin n, Fin n) :=
  Finset.univ.sigma fun i => Finset.univ.filter (i < ·)

private theorem mem_gapPairs (p : Σ _ : Fin n, Fin n) :
    p ∈ gapPairs n ↔ p.1 < p.2 := by
  simp [gapPairs]

private theorem vandermonde_eq_prod_gapPairs (z : Fin n → ℝ) :
    vandermonde z = ∏ p ∈ gapPairs n, (z p.2 - z p.1) := by
  simp only [gapPairs, Finset.prod_sigma, vandermonde]

private theorem vandermonde_contDiff : ContDiff ℝ 2 (vandermonde : (Fin n → ℝ) → ℝ) := by
  unfold vandermonde
  exact contDiff_prod fun i _ => contDiff_prod fun j _ =>
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) j).sub
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

/-- Logarithmic radial growth compensates the upper growth of log Vandermonde. -/
noncomputable def additiveExitBarrier (z : Fin n → ℝ) : ℝ :=
  ((gapPairs n).card + 1 : ℝ) * Real.log (1 + additiveRadiusSq z) -
    Real.log (vandermonde z) + ((gapPairs n).card : ℝ) * Real.log 2

private theorem additiveExitBarrier_eq_sum (z : Fin n → ℝ) (hz : StrictMono z) :
    additiveExitBarrier z = Real.log (1 + additiveRadiusSq z) +
      ∑ p ∈ gapPairs n, (Real.log 2 + Real.log (1 + additiveRadiusSq z) -
        Real.log (z p.2 - z p.1)) := by
  have hv (p : Σ _ : Fin n, Fin n) (hp : p ∈ gapPairs n) : z p.2 - z p.1 ≠ 0 :=
    (sub_pos.mpr (hz ((mem_gapPairs p).mp hp))).ne'
  rw [additiveExitBarrier, vandermonde_eq_prod_gapPairs, Real.log_prod hv]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem logGapBound (z : Fin n → ℝ) {i j : Fin n}
    (h : 0 < z j - z i) : Real.log (z j - z i) ≤ Real.log 2 + Real.log (1 + additiveRadiusSq z) := by
  have hS := additiveRadiusSq_nonneg z
  have hd : z j - z i ≤ 2 * (1 + additiveRadiusSq z) := by
    linarith only [abs_coord_le_one_add_radius z i, abs_coord_le_one_add_radius z j,
      le_abs_self (z j), neg_le_abs (z i)]
  have hl := Real.log_le_log h hd
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : 1 + additiveRadiusSq z ≠ 0)] at hl
  exact hl

theorem log_one_add_radius_le_additiveExitBarrier (z : Fin n → ℝ) (hz : StrictMono z) :
    Real.log (1 + additiveRadiusSq z) ≤ additiveExitBarrier z := by
  rw [additiveExitBarrier_eq_sum z hz]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun p hp => ?_)
  exact sub_nonneg.mpr (logGapBound z (sub_pos.mpr (hz ((mem_gapPairs p).mp hp))))

theorem additiveExitBarrier_nonneg (z : Fin n → ℝ) (hz : StrictMono z) :
    0 ≤ additiveExitBarrier z :=
  (Real.log_nonneg (by linarith only [additiveRadiusSq_nonneg z])).trans
    (log_one_add_radius_le_additiveExitBarrier z hz)

theorem neg_log_gap_le_additiveExitBarrier (z : Fin n → ℝ) (hz : StrictMono z)
    {i j : Fin n} (hij : i < j) : -Real.log (z j - z i) ≤ additiveExitBarrier z := by
  have hS : 0 ≤ Real.log (1 + additiveRadiusSq z) := by
    exact Real.log_nonneg (by linarith only [additiveRadiusSq_nonneg z])
  have hp : (⟨i, j⟩ : Σ _ : Fin n, Fin n) ∈ gapPairs n := (mem_gapPairs _).mpr hij
  have hsum := Finset.single_le_sum
    (f := fun p : Σ _ : Fin n, Fin n => Real.log 2 + Real.log (1 + additiveRadiusSq z) -
      Real.log (z p.2 - z p.1))
    (fun p hp => sub_nonneg.mpr (logGapBound z (sub_pos.mpr (hz ((mem_gapPairs p).mp hp))))) hp
  rw [additiveExitBarrier_eq_sum z hz]
  change Real.log 2 + Real.log (1 + additiveRadiusSq z) - Real.log (z j - z i) ≤ _ at hsum
  linarith only [hS, Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num), hsum]

private noncomputable def positiveLogArg (δ v : ℝ) : ℝ :=
  δ + Real.smoothTransition ((v - δ) / δ) * (v - δ)

private theorem positiveLogArg_pos {δ : ℝ} (hδ : 0 < δ) (v : ℝ) :
    0 < positiveLogArg δ v := by
  unfold positiveLogArg
  rcases le_or_gt v δ with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le),
      zero_mul, add_zero]
    exact hδ
  · exact add_pos_of_pos_of_nonneg hδ
      (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr h.le))

private theorem positiveLogArg_eq {δ v : ℝ} (hδ : 0 < δ) (hv : 2 * δ ≤ v) :
    positiveLogArg δ v = v := by
  unfold positiveLogArg
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith only [hv])), one_mul]
  ring

private theorem positiveLogArg_contDiff (δ : ℝ) : ContDiff ℝ 2 (positiveLogArg δ) := by
  have h : ContDiff ℝ 2 (fun v : ℝ => v - δ) := contDiff_id.sub contDiff_const
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp (h.div_const δ)).mul h)

private noncomputable def smoothExitBarrier (δ : ℝ) (z : Fin n → ℝ) : ℝ :=
  ((gapPairs n).card + 1 : ℝ) * Real.log (1 + additiveRadiusSq z) -
    Real.log (positiveLogArg δ (vandermonde z)) + ((gapPairs n).card : ℝ) * Real.log 2

private theorem smoothExitBarrier_contDiff {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (smoothExitBarrier δ : (Fin n → ℝ) → ℝ) := by
  have hR : ContDiff ℝ 2 (fun z : Fin n → ℝ => Real.log (1 + additiveRadiusSq z)) :=
    (contDiff_const.add additiveRadiusSq_contDiff).log (fun z => by
      linarith only [additiveRadiusSq_nonneg z])
  have hV : ContDiff ℝ 2 (fun z : Fin n → ℝ => Real.log (positiveLogArg δ (vandermonde z))) :=
    ((positiveLogArg_contDiff δ).comp vandermonde_contDiff).log (fun z =>
      (positiveLogArg_pos hδ (vandermonde z)).ne')
  exact ((contDiff_const.mul hR).sub hV).add contDiff_const

private theorem smoothExitBarrier_germ {δ : ℝ} (hδ : 0 < δ) {z : Fin n → ℝ}
    (hz : 2 * δ < vandermonde z) : smoothExitBarrier δ =ᶠ[𝓝 z] additiveExitBarrier := by
  filter_upwards [vandermonde_contDiff.continuous.continuousAt.eventually (lt_mem_nhds hz)] with y hy
  simp only [smoothExitBarrier, additiveExitBarrier, positiveLogArg_eq hδ hy.le]

/-- A global compactly supported C² representative of the barrier on each separated bounded region.
Equality holds on a neighborhood at the contact points, so both jets are preserved. -/
theorem exists_compact_additiveExitBarrier (ε R : ℝ) (hε : 0 < ε) (hR : 0 ≤ R) :
    ∃ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      ∀ z, additiveRadiusSq z ≤ R → (∀ i j : Fin n, i < j → ε ≤ z j - z i) →
        f =ᶠ[𝓝 z] additiveExitBarrier := by
  classical
  let δ : ℝ := ε ^ (gapPairs n).card / 3
  have hpow : 0 < ε ^ (gapPairs n).card := pow_pos hε _
  have hδ : 0 < δ := by positivity
  let bump : ContDiffBump (0 : Fin n → ℝ) :=
    ⟨R + 2, R + 3, by linarith, by linarith⟩
  let f := fun z => bump z * smoothExitBarrier δ z
  refine ⟨f, bump.contDiff.mul (smoothExitBarrier_contDiff hδ), bump.hasCompactSupport.mul_right, ?_⟩
  intro z hz hgap
  have hv : ε ^ (gapPairs n).card ≤ vandermonde z := by
    rw [vandermonde_eq_prod_gapPairs, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hε.le) (fun p hp => hgap _ _ ((mem_gapPairs p).mp hp))
  have hv' : 2 * δ < vandermonde z := by dsimp only [δ]; linarith only [hpow, hv]
  have hb : z ∈ Metric.ball (0 : Fin n → ℝ) bump.rIn := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖z‖ < R + 2
    have hn : ‖z‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by linarith : (0 : ℝ) ≤ R + 1)).mpr
      fun i => by rw [Real.norm_eq_abs]; linarith only [abs_coord_le_one_add_radius z i, hz]
    linarith only [hn]
  filter_upwards [bump.eventuallyEq_one_of_mem_ball hb, smoothExitBarrier_germ hδ hv'] with y hy hB
  change (bump y : ℝ) = 1 at hy
  change bump y * smoothExitBarrier δ y = additiveExitBarrier y
  rw [hy, one_mul, hB]

private theorem radius_update_hasDerivAt (z : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun u => additiveRadiusSq (Function.update z i u)) (2 * t) t := by
  have he (u : ℝ) : additiveRadiusSq (Function.update z i u) =
      u ^ 2 + ∑ j ∈ Finset.univ \ {i}, z j ^ 2 := by
    unfold additiveRadiusSq
    have h : (fun j => Function.update z i u j ^ 2) =
        Function.update (fun j => z j ^ 2) i (u ^ 2) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [h, Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [funext he]
  convert (hasDerivAt_pow 2 t).add_const _ using 1
  ring

private theorem logRadius_line_jets (z : Fin n → ℝ) (i : Fin n) :
    let f := fun u => Real.log (1 + additiveRadiusSq (Function.update z i u))
    let U := 1 + additiveRadiusSq z
    deriv f (z i) = 2 * z i / U ∧
      deriv (deriv f) (z i) = 2 / U - (2 * z i / U) ^ 2 := by
  let U := fun u => 1 + additiveRadiusSq (Function.update z i u)
  have hU (u : ℝ) : 0 < U u := by
    dsimp only [U]
    linarith only [additiveRadiusSq_nonneg (Function.update z i u)]
  have hd (u : ℝ) : HasDerivAt U (2 * u) u := (radius_update_hasDerivAt z i u).const_add 1
  have e : deriv (fun u => Real.log (U u)) = fun u => 2 * u / U u :=
    funext fun u => ((hd u).log (hU u).ne').deriv
  change deriv (fun u => Real.log (U u)) (z i) = _ ∧
    deriv (deriv (fun u => Real.log (U u))) (z i) = _
  have hU0 : U (z i) = 1 + additiveRadiusSq z := by simp only [U, Function.update_eq_self]
  rw [e]
  constructor
  · change 2 * z i / U (z i) = _
    rw [hU0]
  · have hq := (((hasDerivAt_id' (z i)).const_mul 2).div (hd (z i)) (hU (z i)).ne').deriv
    simp only [mul_one] at hq
    change deriv (fun u => 2 * u / U u) (z i) =
      (2 * U (z i) - (2 * z i) * (2 * z i)) / U (z i) ^ 2 at hq
    rw [hq, hU0]
    have hp : 1 + additiveRadiusSq z ≠ 0 := hU0 ▸ (hU (z i)).ne'
    field_simp [hp]

private theorem logRadius_generator_le (s : ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Chamber n, Strict x →
      (∑ i, let f := fun u => Real.log (1 + additiveRadiusSq (Function.update x.val i u))
        deriv (deriv f) (x.val i) + additiveParticleDrift s i x * deriv f (x.val i)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := additive_radialDrift_le s n
  refine ⟨C, hC, fun x hx => ?_⟩
  let U := 1 + additiveRadiusSq x.val
  have hU : 0 < U := by dsimp only [U]; linarith only [additiveRadiusSq_nonneg x.val]
  have hrow (i : Fin n) :
      (let f := fun u => Real.log (1 + additiveRadiusSq (Function.update x.val i u));
        deriv (deriv f) (x.val i) + additiveParticleDrift s i x * deriv f (x.val i)) =
        (2 + 2 * (x.val i * additiveParticleDrift s i x)) / U - (2 * x.val i / U) ^ 2 := by
    dsimp only
    rw [(logRadius_line_jets x.val i).1, (logRadius_line_jets x.val i).2]
    change 2 / U - (2 * x.val i / U) ^ 2 + _ = _
    ring
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm (n : ℝ) 2]
  have hb := (div_le_iff₀ hU).mpr (hbound x hx)
  exact sub_le_iff_le_add.mpr (hb.trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

open LaguerreGeneral.Internal

private theorem vectorPartial_line (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) (i : Fin n)
    (u : ℝ) (hf : DifferentiableAt ℝ f (Function.update z i u)) :
    vectorPartial f i (Function.update z i u) =
      deriv (fun t => f (Function.update z i t)) u :=
  (hf.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_update z i u)).deriv.symm

private theorem vectorSecondPartial_line (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (z : Fin n → ℝ) (i : Fin n) :
    vectorSecondPartial f i i z = deriv (deriv (fun u => f (Function.update z i u))) (z i) := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have he : deriv (fun u => f (Function.update z i u)) =
      fun u => vectorPartial f i (Function.update z i u) :=
    funext fun u => (vectorPartial_line f z i u (hdf _)).symm
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hp : Differentiable ℝ (vectorPartial f i) :=
    ((hd.clm_apply contDiff_const).differentiable (by norm_num))
  have h := ((hd.differentiable (by norm_num) z).hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single i (1 : ℝ)) z)).fderiv
  rw [he, ← vectorPartial_line (vectorPartial f i) z i (z i) (hp _), Function.update_eq_self]
  change _ = (fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) z) (Pi.single i 1)
  rw [h]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, ContinuousLinearMap.flip_apply, zero_add,
    vectorSecondPartial]

private theorem line_combination (c b t : ℝ) {r v : ℝ → ℝ}
    (hr : ContDiffAt ℝ 2 r t) (hv : ContDiffAt ℝ 2 v t) :
    let f := fun u => c * r u - v u + b
    deriv f t = c * deriv r t - deriv v t ∧
      deriv (deriv f) t = c * deriv (deriv r) t - deriv (deriv v) t := by
  let f := fun u => c * r u - v u + b
  have he : deriv f =ᶠ[𝓝 t] fun u => c * deriv r u - deriv v u := by
    filter_upwards [hr.eventually (by norm_num), hv.eventually (by norm_num)] with u hu h'u
    exact ((((hu.differentiableAt (by norm_num)).hasDerivAt.const_mul c).sub
      (h'u.differentiableAt (by norm_num)).hasDerivAt).add_const b).deriv
  have hrd : ContDiffAt ℝ 1 (deriv r) t := hr.derivWithin (by norm_num)
  have hvd : ContDiffAt ℝ 1 (deriv v) t := hv.derivWithin (by norm_num)
  exact ⟨he.self_of_nhds, he.deriv_eq.trans
    ((hrd.differentiableAt_one.hasDerivAt.const_mul c).sub hvd.differentiableAt_one.hasDerivAt).deriv⟩

/-- The barrier has a constant upper drift bound independent of the gap and radial cutoffs. -/
theorem additiveExitBarrier_generator_le (s : ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Chamber n), Strict x → ∀ (f : (Fin n → ℝ) → ℝ),
      ContDiff ℝ 2 f → f =ᶠ[𝓝 x.val] additiveExitBarrier →
      (∑ i, (vectorSecondPartial f i i x.val +
        additiveParticleDrift s i x * vectorPartial f i x.val)) ≤ C := by
  obtain ⟨A, hA, hRad⟩ := logRadius_generator_le s n
  obtain ⟨B, hB, hLog⟩ := additiveGenerator_log_vandermonde_lower s n
  let m : ℝ := (gapPairs n).card + 1
  have hm : 0 ≤ m := by positivity
  refine ⟨m * A + B, by positivity, fun x hx f hf he => ?_⟩
  let r (i : Fin n) := fun u => Real.log (1 + additiveRadiusSq (Function.update x.val i u))
  let v (i : Fin n) := fun u => Real.log (vandermonde (Function.update x.val i u))
  have hrow (i : Fin n) :
      vectorSecondPartial f i i x.val + additiveParticleDrift s i x * vectorPartial f i x.val =
        m * (deriv (deriv (r i)) (x.val i) + additiveParticleDrift s i x * deriv (r i) (x.val i)) -
          (deriv (deriv (v i)) (x.val i) + additiveParticleDrift s i x * deriv (v i) (x.val i)) := by
    let a := fun u : ℝ => Function.update x.val i u
    have ha : ContDiff ℝ 2 a := by
      apply contDiff_pi.mpr
      intro j
      by_cases h : j = i
      · subst j
        simp only [a, Function.update_self]
        exact contDiff_id
      · simpa only [a, Function.update_of_ne h] using (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => x.val j))
    have ha0 : a (x.val i) = x.val := Function.update_eq_self i x.val
    have hr : ContDiff ℝ 2 (r i) :=
      (contDiff_const.add (additiveRadiusSq_contDiff.comp ha)).log fun u => by
        change 1 + additiveRadiusSq (a u) ≠ 0
        linarith only [additiveRadiusSq_nonneg (a u)]
    have hv : ContDiffAt ℝ 2 (v i) (x.val i) :=
      (vandermonde_contDiff.comp ha).contDiffAt.log (by
        change vandermonde (a (x.val i)) ≠ 0
        rw [ha0]
        exact (vandermonde_pos_of_strictMono hx).ne')
    have ht : Tendsto a (𝓝 (x.val i)) (𝓝 x.val) := by
      simpa only [ha0] using (ha.continuous.continuousAt : ContinuousAt a (x.val i)).tendsto
    have hLine : (fun u => f (a u)) =ᶠ[𝓝 (x.val i)] (fun u => additiveExitBarrier (a u)) :=
      he.comp_tendsto ht
    change (fun u => f (a u)) =ᶠ[𝓝 (x.val i)]
      (fun u => m * r i u - v i u + ((gapPairs n).card : ℝ) * Real.log 2) at hLine
    have hjets := line_combination m (((gapPairs n).card : ℝ) * Real.log 2) (x.val i) hr.contDiffAt hv
    have hfirst := vectorPartial_line f x.val i (x.val i) ((hf.differentiable (by norm_num)) _)
    rw [Function.update_eq_self] at hfirst
    rw [hfirst, vectorSecondPartial_line f hf, hLine.deriv_eq, hLine.deriv.deriv_eq, hjets.1, hjets.2]
    ring
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hR := mul_le_mul_of_nonneg_left (hRad x hx) hm
  have hL := hLog x hx
  linarith only [hR, hL]

end HuaPickrell
