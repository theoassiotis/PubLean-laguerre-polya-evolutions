import ISDE.Characteristic.CrossGapBarrier
import ISDE.Characteristic.CrossGapSums
import ISDE.Finite.ParticleStrictBarrier
import Mathlib.Tactic.LinearCombination

/-! The exact finite generator and its upper bound for the characteristic
cross-gap Lyapunov function in §4.1 of arXiv:2408.00717v2. -/

open Filter Function Finset Set Topology
open scoped ContDiff Topology

namespace ISDE

variable {N : ℕ}

/-- The two logarithms in the relative-gap barrier for one pair. -/
noncomputable def crossGapPair (i j : Fin N) (x : Fin N → ℝ) : ℝ :=
  Real.log (x i) - Real.log (x i - x j)

/-- Ambient representative of the cross-gap barrier on the strict positive chamber. -/
noncomputable def crossGapBarrierAmbient (cut : Fin N) (x : Fin N → ℝ) : ℝ :=
  ∑ i ∈ Finset.Iio cut, ∑ j ∈ Finset.Ici cut, crossGapPair i j x

theorem crossGapBarrierAmbient_eq_crossGapBarrier (cut : Fin N) (x : WFin N)
    (hx : StrictAnti x.val) : crossGapBarrierAmbient cut x.val = crossGapBarrier cut x := by
  have h (i : Fin N) (hi : i ∈ Finset.Iio cut) (j : Fin N) (hj : j ∈ Finset.Ici cut) :
      0 < x.val i - x.val j := sub_pos.mpr (hx ((mem_Iio.mp hi).trans_le (mem_Ici.mp hj)))
  have hhead (i : Fin N) (hi : i ∈ Finset.Iio cut) : 0 < x.val i :=
    (x.property.2 cut).trans_lt (hx (mem_Iio.mp hi))
  have hratio (i : Fin N) (hi : i ∈ Finset.Iio cut) (j : Fin N) :
      1 - x.val j / x.val i = (x.val i - x.val j) / x.val i := by
    rw [sub_div, div_self (hhead i hi).ne']
  have hfactor (i : Fin N) (hi : i ∈ Finset.Iio cut) (j : Fin N) (hj : j ∈ Finset.Ici cut) :
      0 < 1 - x.val j / x.val i := by
    rw [hratio i hi]
    exact div_pos (h i hi j hj) (hhead i hi)
  unfold crossGapBarrierAmbient crossGapBarrier crossGapProduct
  rw [Real.log_prod (fun i hi => (prod_pos fun j hj => hfactor i hi j hj).ne'),
    ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Real.log_prod (fun j hj => (hfactor i hi j hj).ne'), ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  rw [crossGapPair, hratio i hi, Real.log_div (h i hi j hj).ne' (hhead i hi).ne']
  ring

private theorem contDiffAt_crossGapPair {x : Fin N → ℝ} {i j : Fin N}
    (hi : x i ≠ 0) (hgap : x i - x j ≠ 0) : ContDiffAt ℝ ∞ (crossGapPair i j) x := by
  have hc (k : Fin N) : ContDiffAt ℝ ∞ (fun y : Fin N → ℝ => y k) x :=
    (contDiff_apply ℝ (fun _ : Fin N => ℝ) k).contDiffAt
  exact ((hc i).log hi).sub (((hc i).sub (hc j)).log hgap)

theorem contDiffAt_crossGapBarrierAmbient (cut : Fin N) {x : Fin N → ℝ}
    (hx : x ∈ Finite.strictPositiveFiniteChamber N) :
    ContDiffAt ℝ ∞ (crossGapBarrierAmbient cut) x := by
  unfold crossGapBarrierAmbient
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact contDiffAt_crossGapPair (hx.2 i).ne'
    (sub_pos.mpr (hx.1 ((mem_Iio.mp hi).trans_le (mem_Ici.mp hj)))).ne'

/-- Scaling the positive row by a common factor preserves the logarithm
of the relative product. -/
theorem crossGapBarrierAmbient_smul (cut : Fin N) {x : Fin N → ℝ}
    (hx : x ∈ Finite.strictPositiveFiniteChamber N) {r : ℝ} (hr : 0 < r) :
    crossGapBarrierAmbient cut (r • x) = crossGapBarrierAmbient cut x := by
  unfold crossGapBarrierAmbient
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have h := sub_pos.mpr (hx.1 ((mem_Iio.mp hi).trans_le (mem_Ici.mp hj)))
  simp only [crossGapPair, Pi.smul_apply, smul_eq_mul]
  rw [← mul_sub, Real.log_mul hr.ne' (hx.2 i).ne', Real.log_mul hr.ne' h.ne']
  ring

namespace Finite

open Approximation

private theorem deriv_crossGapPair_upper (b y : ℝ) (hy : y ≠ 0) (hg : y - b ≠ 0) :
    deriv (fun u => Real.log u - Real.log (u - b)) y = y⁻¹ - (y-b)⁻¹ := by
  have h := ((Real.hasDerivAt_log hy).sub (((hasDerivAt_id y).sub_const b).log hg)).deriv
  change deriv (fun u => Real.log u - Real.log (u - b)) y = y⁻¹ - 1 / (y - b) at h
  simpa only [one_div] using h

private theorem second_crossGapPair_upper (b y : ℝ) (hy : y ≠ 0) (hg : y - b ≠ 0) :
    iteratedDeriv 2 (fun u => Real.log u - Real.log (u - b)) y =
      1 / (y - b)^2 - 1 / y^2 := by
  have h : deriv (fun u => Real.log u - Real.log (u - b)) =ᶠ[𝓝 y]
      (fun u => u⁻¹ - (u-b)⁻¹) := by
    have hh : ∀ᶠ u in 𝓝 y, u - b ≠ 0 :=
      ((continuous_id.sub continuous_const).tendsto y).eventually (eventually_ne_nhds hg)
    filter_upwards [eventually_ne_nhds hy,hh] with u hu hu'
    exact deriv_crossGapPair_upper b u hu hu'
  rw [iteratedDeriv_succ, iteratedDeriv_one, h.deriv_eq]
  have h' := ((hasDerivAt_inv hy).sub (((hasDerivAt_id y).sub_const b).inv hg)).deriv
  change deriv (fun u => u⁻¹ - (u-b)⁻¹) y = -(y^2)⁻¹ - (-1 / (y-b)^2) at h'
  rw [h']
  ring

private theorem deriv_crossGapPair_lower (a y : ℝ) (hg : a - y ≠ 0) :
    deriv (fun u => Real.log a - Real.log (a - u)) y = (a-y)⁻¹ := by
  have h := ((((hasDerivAt_id y).const_sub a).log hg).const_sub (Real.log a)).deriv
  change deriv (fun u => Real.log a - Real.log (a - u)) y = -(-1 / (a-y)) at h
  simpa only [neg_div, neg_neg, one_div] using h

private theorem second_crossGapPair_lower (a y : ℝ) (hg : a - y ≠ 0) :
    iteratedDeriv 2 (fun u => Real.log a - Real.log (a - u)) y = 1 / (a-y)^2 := by
  have h : deriv (fun u => Real.log a - Real.log (a - u)) =ᶠ[𝓝 y]
      (fun u => (a-u)⁻¹) := by
    have hh : ∀ᶠ u in 𝓝 y, a - u ≠ 0 :=
      ((continuous_const.sub continuous_id).tendsto y).eventually (eventually_ne_nhds hg)
    exact hh.mono fun u hu => deriv_crossGapPair_lower a u hu
  rw [iteratedDeriv_succ, iteratedDeriv_one, h.deriv_eq]
  have h' := (((hasDerivAt_id y).const_sub a).inv hg).deriv
  change deriv (fun u => (a-u)⁻¹) y = -(-1) / (a-y)^2 at h'
  rw [h']
  ring

private theorem unscaledInteractingGenerator_crossGapPair_expanded (η : ℝ)
    (x : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) (hi : x i ≠ 0) (hg : x i - x j ≠ 0) :
    unscaledInteractingGenerator η (crossGapPair i j) x =
      (x i)^2 / 2 * (1 / (x i - x j)^2 - 1 / (x i)^2) +
        unscaledInteractingDrift η x i * ((x i)⁻¹ - (x i - x j)⁻¹) +
        ((x j)^2 / 2 * (1 / (x i - x j)^2) +
          unscaledInteractingDrift η x j * (x i - x j)⁻¹) := by
  unfold unscaledInteractingGenerator
  let A (k : Fin N) := ((x k)^2 / 2) *
      iteratedDeriv 2 (fun y => crossGapPair i j (Function.update x k y)) (x k) +
      unscaledInteractingDrift η x k * deriv (fun y => crossGapPair i j (Function.update x k y)) (x k)
  change (∑ k, A k) = _
  rw [← sum_erase_add _ _ (mem_univ j),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨hij,mem_univ _⟩)]
  have hzero : (∑ k ∈ (univ.erase j).erase i, A k) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hki : k ≠ i := (mem_erase.mp hk).1
    have hkj : k ≠ j := (mem_erase.mp (mem_erase.mp hk).2).1
    norm_num [A,crossGapPair,Function.update_of_ne hki.symm,Function.update_of_ne hkj.symm,
      iteratedDeriv_const]
  rw [hzero,zero_add]
  have hI : (fun y => crossGapPair i j (Function.update x i y)) =
      fun y => Real.log y - Real.log (y - x j) := by
    funext y
    simp [crossGapPair,Function.update_of_ne hij.symm]
  have hJ : (fun y => crossGapPair i j (Function.update x j y)) =
      fun y => Real.log (x i) - Real.log (x i - y) := by
    funext y
    simp [crossGapPair,Function.update_of_ne hij]
  simp only [A,hI,hJ,deriv_crossGapPair_upper _ _ hi hg,second_crossGapPair_upper _ _ hi hg,
    deriv_crossGapPair_lower _ _ hg,second_crossGapPair_lower _ _ hg]

private theorem interaction_eq_fraction_at (x : Fin N → ℝ) (i j : Fin N) :
    interaction x i j = x i * x j / (x i - x j) := by
  by_cases h : j = i
  · simp [interaction,h]
  · simp [interaction,h]

/-- The drift from one logarithmic cross-gap term. In the final sum the
indices equal to i or j give zero. -/
theorem unscaledInteractingGenerator_crossGapPair (η : ℝ)
    {x : Fin N → ℝ} (hx : x ∈ strictPositiveFiniteChamber N) {i j : Fin N} (hij : i < j) :
    unscaledInteractingGenerator η (crossGapPair i j) x =
      1 / (2 * x i) - (x j)^2 / (x i - x j)^2 + ∑ l, crossGapTriple x i j l := by
  let d := x i - x j
  let p := (x i)⁻¹ - d⁻¹
  let q := d⁻¹
  have hi := (hx.2 i).ne'
  have hd : x i - x j ≠ 0 := (sub_pos.mpr (hx.1 hij)).ne'
  have hd' : x j - x i ≠ 0 := (sub_neg.mpr (hx.1 hij)).ne
  have hterm (l : Fin N) : interaction x i l * p + interaction x j l * q =
      crossGapTriple x i j l - (if l = i then x i * x j / d^2 else 0) -
        (if l = j then (x j)^2 / d^2 else 0) := by
    rw [interaction_eq_fraction_at,interaction_eq_fraction_at]
    by_cases hlI : l = i
    · subst l
      simp only [crossGapTriple,d,p,q,hij.ne,sub_self,div_zero,zero_mul,
        ite_true,ite_false,sub_zero]
      field_simp [hi,hd,hd']
      ring
    by_cases hlJ : l = j
    · subst l
      simp only [crossGapTriple,d,p,q,hij.ne',sub_self,div_zero,zero_mul,mul_zero,
        ite_true,ite_false]
      field_simp [hi,hd,hd']
      ring
    have hil : x i - x l ≠ 0 := sub_ne_zero.mpr (fun h => hlI (hx.1.injective h).symm)
    have hjl : x j - x l ≠ 0 := sub_ne_zero.mpr (fun h => hlJ (hx.1.injective h).symm)
    simp only [crossGapTriple,d,p,q,hlI,hlJ,ite_false,sub_zero]
    field_simp [hi,hd,hil,hjl]
    ring
  have hsum : (∑ l, interaction x i l) * p + (∑ l, interaction x j l) * q =
      (∑ l, crossGapTriple x i j l) - x i * x j / d^2 - (x j)^2 / d^2 := by
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib, hterm, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hregular : (x i)^2 / 2 * (1 / d^2 - 1 / (x i)^2) + (-(η/2) * x i + 1/2) * p +
      ((x j)^2 / 2 * (1 / d^2) + (-(η/2) * x j + 1/2) * q) =
      1 / (2 * x i) + x i * x j / d^2 := by
    dsimp [p,q,d]
    field_simp [hi,hd]
    ring
  rw [unscaledInteractingGenerator_crossGapPair_expanded η x hij.ne hi hd]
  change (x i)^2 / 2 * (1 / d^2 - 1 / (x i)^2) + unscaledInteractingDrift η x i * p +
    ((x j)^2 / 2 * (1 / d^2) + unscaledInteractingDrift η x j * q) =
    1 / (2 * x i) - (x j)^2 / d^2 + ∑ l, crossGapTriple x i j l
  unfold unscaledInteractingDrift
  linear_combination hsum + hregular

private theorem unscaledInteractingGenerator_sum_at (η : ℝ) {ι : Type*}
    {x : Fin N → ℝ} (s : Finset ι) (f : ι → (Fin N → ℝ) → ℝ)
    (h : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    unscaledInteractingGenerator η (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, unscaledInteractingGenerator η (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [unscaledInteractingGenerator,iteratedDeriv_const]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) x := fun j hj => h j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    rw [unscaledInteractingGenerator_add_at η (h i (mem_insert_self i s))
      (ContDiffAt.sum hs), ih hs]

/-- The exact finite generator of the full cross-cut barrier, with the
unscaled immigration rate one half from (79). -/
theorem unscaledInteractingGenerator_crossGapBarrierAmbient_eq (η : ℝ) (cut : Fin N)
    {x : Fin N → ℝ} (hx : x ∈ strictPositiveFiniteChamber N) :
    unscaledInteractingGenerator η (crossGapBarrierAmbient cut) x =
      ∑ i ∈ Finset.Iio cut, ∑ j ∈ Finset.Ici cut,
        (1 / (2 * x i) - (x j)^2 / (x i - x j)^2 + ∑ l, crossGapTriple x i j l) := by
  have hOrder {i j : Fin N} (hi : i ∈ Finset.Iio cut) (hj : j ∈ Finset.Ici cut) : i < j :=
    (mem_Iio.mp hi).trans_le (mem_Ici.mp hj)
  have hC {i j : Fin N} (hi : i ∈ Finset.Iio cut) (hj : j ∈ Finset.Ici cut) :
      ContDiffAt ℝ 2 (crossGapPair i j) x :=
    (contDiffAt_crossGapPair (hx.2 i).ne' (sub_pos.mpr (hx.1 (hOrder hi hj))).ne').of_le (by simp)
  unfold crossGapBarrierAmbient
  rw [unscaledInteractingGenerator_sum_at η _ _
    (fun i hi => ContDiffAt.sum (fun j hj => hC hi hj))]
  apply sum_congr rfl
  intro i hi
  rw [unscaledInteractingGenerator_sum_at η _ _ (fun j hj => hC hi hj)]
  apply sum_congr rfl
  intro j hj
  exact unscaledInteractingGenerator_crossGapPair η hx (hOrder hi hj)

/-- The generator upper bound used in the nonintersection argument of
§4.1. For a cut at k, there are N - k terms on the lower side. -/
theorem unscaledInteractingGenerator_crossGapBarrierAmbient_le (η : ℝ) (cut : Fin N)
    {x : Fin N → ℝ} (hx : x ∈ strictPositiveFiniteChamber N) :
    unscaledInteractingGenerator η (crossGapBarrierAmbient cut) x ≤
      ∑ i ∈ Finset.Iio cut, ((N - cut.val : ℕ) : ℝ) / (2 * x i) := by
  rw [unscaledInteractingGenerator_crossGapBarrierAmbient_eq η cut hx]
  have htriple := crossGapTriple_sum_nonpos cut x hx.1 (fun i => (hx.2 i).le)
  have hsquare : 0 ≤ ∑ i ∈ Finset.Iio cut, ∑ j ∈ Finset.Ici cut,
      (x j)^2 / (x i - x j)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  apply (add_le_of_nonpos_right htriple).trans
  apply (sub_le_self _ hsquare).trans
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [sum_const, Fin.card_Ici, nsmul_eq_mul, mul_one_div]

/-- Evaluating on the unscaled row gives the factor 1/N in the paper's
coordinates. The barrier itself is unchanged by this dilation. -/
theorem unscaledInteractingGenerator_crossGapBarrierAmbient_on_scaledRow_le (η : ℝ)
    (cut : Fin N) {x : Fin N → ℝ} (hx : x ∈ strictPositiveFiniteChamber N) :
    unscaledInteractingGenerator η (crossGapBarrierAmbient cut) ((N : ℝ) • x) ≤
      ∑ i ∈ Finset.Iio cut, ((N - cut.val : ℕ) : ℝ) / (2 * (N : ℝ) * x i) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt cut.isLt)
  have hx' : (N : ℝ) • x ∈ strictPositiveFiniteChamber N := by
    refine ⟨?_,fun i => mul_pos hN (hx.2 i)⟩
    intro i j hij
    exact mul_lt_mul_of_pos_left (hx.1 hij) hN
  simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using
    unscaledInteractingGenerator_crossGapBarrierAmbient_le η cut hx'

end Finite
end ISDE
