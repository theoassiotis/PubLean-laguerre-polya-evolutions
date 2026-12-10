module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Time-one functional calculus for positive strongly continuous semigroups
on complex Hilbert space. The proof uses the unital continuous functional
calculus and also permits zero in the spectrum of the time-one operator. -/

@[expose] public section
noncomputable section

open Set Filter Function
open scoped NNReal Topology

namespace InterlacingDiffusions.Analysis

/-- A positive Hilbert-space semigroup is given by its time-one fractional
powers at nonnegative rational times by positivity and the semigroup identity. -/
theorem positiveSemigroup_rational_rpow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℝ≥0 → H →L[ℂ] H) (h0 : S 0 = 1)
    (hS : ∀ s t, S (s + t) = S s * S t)
    (hP : ∀ t, 0 ≤ S t) (m n : ℕ) (hn : n ≠ 0) :
    S ((m : ℝ≥0) / (n : ℝ≥0)) = CFC.rpow (S 1) ((m : ℝ) / (n : ℝ)) := by
  have hpow (s : ℝ≥0) (k : ℕ) : (S s) ^ k = S ((k : ℝ≥0) * s) := by
    induction k with
    | zero => simpa only [pow_zero,Nat.cast_zero,zero_mul] using h0.symm
    | succ k ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,hS]
  have hnN : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  let v : ℝ≥0 := (n : ℝ≥0)⁻¹
  have hOne : (S v) ^ n = S 1 := by
    rw [hpow,mul_inv_cancel₀ hnN]
  have hRoot : CFC.rpow (S 1) ((n : ℝ)⁻¹) = S v := by
    rw [← hOne, ← CFC.rpow_natCast _ n (hP v)]
    change (S v ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) = S v
    rw [CFC.rpow_rpow_of_exponent_nonneg _ _ _ (Nat.cast_nonneg n)
      (inv_nonneg.mpr (Nat.cast_nonneg n)) (hP v),mul_inv_cancel₀ hnR,CFC.rpow_one _ (hP v)]
  calc
    S ((m : ℝ≥0) / (n : ℝ≥0)) = (S v) ^ m := by
      simpa only [v,div_eq_mul_inv] using (hpow v m).symm
    _ = (CFC.rpow (S 1) ((n : ℝ)⁻¹)) ^ (m : ℝ) := by
      rw [hRoot,CFC.rpow_natCast _ m (hP v)]
    _ = CFC.rpow (S 1) ((m : ℝ) / (n : ℝ)) := by
      change ((S 1) ^ ((n : ℝ)⁻¹)) ^ (m : ℝ) = (S 1) ^ ((m : ℝ) / (n : ℝ))
      rw [CFC.rpow_rpow_of_exponent_nonneg _ _ _ (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Nat.cast_nonneg m) (hP 1),div_eq_mul_inv,mul_comm]

/-- Operator-norm continuity at every positive time follows from joint
continuity of real powers on the spectrum, including at zero. -/
theorem positiveOperator_rpow_continuousOn_pos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : H →L[ℂ] H) (ha : 0 ≤ a) :
    ContinuousOn (fun t : ℝ => CFC.rpow a t) (Ioi 0) := by
  have hSa := IsSelfAdjoint.of_nonneg ha
  have hSlices (t : Ioi (0 : ℝ)) :
      ContinuousOn (fun x : ℝ => x ^ t.val) (spectrum ℝ a) := by
    exact fun x _ => (Real.continuousAt_rpow_const x t.val (Or.inr t.property.le)).continuousWithinAt
  let f (t : Ioi (0 : ℝ)) : C(spectrum ℝ a, ℝ) := ⟨_,(hSlices t).domRestrict⟩
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_iff_continuousAt.mpr
    intro p
    have hPair : Continuous (fun p : Ioi (0 : ℝ) × spectrum ℝ a => (p.2.val,p.1.val)) :=
      (continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst)
    change ContinuousAt ((fun q : ℝ × ℝ => q.1 ^ q.2) ∘
      (fun p : Ioi (0 : ℝ) × spectrum ℝ a => (p.2.val,p.1.val))) p
    exact ContinuousAt.comp_of_eq (f := fun q : Ioi (0 : ℝ) × spectrum ℝ a => (q.2.val,q.1.val))
      (x := p) (Real.continuousAt_rpow_of_pos (p.2.val,p.1.val) p.1.property) hPair.continuousAt rfl
  have hEq : (fun t : Ioi (0 : ℝ) => CFC.rpow a t.val) = fun t => cfcHom hSa (f t) := by
    funext t
    change a ^ (t.val : ℝ) = cfcHom hSa (f t)
    rw [CFC.rpow_eq_cfc_real ha,cfc_apply _ a hSa (hSlices t)]
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : Ioi (0 : ℝ) => CFC.rpow a t.val)
  rw [hEq]
  exact (cfcHom_continuous hSa).comp hf

/-- Strong continuity identifies every positive-time operator with a power
of the time-one operator. -/
theorem positiveSemigroup_eq_fixedTime_rpow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℝ≥0 → H →L[ℂ] H) (h0 : S 0 = 1)
    (hS : ∀ s t, S (s + t) = S s * S t) (hP : ∀ t, 0 ≤ S t)
    (hStrong : ∀ v, Continuous (fun t => S t v)) {t : ℝ≥0} (ht : 0 < t) :
    S t = CFC.rpow (S 1) (t : ℝ) := by
  obtain ⟨u,_,hup,hu⟩ := Real.exists_seq_rat_strictAnti_tendsto (t : ℝ)
  have hAu (n : ℕ) : (0 : ℝ) ≤ (u n : ℝ) := t.coe_nonneg.trans (hup n).le
  let w (n : ℕ) := (u n : ℝ).toNNReal
  have hw : Tendsto w atTop (𝓝 t) := by
    simpa only [w,Function.comp_def,Real.toNNReal_coe] using (continuous_real_toNNReal.tendsto (t : ℝ)).comp hu
  have hPow (n : ℕ) : S (w n) = CFC.rpow (S 1) (u n : ℝ) := by
    have hq : 0 ≤ u n := by exact_mod_cast hAu n
    let k := (u n).num.toNat
    let d := (u n).den
    have hd : d ≠ 0 := (u n).den_nz
    have he : ((u n : ℝ)) = (k : ℝ) / (d : ℝ) := by
      rw [Rat.cast_def]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
    have hw' : w n = (k : ℝ≥0) / (d : ℝ≥0) := by
      apply Subtype.ext
      change ((u n : ℝ).toNNReal : ℝ) = (((k : ℝ≥0) / (d : ℝ≥0)) : ℝ)
      rw [Real.coe_toNNReal _ (hAu n),he]
      norm_cast
    rw [hw',he]
    exact positiveSemigroup_rational_rpow S h0 hS hP k d hd
  have hC : ContinuousAt (fun s : ℝ => CFC.rpow (S 1) s) (t : ℝ) :=
    (positiveOperator_rpow_continuousOn_pos (S 1) (hP 1)).continuousAt
      (isOpen_Ioi.mem_nhds (show (0 : ℝ) < t from NNReal.coe_pos.mpr ht))
  have hR := hC.tendsto.comp hu
  ext v
  have hL := (hStrong v).continuousAt.tendsto.comp hw
  have ha : Continuous (fun T : H →L[ℂ] H => T v) := by fun_prop
  refine tendsto_nhds_unique hL ?_
  refine (ha.continuousAt.tendsto.comp hR).congr' ?_
  exact Eventually.of_forall fun i => congrArg (fun T : H →L[ℂ] H => T v) (hPow i).symm

/-- A semigroup of self-adjoint operators is positive in the Loewner order
at every time, by factoring the time in half. -/
theorem positiveSemigroup_of_selfAdjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℝ≥0 → H →L[ℂ] H) (hS : ∀ s t, S (s + t) = S s * S t)
    (hAdj : ∀ t, IsSelfAdjoint (S t)) (t : ℝ≥0) :
    0 ≤ S t := by
  calc
    0 ≤ star (S (t / 2)) * S (t / 2) := star_mul_self_nonneg _
    _ = S (t / 2) * S (t / 2) := by rw [(hAdj (t / 2)).star_eq]
    _ = S t := by rw [← hS,add_halves]

/-- A positive strongly continuous Hilbert-space semigroup is continuous in
operator norm at every positive time. -/
theorem positiveSemigroup_continuousOn_pos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℝ≥0 → H →L[ℂ] H) (h0 : S 0 = 1)
    (hS : ∀ s t, S (s + t) = S s * S t) (hP : ∀ t, 0 ≤ S t)
    (hStrong : ∀ v, Continuous (fun t => S t v)) :
    ContinuousOn S (Ioi 0) := by
  have hC : ContinuousOn (fun t : ℝ≥0 => CFC.rpow (S 1) (t : ℝ)) (Ioi 0) :=
    (positiveOperator_rpow_continuousOn_pos (S 1) (hP 1)).comp NNReal.continuous_coe.continuousOn
      (fun _ ht => NNReal.coe_pos.mpr ht)
  exact hC.congr fun _ ht => positiveSemigroup_eq_fixedTime_rpow S h0 hS hP hStrong ht

end InterlacingDiffusions.Analysis
