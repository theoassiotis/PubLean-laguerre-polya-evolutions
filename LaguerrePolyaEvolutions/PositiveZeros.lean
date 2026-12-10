module

public import LaguerrePolyaEvolutions.CanonicalCoordinates
public import OV.Zeros
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The positive canonical product (2) and the zeros counted with multiplicity in
Corollary 1.4 of Assiotis–Li, arXiv:2611.08073v1. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set GLNSpde.Draft
open scoped NNReal Topology

namespace LaguerrePolyaEvolutions

private theorem positive_eval_eq_OV (g : EPlus) (z : ℂ) :
    g.1.1 z = OV.E (GLNSpde.positiveOVParameters (positiveCoordinates g)) z := by
  rw [GLNSpde.E_positiveOVParameters]
  simpa only [positiveCoordinates, Homeomorph.apply_symm_apply] using
    (GLNSpde.positiveCanonicalHomeomorph_apply (positiveCoordinates g) z)

/-- The zeros of the positive entire function are exactly the reciprocals of its
nonzero canonical coordinates. -/
theorem positive_eval_eq_zero_iff (g : EPlus) (z : ℂ) :
    g.1.1 z = 0 ↔ ∃ i, z * (positiveRoot g i : ℂ) = 1 := by
  rw [positive_eval_eq_OV, OV.E_eq_zero_iff]
  simp [GLNSpde.positiveOVParameters, positiveRoot]

private theorem finite_positiveRoot_fiber (g : EPlus) {a : ℝ} (ha : 0 < a) :
    {i : ℕ | positiveRoot g i = a}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((summable_positiveRoot g).tendsto_atTop_zero.eventually_lt_const ha)
  refine (Finset.range N).finite_toSet.subset ?_
  intro i hi
  exact Finset.mem_range.mpr (not_le.mp fun h => (hN i h).ne hi)

/-- At a positive real number, analytic order is the number of canonical
coordinates whose reciprocal equals that number. This also covers order zero. -/
theorem analyticOrderAt_positive_eq_encard (g : EPlus) {x : ℝ} (hx : 0 < x) :
    analyticOrderAt (g.1 : ℂ → ℂ) (x : ℂ) = {i : ℕ | (positiveRoot g i)⁻¹ = x}.encard := by
  classical
  let roots := (finite_positiveRoot_fiber g (inv_pos.mpr hx)).toFinset
  have hroots (i : ℕ) : i ∈ roots ↔ positiveRoot g i = x⁻¹ := Set.Finite.mem_toFinset _
  have hinv : {i : ℕ | (positiveRoot g i)⁻¹ = x} = (roots : Set ℕ) := by
    ext i
    change (positiveRoot g i)⁻¹ = x ↔ i ∈ roots
    rw [hroots]
    exact ⟨fun hi => inv_injective (by simpa only [inv_inv] using hi),
      fun hi => by simp only [hi, inv_inv]⟩
  rw [hinv, encard_coe_eq_coe_finsetCard]
  let rest (i : ℕ) : ℝ := if i ∈ roots then 0 else positiveRoot g i
  have hrest : Summable (fun i => (rest i) ^ 2) := by
    have hsq : Summable (fun i => (positiveRoot g i) ^ 2) :=
      (GLNSpde.positiveOVParameters (positiveCoordinates g)).pos_sq_summable
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) hsq
    by_cases hi : i ∈ roots <;> simp [rest, hi, sq_nonneg]
  have hrest_zero : OV.canonicalProduct rest (x : ℂ) ≠ 0 := by
    rw [ne_eq, OV.canonicalProduct_eq_zero_iff hrest]
    rintro ⟨i, hi⟩
    by_cases hm : i ∈ roots
    · simp [rest, hm] at hi
    · have hreal : x * positiveRoot g i = 1 := by
        exact_mod_cast (show (x : ℂ) * (positiveRoot g i : ℂ) = 1 by simpa [rest, hm] using hi)
      have heq : positiveRoot g i = x⁻¹ := by
        rw [← one_div]
        apply (eq_div_iff hx.ne').2
        simpa only [mul_comm] using hreal
      exact hm ((hroots i).2 heq)
  let factor (z : ℂ) : ℂ := OV.factor (z * ((x⁻¹ : ℝ) : ℂ))
  have hprod (z : ℂ) : OV.canonicalProduct (positiveRoot g) z =
      factor z ^ roots.card * OV.canonicalProduct rest z := by
    let f (i : ℕ) : ℂ := if i ∈ roots then factor z else 1
    have hf (i : ℕ) (hi : i ∉ roots) : f i = 1 := by simp [f, hi]
    have hfm : Multipliable f := by
      apply multipliable_of_hasFiniteMulSupport
      refine roots.finite_toSet.subset ?_
      intro i hi
      by_contra hn
      exact hi (hf i hn)
    have hrm := ((OV.canonicalProduct_hasProdLocallyUniformlyOn hrest).hasProd (mem_univ z)).multipliable
    have hfin : (∏' i, f i) = factor z ^ roots.card :=
      (tprod_eq_prod hf).trans (Finset.prod_eq_pow_card fun i hi => by simp [f, hi])
    unfold OV.canonicalProduct
    rw [← hfin, ← hfm.tprod_mul hrm]
    apply tprod_congr
    intro i
    by_cases hi : i ∈ roots
    · simp [f, rest, hi, (hroots i).1 hi, factor]
    · simp [f, rest, hi]
  let w (z : ℂ) : ℂ := -((x⁻¹ : ℝ) : ℂ) * Complex.exp (z * ((x⁻¹ : ℝ) : ℂ))
  have hfactor (z : ℂ) : factor z = (z - (x : ℂ)) * w z := by
    have hxinv : (x : ℂ) * ((x⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hx.ne'
    have hlinear : 1 - z * ((x⁻¹ : ℝ) : ℂ) =
        (z - (x : ℂ)) * -((x⁻¹ : ℝ) : ℂ) := by
      rw [sub_mul, mul_neg, mul_neg, hxinv]
      ring
    change (1 - z * ((x⁻¹ : ℝ) : ℂ)) * Complex.exp (z * ((x⁻¹ : ℝ) : ℂ)) = _
    rw [hlinear, mul_assoc]
  let R (z : ℂ) : ℂ := Complex.exp (-(positiveGamma g : ℂ) * z) *
    (w z ^ roots.card * OV.canonicalProduct rest z)
  have hG (z : ℂ) : g.1.1 z = Complex.exp (-(positiveGamma g : ℂ) * z) *
      OV.canonicalProduct (positiveRoot g) z := by
    rw [positive_eval_eq_OV, OV.E]
    simp [GLNSpde.positiveOVParameters, OV.Parameters.gamma2, OV.canonicalProduct, positiveGamma,
      positiveRoot]
  have hRa : AnalyticAt ℂ R (x : ℂ) := by
    have hr := (OV.canonicalProduct_entire hrest).analyticAt (x : ℂ)
    have hw : AnalyticAt ℂ w (x : ℂ) := by dsimp [w]; fun_prop
    exact (show AnalyticAt ℂ (fun z => Complex.exp (-(positiveGamma g : ℂ) * z)) (x : ℂ) by
      fun_prop).mul ((hw.pow _).mul hr)
  have hRne : R (x : ℂ) ≠ 0 := by
    dsimp [R, w]
    have hxinv : ((x⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hx.ne'
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (pow_ne_zero _
      (mul_ne_zero (neg_ne_zero.mpr hxinv) (Complex.exp_ne_zero _))) hrest_zero)
  apply (g.1.2.analyticAt (x : ℂ)).analyticOrderAt_eq_natCast.2
  refine ⟨R, hRa, hRne, Eventually.of_forall fun z => ?_⟩
  rw [hG, hprod, hfactor, mul_pow, smul_eq_mul]
  dsimp [R]
  ring

/-- If every canonical coordinate is positive, their reciprocals enumerate all
positive zeros in increasing order with the exact analytic multiplicities. -/
theorem orderedPositiveZeros_reciprocal (g : EPlus) (hg : ∀ i, 0 < positiveRoot g i) :
    OrderedPositiveZeros g (fun i => (positiveRoot g i)⁻¹) := by
  refine ⟨fun i j hij => inv_anti₀ (hg j) ((positiveCoordinates g).2.1.1 hij),
    fun i => inv_pos.mpr (hg i), fun x hx => (analyticOrderAt_positive_eq_encard g hx).symm⟩

/-- The states with every canonical root coordinate strictly positive. -/
abbrev PositiveRootState := {g : EPlus // ∀ i, 0 < positiveRoot g i}

/-- The continuous state map to the ordered zeros. -/
def positiveZeroState : C(PositiveRootState, ℕ → ℝ) :=
  ⟨fun g i => (positiveRoot g.val i)⁻¹, continuous_pi fun i =>
    ((continuous_positiveRoot i).comp continuous_subtype_val).inv₀ (fun g => (g.2 i).ne')⟩

/-- The continuous state map to the logarithms of the reciprocal zeros. -/
def positiveLogZeroState : C(PositiveRootState, ℕ → ℝ) where
  toFun g i := -Real.log (positiveZeroState g i)
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro g
    have hn : positiveZeroState g i ≠ 0 := inv_ne_zero (g.2 i).ne'
    exact ((Real.continuousAt_log hn).comp'
      (f := fun f : PositiveRootState => positiveZeroState f i)
      ((continuous_apply i).comp positiveZeroState.continuous).continuousAt).neg

@[simp] theorem positiveZeroState_apply (g : PositiveRootState) (i : ℕ) :
    positiveZeroState g i = (positiveRoot g.val i)⁻¹ := rfl

@[simp] theorem positiveLogZeroState_apply (g : PositiveRootState) (i : ℕ) :
    positiveLogZeroState g i = -Real.log (positiveZeroState g i) := rfl

theorem positiveLogZeroState_eq_log_positiveRoot (g : PositiveRootState) (i : ℕ) :
    positiveLogZeroState g i = Real.log (positiveRoot g.val i) := by
  simp [Real.log_inv]

/-- The paths that have positive reciprocal-root coordinates at all positive times. -/
def positiveRootPathSet : Set (Path EPlus) :=
  {p | ∀ t : PositiveTime, ∀ i, 0 < positiveRoot (p t.val) i}

abbrev PositiveRootPath := ↥positiveRootPathSet

private def positiveTimeWindow (k : ℕ) : Set Time := Icc (((k : Time) + 1)⁻¹) ((k : Time) + 1)

private theorem positiveTimeWindow_pos {k : ℕ} {t : Time} (ht : t ∈ positiveTimeWindow k) :
    0 < t := (inv_pos.mpr (by positivity : (0 : Time) < (k : Time) + 1)).trans_le ht.1

private theorem positiveTimeWindow_covers (t : PositiveTime) : ∃ k, t.val ∈ positiveTimeWindow k := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max t.val t.val⁻¹)
  have hpos : 0 < t.val := t.2
  have hk' : (k : Time) ≤ (k : Time) + 1 := by simp
  have hi : t.val⁻¹ ≤ (k : Time) + 1 := ((le_max_right _ _).trans hk).trans hk'
  exact ⟨k, ⟨by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hpos) hi,
    ((le_max_left _ _).trans hk).trans hk'⟩⟩

/-- Simultaneous positivity at all positive times is a Borel path event. -/
theorem measurableSet_positiveRootPathSet : MeasurableSet positiveRootPathSet := by
  have h : positiveRootPathSet = {p : Path EPlus | ∀ k i : ℕ,
      MapsTo (p : Time → EPlus) (positiveTimeWindow k) {g | 0 < positiveRoot g i}} := by
    ext p
    constructor
    · intro hp k i t ht
      exact hp ⟨t, positiveTimeWindow_pos ht⟩ i
    · intro hp t i
      obtain ⟨k, hk⟩ := positiveTimeWindow_covers t
      exact hp k i hk
  rw [h]
  simpa only [Set.ofPred_forall] using MeasurableSet.iInter (fun k : ℕ =>
    MeasurableSet.iInter (fun i : ℕ =>
      (ContinuousMap.isOpen_setOfPred_mapsTo (by unfold positiveTimeWindow; exact isCompact_Icc)
        (isOpen_lt continuous_const (continuous_positiveRoot i))).measurableSet))

/-- Restrict a path to positive times, with values in the positive root subspace. -/
def positiveRootStatePath (p : PositiveRootPath) : C(PositiveTime, PositiveRootState) :=
  ⟨fun t => ⟨p.val t.val, p.2 t⟩, (p.val.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem continuous_positiveRootStatePath : Continuous positiveRootStatePath := by
  let incl : C(PositiveRootState, EPlus) := ⟨Subtype.val, continuous_subtype_val⟩
  apply (ContinuousMap.isInducing_postcomp incl Topology.IsInducing.subtypeVal).continuous_iff.mpr
  change Continuous (fun p : PositiveRootPath => p.val.restrict (Ioi (0 : Time)))
  exact (ContinuousMap.continuous_restrict _).comp continuous_subtype_val

/-- The path of ordered positive zeros on positive times. -/
def positiveZerosOnPositiveTime (p : PositiveRootPath) : LinePath :=
  positiveZeroState.comp (positiveRootStatePath p)

/-- The path of logarithms of reciprocal zeros on positive times. -/
def positiveLogZerosOnPositiveTime (p : PositiveRootPath) : LinePath :=
  positiveLogZeroState.comp (positiveRootStatePath p)

theorem continuous_positiveZerosOnPositiveTime : Continuous positiveZerosOnPositiveTime :=
  (ContinuousMap.continuous_postcomp positiveZeroState).comp continuous_positiveRootStatePath

theorem continuous_positiveLogZerosOnPositiveTime : Continuous positiveLogZerosOnPositiveTime :=
  (ContinuousMap.continuous_postcomp positiveLogZeroState).comp continuous_positiveRootStatePath

@[simp] theorem positiveZerosOnPositiveTime_apply (p : PositiveRootPath) (t : PositiveTime) (i : ℕ) :
    positiveZerosOnPositiveTime p t i = (positiveRoot (p.val t.val) i)⁻¹ := rfl

theorem orderedPositiveZeros_onPositiveTime (p : PositiveRootPath) (t : PositiveTime) :
    OrderedPositiveZeros (p.val t.val) (positiveZerosOnPositiveTime p t) :=
  orderedPositiveZeros_reciprocal _ (p.2 t)

@[simp] theorem positiveLogZerosOnPositiveTime_apply (p : PositiveRootPath) (t : PositiveTime) (i : ℕ) :
    positiveLogZerosOnPositiveTime p t i = -Real.log (positiveZerosOnPositiveTime p t i) := rfl

/-- A Borel version of the positive zero path on the whole ambient path space. -/
def positiveZerosPath (p : Path EPlus) : LinePath := by
  classical
  exact if hp : p ∈ positiveRootPathSet then positiveZerosOnPositiveTime ⟨p, hp⟩ else 0

/-- A Borel version of the logarithms of the reciprocal zeros. -/
def positiveLogZerosPath (p : Path EPlus) : LinePath := by
  classical
  exact if hp : p ∈ positiveRootPathSet then positiveLogZerosOnPositiveTime ⟨p, hp⟩ else 0

theorem measurable_positiveZerosPath : Measurable positiveZerosPath := by
  classical
  exact continuous_positiveZerosOnPositiveTime.measurable.dite measurable_const
    measurableSet_positiveRootPathSet

theorem measurable_positiveLogZerosPath : Measurable positiveLogZerosPath := by
  classical
  exact continuous_positiveLogZerosOnPositiveTime.measurable.dite measurable_const
    measurableSet_positiveRootPathSet

theorem positiveZerosPath_apply_of_mem {p : Path EPlus} (hp : p ∈ positiveRootPathSet)
    (t : PositiveTime) (i : ℕ) : positiveZerosPath p t i = (positiveRoot (p t.val) i)⁻¹ := by
  simp only [positiveZerosPath, dite_eq_left hp, positiveZerosOnPositiveTime_apply]

theorem positiveZerosPath_spec {p : Path EPlus} (hp : p ∈ positiveRootPathSet) (t : PositiveTime) :
    OrderedPositiveZeros (p t.val) (positiveZerosPath p t) ∧
      ∀ i, positiveLogZerosPath p t i = -Real.log (positiveZerosPath p t i) := by
  refine ⟨?_, ?_⟩
  · simpa only [positiveZerosPath, dite_eq_left hp] using orderedPositiveZeros_onPositiveTime ⟨p, hp⟩ t
  · intro i
    rw [positiveZerosPath, positiveLogZerosPath, dite_eq_left hp, dite_eq_left hp]
    exact positiveLogZerosOnPositiveTime_apply ⟨p, hp⟩ t i

theorem positiveLogZerosPath_eq_log_positiveRoot {p : Path EPlus} (hp : p ∈ positiveRootPathSet)
    (t : PositiveTime) (i : ℕ) : positiveLogZerosPath p t i = Real.log (positiveRoot (p t.val) i) := by
  rw [positiveLogZerosPath, dite_eq_left hp]
  exact positiveLogZeroState_eq_log_positiveRoot ⟨p t.val, hp t⟩ i

end LaguerrePolyaEvolutions
