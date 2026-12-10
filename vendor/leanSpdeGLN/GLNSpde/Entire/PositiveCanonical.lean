module

public import GLNSpde.Draft.States
public import OV.Proposition56
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! The genus-zero positive correspondence of Proposition 2.18, as a
restriction of the checked signed canonical-product homeomorphism. -/

@[expose] public section

open Set Filter TopologicalSpace
open scoped BigOperators Topology

namespace GLNSpde

open Draft

/-- For a decreasing positive configuration, the enhanced mass bounds
every coordinate by the reciprocal of its one-based rank. -/
theorem positiveState_coordinate_le (v : UpsilonPlus) (i : ℕ) :
    v.1.1 i ≤ v.1.2 / ((i : ℝ) + 1) := by
  apply (le_div_iff₀ (by positivity : 0 < (i : ℝ) + 1)).mpr
  calc
    v.1.1 i * ((i : ℝ) + 1) = ∑ j ∈ Finset.range (i + 1), v.1.1 i := by
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ Finset.range (i + 1), v.1.1 j :=
      Finset.sum_le_sum (fun j hj => v.2.1.1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ ≤ ∑' j, v.1.1 j := v.2.2.1.sum_le_tsum _ (fun j _ => v.2.1.2 j)
    _ ≤ v.1.2 := v.2.2.2

private theorem summable_square_rank_bound (C : ℝ) :
    Summable (fun i : ℕ => (C / ((i : ℝ) + 1)) ^ 2) := by
  have h : Summable (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹) := by
    have hi := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
    have hj := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr hi
    simpa only [Nat.cast_add, Nat.cast_one] using hj
  simp_rw [div_pow, div_eq_mul_inv]
  exact h.mul_left _

theorem positiveState_square_summable (v : UpsilonPlus) :
    Summable (fun i => (v.1.1 i) ^ 2) := by
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ (summable_square_rank_bound v.1.2)
  exact fun i => pow_le_pow_left₀ (v.2.1.2 i) (positiveState_coordinate_le v i) 2

/-- The square mass is continuous in the positive enhanced topology.
The first-moment mass gives a locally uniform summable rank bound. -/
theorem continuous_positiveSquareMass :
    Continuous (fun v : UpsilonPlus => ∑' i, (v.1.1 i) ^ 2) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  let C := v.1.2 + 1
  apply tendsto_tsum_of_dominated_convergence (summable_square_rank_bound C)
  · intro i
    exact (((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)).pow 2).tendsto v
  · have hC : ∀ᶠ w : UpsilonPlus in 𝓝 v, w.1.2 < C :=
      (continuous_snd.comp continuous_subtype_val).continuousAt.eventually_lt continuousAt_const
        (by dsimp [C]; linarith)
    filter_upwards [hC] with w hw i
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (w.2.1.2 i) ((positiveState_coordinate_le w i).trans
      (div_le_div_of_nonneg_right hw.le (by positivity))) 2

/-- Regard a positive state as signed data with no negative coordinates and
zero Gaussian part. Its first moment is the enhanced mass. -/
noncomputable def positiveOVParameters (v : UpsilonPlus) : OV.Parameters where
  pos := v.1.1
  neg := fun _ => 0
  pos_nonneg := v.2.1.2
  neg_nonneg := fun _ => le_rfl
  pos_ordered := v.2.1.1
  neg_ordered := fun _ _ _ => le_rfl
  gamma1 := v.1.2
  delta := ∑' i, (v.1.1 i) ^ 2
  pos_sq_summable := positiveState_square_summable v
  neg_sq_summable := by simp
  square_sum_le := by simp

private theorem continuous_positiveOVParameters : Continuous positiveOVParameters := by
  apply continuous_induced_rng.mpr
  exact ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const).prodMk
    ((continuous_snd.comp continuous_subtype_val).prodMk continuous_positiveSquareMass)

private theorem hasProd_complexExp_of_hasSum {a : ℕ → ℂ} {A : ℂ} (ha : HasSum a A) :
    HasProd (fun i => Complex.exp (a i)) (Complex.exp A) := by
  change Tendsto (fun s : Finset ℕ => ∏ i ∈ s, Complex.exp (a i)) atTop (𝓝 (Complex.exp A))
  simp only [← Complex.exp_sum]
  exact (Complex.continuous_exp.tendsto A).comp ha

/-- Cancelling the signed canonical exponential factors gives the exact
positive genus-zero formula, including its excess-mass exponential. -/
theorem E_positiveOVParameters (v : UpsilonPlus) (z : ℂ) :
    OV.E (positiveOVParameters v) z = positiveProduct v z := by
  have hsum := (Complex.summable_ofReal.mpr v.2.2.1).mul_left z
  have hn : Summable (fun i => ‖-(z * (v.1.1 i : ℂ))‖) := by
    simp_rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (v.2.1.2 _)]
    exact v.2.2.1.mul_left _
  have hp : Multipliable (fun i => (1 - z * (v.1.1 i : ℂ))) := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hn
  have he := hasProd_complexExp_of_hasSum hsum.hasSum
  have htprod : OV.canonicalProduct v.1.1 z =
      (∏' i, (1 - z * (v.1.1 i : ℂ))) * Complex.exp (z * (∑' i, v.1.1 i : ℝ)) := by
    change (∏' i, (1 - z * (v.1.1 i : ℂ)) * Complex.exp (z * (v.1.1 i : ℂ))) = _
    rw [hp.tprod_mul he.multipliable, he.tprod_eq, tsum_mul_left, ← Complex.ofReal_tsum]
  have hneg : OV.canonicalProduct (fun _ => 0) z = 1 := by simp [OV.canonicalProduct, OV.factor]
  have hgamma : (positiveOVParameters v).gamma2 = 0 := by
    simp [OV.Parameters.gamma2, positiveOVParameters]
  rw [OV.E, hgamma]
  change Complex.exp (-(v.1.2 : ℂ) * z - ((0 : ℝ) : ℂ) / 2 * z ^ 2) *
      OV.canonicalProduct v.1.1 z * OV.canonicalProduct (fun _ => -(0 : ℝ)) z = _
  simp only [Complex.ofReal_zero, zero_div, zero_mul, sub_zero, neg_zero, hneg, mul_one]
  rw [htprod, positiveProduct]
  calc
    _ = Complex.exp (-(v.1.2 : ℂ) * z) * Complex.exp (z * (∑' i, v.1.1 i : ℝ)) *
        (∏' i, (1 - z * (v.1.1 i : ℂ))) := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- The exact positive entire function with the compact-open topology. -/
noncomputable def positiveCanonicalFunction (v : UpsilonPlus) : LPPlus :=
  ⟨⟨OV.EContinuous (positiveOVParameters v), OV.E_entire _⟩, v, E_positiveOVParameters v⟩

theorem continuous_positiveCanonicalFunction : Continuous positiveCanonicalFunction :=
  ((OV.continuous_EContinuous.comp continuous_positiveOVParameters).subtype_mk _).subtype_mk _

theorem positiveCanonicalFunction_bijective : Function.Bijective positiveCanonicalFunction := by
  constructor
  · intro v u h
    have he := OV.EContinuous_injective (congrArg (fun f : LPPlus => f.1.1) h)
    apply Subtype.ext
    exact Prod.ext (congrArg OV.Parameters.pos he) (congrArg OV.Parameters.gamma1 he)
  · intro f
    obtain ⟨v, hv⟩ := f.property
    refine ⟨v, Subtype.ext (Subtype.ext ?_)⟩
    ext z
    exact (E_positiveOVParameters v z).trans (hv z).symm

private noncomputable def positiveFunctionInOV (f : LPPlus) : OV.LaguerrePolya :=
  ⟨f.1.1, by
    obtain ⟨v, hv⟩ := f.property
    refine ⟨positiveOVParameters v, ?_⟩
    ext z
    exact (E_positiveOVParameters v z).trans (hv z).symm⟩

private theorem continuous_positiveFunctionInOV : Continuous positiveFunctionInOV :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private noncomputable def positiveCanonicalInverseData (f : LPPlus) : PositiveData :=
  let p := OV.parameterHomeomorphLP.symm (positiveFunctionInOV f)
  (p.pos, p.gamma1)

private theorem continuous_positiveCanonicalInverseData : Continuous positiveCanonicalInverseData :=
  ((continuous_pi OV.Parameters.continuous_pos).prodMk OV.Parameters.continuous_gamma1).comp
    (OV.parameterHomeomorphLP.symm.continuous.comp continuous_positiveFunctionInOV)

private theorem positiveCanonicalInverseData_comp (v : UpsilonPlus) :
    positiveCanonicalInverseData (positiveCanonicalFunction v) = v.val := by
  have h : positiveFunctionInOV (positiveCanonicalFunction v) =
      OV.parameterHomeomorphLP (positiveOVParameters v) := Subtype.ext rfl
  unfold positiveCanonicalInverseData
  rw [h, Homeomorph.symm_apply_apply]
  rfl

/-- The homeomorphism from the positive enhanced state to the class LP+
used in the path-space limit. -/
noncomputable def positiveCanonicalHomeomorph : UpsilonPlus ≃ₜ LPPlus where
  toEquiv := Equiv.ofBijective positiveCanonicalFunction positiveCanonicalFunction_bijective
  continuous_toFun := continuous_positiveCanonicalFunction
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    convert continuous_positiveCanonicalInverseData using 1
    funext f
    obtain ⟨v, rfl⟩ := positiveCanonicalFunction_bijective.2 f
    change ((Equiv.ofBijective positiveCanonicalFunction positiveCanonicalFunction_bijective).symm
      ((Equiv.ofBijective positiveCanonicalFunction positiveCanonicalFunction_bijective) v)).val = _
    rw [Equiv.symm_apply_apply, positiveCanonicalInverseData_comp]

theorem positiveCanonicalHomeomorph_apply (v : UpsilonPlus) (z : ℂ) :
    (positiveCanonicalHomeomorph v).1.1 z = positiveProduct v z := E_positiveOVParameters v z

end GLNSpde
