module

public import InverseWishart.LaguerreProjection
public import InverseWishart.PositiveProduct
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The exact change of variables from Proposition 5.1 to Proposition 5.2. -/

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace InverseWishart

open Draft

private theorem reciprocal_image_Ioi {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (fun t : ℝ => c / t) '' Ioi (c / d) = Ioo 0 d := by
  have hbase : 0 < c / d := div_pos hc hd
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : c / d < t := ht
    have htpos : 0 < t := hbase.trans ht'
    exact ⟨div_pos hc htpos, (div_lt_iff₀ htpos).mpr
      (by simpa only [mul_comm] using (div_lt_iff₀ hd).mp ht')⟩
  · rintro ⟨hxpos, hx⟩
    refine ⟨c / x, ?_, ?_⟩
    · exact (div_lt_div_iff_of_pos_left hc hd hxpos).mpr hx
    · field_simp [hc.ne', hxpos.ne']

theorem reciprocalPositive_smallIntegral {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (f : Positive → ℝ) :
    let g := fun t : Positive => (c / t.val ^ 2) * f (reciprocalPositive hc t)
    (IntegrableOn f {x : Positive | x.val < d} positiveLebesgue ↔
      IntegrableOn g {t : Positive | c / d < t.val} positiveLebesgue) ∧
    (∫ x in {x : Positive | x.val < d}, f x ∂positiveLebesgue) =
      ∫ t in {t : Positive | c / d < t.val}, g t ∂positiveLebesgue := by
  dsimp only
  let F : ℝ → ℝ := fun x => if hx : 0 < x then f ⟨x, hx⟩ else 0
  let G : ℝ → ℝ := fun t => (c / t ^ 2) * F (c / t)
  have hbase : 0 < c / d := div_pos hc hd
  have hderiv (t : ℝ) (ht : t ∈ Ioi (c / d)) :
      HasDerivWithinAt (fun y : ℝ => c / y) (-(c / t ^ 2)) (Ioi (c / d)) t := by
    have htpos : 0 < t := hbase.trans ht
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_inv (𝕜 := ℝ) htpos.ne').const_mul c using 1
    · funext x
      exact div_eq_mul_inv _ _
    · ring
  have hinj : InjOn (fun t : ℝ => c / t) (Ioi (c / d)) := by
    intro a ha b hb h
    have ha' := (hbase.trans ha).ne'
    have hb' := (hbase.trans hb).ne'
    have h' : c * b = c * a := (div_eq_div_iff ha' hb').mp h
    exact (mul_left_cancel₀ hc.ne' h').symm
  have hJi := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hderiv hinj F
  have hJ := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj F
  simp only [reciprocal_image_Ioi hc hd, abs_neg,
    abs_of_nonneg (div_nonneg hc.le (sq_nonneg _) : 0 ≤ c / _ ^ 2), smul_eq_mul] at hJi hJ
  have hm := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
  have hmap₁ :
      (positiveLebesgue.restrict {x : Positive | x.val < d}).map Subtype.val =
        volume.restrict (Ioo 0 d) := by
    change (positiveLebesgue.restrict (Subtype.val ⁻¹' Iio d)).map Subtype.val = _
    rw [← hm.restrict_map, positiveLebesgue_map_coe, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioi_inter_Iio]
  have hmap₂ :
      (positiveLebesgue.restrict {t : Positive | c / d < t.val}).map Subtype.val =
        volume.restrict (Ioi (c / d)) := by
    change (positiveLebesgue.restrict (Subtype.val ⁻¹' Ioi (c / d))).map Subtype.val = _
    rw [← hm.restrict_map, positiveLebesgue_map_coe, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hbase.le)]
  have hF : F ∘ (Subtype.val : Positive → ℝ) = f :=
    funext fun x => dite_eq_left x.property
  have hG : G ∘ (Subtype.val : Positive → ℝ) =
      fun t => (c / t.val ^ 2) * f (reciprocalPositive hc t) := by
    funext t
    change (c / t.val ^ 2) * F (c / t.val) = _
    simp only [F, dite_eq_left (div_pos hc t.property)]
    rfl
  constructor
  · change Integrable f _ ↔ Integrable _ _
    rw [← hG, ← hF, ← hm.integrable_map_iff, ← hm.integrable_map_iff, hmap₁, hmap₂]
    exact hJi
  · calc
      _ = ∫ x in Ioo (0 : ℝ) d, F x := by
        rw [← hmap₁, hm.integral_map]
        exact congrArg (integral _) hF.symm
      _ = ∫ t in Ioi (c / d), G t := hJ
      _ = _ := by
        rw [← hmap₂, hm.integral_map]
        exact congrArg (integral _) hG

/-- Section 5's diagonal transform with lower cutoff (2/(Nd)) and prefactor (2/N). -/
theorem scaledInverseLaguerre_smallIntegral (ν : ℝ) {N : ℕ} (hN : 0 < N)
    {d : ℝ} (hd : 0 < d) :
    let c := 2 / (N : ℝ)
    (IntegrableOn (fun x : Positive => x.val * scaledInverseLaguerreKernel ν N x x)
        {x | x.val < d} positiveLebesgue ↔
      IntegrableOn (fun t : Positive => c * (laguerreKernel ν N t t / t.val))
        {t | c / d < t.val} positiveLebesgue) ∧
    (∫ x in {x : Positive | x.val < d}, x.val * scaledInverseLaguerreKernel ν N x x
      ∂positiveLebesgue) =
      ∫ t in {t : Positive | c / d < t.val}, c * (laguerreKernel ν N t t / t.val)
        ∂positiveLebesgue := by
  dsimp only
  let c := 2 / (N : ℝ)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < c := div_pos (by norm_num) hn
  have h := reciprocalPositive_smallIntegral hc hd
    (fun x : Positive => x.val * scaledInverseLaguerreKernel ν N x x)
  dsimp only at h
  have he (t : Positive) :
      (c / t.val ^ 2) * ((reciprocalPositive hc t).val *
        scaledInverseLaguerreKernel ν N (reciprocalPositive hc t) (reciprocalPositive hc t)) =
      c * (laguerreKernel ν N t t / t.val) := by
    have hx : (reciprocalPositive hc t).val = c / t.val := rfl
    have hrec : (⟨2 / ((N : ℝ) * (reciprocalPositive hc t).val),
        div_pos (by norm_num) (mul_pos hn (reciprocalPositive hc t).property)⟩ : Positive) = t := by
      apply Subtype.ext
      change 2 / ((N : ℝ) * (reciprocalPositive hc t).val) = t.val
      rw [hx]
      dsimp [c]
      field_simp [hn.ne', t.property.ne']
    simp only [scaledInverseLaguerreKernel, dite_eq_left hN]
    rw [hrec, hx]
    dsimp [c]
    field_simp [hn.ne', t.property.ne']
  rwa [funext he] at h

end InverseWishart
