module

public import GLNSpde.Finite.TraceLaw
public import GLNSpde.Entire.PositiveCompact
public import GLNSpde.Finite.PolynomialPath

/-! Rank-uniform compact containment for the GL enhanced finite paths. -/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators NNReal

namespace GLNSpde

open Draft

/-- For every finite horizon and positive threshold, one compact enhanced
set bounds the escape probability of all finite weak GL laws in terms of
their initial normalized trace. -/
theorem finiteGL_compactContainment (θ : ℝ) (T : Time) {a : ℝ} (ha : 0 < a) :
    ∃ K : Set UpsilonPlus, IsCompact K ∧
      ∀ (n : ℕ) (μ : PathLaw (WPlus n)) (x : WPlus n), startsAt μ x →
        solvesSDE μ (fun y i => y.1 i) (fun y i => y.1 i) (fun y i => glFiniteDrift θ y.1 i) →
        a * (μ : Measure (Path (WPlus n))).real
          {p | ∃ t ≤ T, finitePositiveState
            ⟨scaledRow (p t).1, scaledRow_antitone (p t), scaledRow_nonneg (p t)⟩ ∉ K} ≤
          ∑ i, scaledRow x.1 i := by
  let C := Real.exp (|θ / 2| * (T : ℝ))
  refine ⟨{v | v.val.2 ≤ C * a}, isCompact_positiveMassSublevel _, ?_⟩
  intro n μ x hstart hSDE
  apply le_trans _ (finiteGL_discountedTrace_maximal θ μ x hstart hSDE T ha)
  apply mul_le_mul_of_nonneg_left _ ha.le
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro p ⟨t, ht, hp⟩
  change a ≤ prefixNorm T (glDiscountedTrace θ p)
  have hc : 0 < C := Real.exp_pos _
  have hmass : C * a < ∑ i, scaledRow (p t).1 i := lt_of_not_ge hp
  have hfactor : (∑ i, scaledRow (p t).1 i) =
      Real.exp ((θ / 2) * (t : ℝ)) * glDiscountedTrace θ p t := by
    change _ = Real.exp ((θ / 2) * (t : ℝ)) * (Real.exp (-(θ / 2) * (t : ℝ)) * _)
    rw [← mul_assoc, ← Real.exp_add]
    have h : (θ / 2) * (t : ℝ) + -(θ / 2) * (t : ℝ) = 0 := by ring
    rw [h, Real.exp_zero, one_mul]
  have hexp : Real.exp ((θ / 2) * (t : ℝ)) ≤ C := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) t.coe_nonneg).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (abs_nonneg _))
  rw [hfactor] at hmass
  have hlevel : a < glDiscountedTrace θ p t := lt_of_mul_lt_mul_left
    (hmass.trans_le (mul_le_mul_of_nonneg_right hexp (glDiscountedTrace_nonneg θ p t))) hc.le
  by_contra! hbad
  exact (not_lt_of_ge ((hlevel.trans_le (Real.le_norm_self _)).le)) ((prefixNorm_lt_iff.mp hbad) t ht)

end GLNSpde
