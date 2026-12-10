import GLNSpde.Entire.HuaPickrellPathLimitUniqueness

/-! Strict finite approximants for the signed simple-root path limit. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace GLNSpde
open Draft

private def strictSignedApproximation {N : ℕ} (x : W N) (k : ℕ) : W N := by
  let y (i : Fin N) := x.val i - (i.val : ℝ) / ((k : ℝ) + 1)
  have hy : StrictAnti y := by
    intro i j hij
    have hcast : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    have hd := div_lt_div_of_pos_right hcast (by positivity : 0 < (k : ℝ) + 1)
    change x.val j - (j.val : ℝ) / ((k : ℝ) + 1) < x.val i - (i.val : ℝ) / ((k : ℝ) + 1)
    linarith only [x.property hij.le, hd]
  exact ⟨y, hy.antitone⟩

private theorem strictAnti_strictSignedApproximation {N : ℕ} (x : W N) (k : ℕ) :
    StrictAnti (strictSignedApproximation x k).val := by
  intro i j hij
  have hcast : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  have hd := div_lt_div_of_pos_right hcast (by positivity : 0 < (k : ℝ) + 1)
  change x.val j - (j.val : ℝ) / ((k : ℝ) + 1) < x.val i - (i.val : ℝ) / ((k : ℝ) + 1)
  linarith only [x.property hij.le, hd]

private theorem tendsto_strictSignedApproximation {N : ℕ} (x : W N) :
    Tendsto (strictSignedApproximation x) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  have hε : Tendsto (fun k : ℕ => ((k : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  simpa only [strictSignedApproximation, div_eq_mul_inv, mul_zero, sub_zero] using
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hε) :
      Tendsto (fun k : ℕ => x.val i - (i.val : ℝ) * ((k : ℝ)+1)⁻¹) atTop
        (𝓝 (x.val i - (i.val : ℝ)*0)))

/-- Every normalized signed entire initial function has approximating
strict finite rows at each physical rank. -/
theorem exists_huaPickrellStrictPolynomialApproximation (f : LP (1/2)) :
    ∃ a : ∀ n, W (n+1), (∀ n, StrictAnti (a n).val) ∧
      polynomialConverges (fun x => x.val) a f.val := by
  letI : TopologicalSpace.PseudoMetrizableSpace Entire :=
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).isInducing.pseudoMetrizableSpace
  letI : TopologicalSpace.PseudoMetrizableSpace (LP (1/2)) :=
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LP (1/2) → Entire)).isInducing.pseudoMetrizableSpace
  letI : PseudoMetricSpace (LP (1/2)) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  obtain ⟨a,ha⟩ := exists_huaPickrellInitialPolynomialApproximation f
  let b (n : ℕ) := finiteSignedPolynomial (n+1) (a n)
  have hb : Tendsto b atTop (𝓝 f) := (huaPickrell_initialPolynomial_tendsto_iff f a).mp ha
  have h (n : ℕ) : ∃ k, dist (finiteSignedPolynomial (n+1) (strictSignedApproximation (a n) k)) (b n) <
      ((n : ℝ)+1)⁻¹ := by
    have hC := ((finiteSignedPolynomial (n+1)).continuous.continuousAt (x := a n)).tendsto.comp
      (tendsto_strictSignedApproximation (a n))
    exact ((Metric.tendsto_nhds.mp hC) _ (by positivity)).exists
  choose k hk using h
  let c (n : ℕ) := strictSignedApproximation (a n) (k n)
  refine ⟨c, fun n => strictAnti_strictSignedApproximation (a n) (k n), ?_⟩
  apply (huaPickrell_initialPolynomial_tendsto_iff f c).mpr
  have hdist : Tendsto (fun n => dist (finiteSignedPolynomial (n+1) (c n)) (b n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hk n).le) ?_
    have ht := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using ht
  exact hb.congr_dist (by simpa only [dist_comm (b _)] using hdist)

/-- Strict finite signed starts stay strictly ordered on one event for all times. -/
theorem huaPickrellISDEFinitePointLaw_alwaysStrict (s : ℂ) (n : ℕ) (a : W (n+1))
    (ha : StrictAnti a.val) :
    ∀ᵐ p ∂(huaPickrellISDEFinitePointLaw s n a).toMeasure, ∀ t, Function.Injective (p t).val := by
  filter_upwards [(huaPickrellISDEFinitePointLaw_solvesSDE s n a).1,
    huaPickrellISDEFinitePointLaw_interior s n a] with p h0 h
  intro t
  by_cases ht : t = 0
  · subst t
    rw [h0]
    exact ha.injective
  · exact (h t (pos_iff_ne_zero.mpr ht)).injective

end GLNSpde
