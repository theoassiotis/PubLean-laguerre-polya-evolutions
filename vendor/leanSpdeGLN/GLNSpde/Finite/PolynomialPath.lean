module

public import GLNSpde.Finite.Polynomial
import Mathlib.Topology.CompactOpen

/-! The finite polynomial maps in Proposition 2.17, including the edge scaling
and the compact-open topology used on its path space. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace GLNSpde

open Draft

variable {n : ℕ}

theorem sum_zeroPad (x : Fin n → ℝ) : (∑' i, zeroPad x i) = ∑ i, x i := by
  rw [tsum_eq_sum (s := Finset.range n), ← Fin.sum_univ_eq_sum_range]
  · exact Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt
  · intro i hi
    exact dite_eq_right (fun h => hi (Finset.mem_range.mpr h))

private theorem tprod_zeroPad (x : Fin n → ℝ) (z : ℂ) :
    (∏' i, (1 - z * (zeroPad x i : ℂ))) = reversePolynomial x z := by
  rw [tprod_eq_prod (s := Finset.range n), ← Fin.prod_univ_eq_prod_range, reversePolynomial]
  · apply Finset.prod_congr rfl
    intro i _
    simp only [zeroPad, dite_eq_left i.isLt]
  · intro i hi
    have h : ¬i < n := fun h => hi (Finset.mem_range.mpr h)
    simp [zeroPad, h]

theorem zeroPad_summable (x : Fin n → ℝ) : Summable (zeroPad x) := by
  apply summable_of_ne_finset_zero (s := Finset.range n)
  intro i hi
  exact dite_eq_right (fun h => hi (Finset.mem_range.mpr h))

theorem zeroPad_nonneg {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∀ i, 0 ≤ zeroPad x i := by
  intro i
  unfold zeroPad
  split
  · apply hx
  · exact le_rfl

theorem zeroPad_antitone {x : Fin n → ℝ} (hx : Antitone x) (hpos : ∀ i, 0 ≤ x i) :
    Antitone (zeroPad x) := by
  intro i j hij
  by_cases hj : j < n
  · rw [zeroPad, dite_eq_left hj, zeroPad, dite_eq_left (hij.trans_lt hj)]
    exact hx hij
  · rw [zeroPad, dite_eq_right hj]
    exact zeroPad_nonneg hpos i

/-- The finite positive embedding has no excess trace. It applies also to
repeated particles, a zero tail, and the empty row. -/
noncomputable def finitePositiveState (x : WPlus n) : UpsilonPlus :=
  ⟨(zeroPad x.1, ∑ i, x.1 i), ⟨zeroPad_antitone x.2.1 x.2.2, zeroPad_nonneg x.2.2⟩,
    zeroPad_summable x.1, le_of_eq (sum_zeroPad x.1)⟩

theorem positiveProduct_finitePositiveState (x : WPlus n) (z : ℂ) :
    positiveProduct (finitePositiveState x) z = reversePolynomial x.1 z := by
  change Complex.exp (-(((∑ i, x.1 i) - (∑' i, zeroPad x.1 i) : ℝ) : ℂ) * z) *
    (∏' i, (1 - z * (zeroPad x.1 i : ℂ))) = _
  rw [sum_zeroPad, tprod_zeroPad]
  simp

/-- The reverse polynomial, viewed in the entire-function compact-open topology. -/
noncomputable def reversePolynomialEntire (x : Fin n → ℝ) : Entire := by
  have hd : Differentiable ℂ (reversePolynomial x) :=
    fun z => (hasDerivAt_reversePolynomial x z).differentiableAt
  exact ⟨⟨reversePolynomial x, hd.continuous⟩, hd⟩

private theorem continuous_factorProduct (s : Finset (Fin n)) :
    Continuous (fun p : (Fin n → ℝ) × ℂ => ∏ i ∈ s, (1 - p.2 * (p.1 i : ℂ))) := by
  apply continuous_finsetProd
  intro i _
  exact continuous_const.sub (continuous_snd.mul
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)))

theorem continuous_reversePolynomial :
    Continuous (fun p : (Fin n → ℝ) × ℂ => reversePolynomial p.1 p.2) :=
  continuous_factorProduct Finset.univ

theorem continuous_particleDerivative (i : Fin n) :
    Continuous (fun p : (Fin n → ℝ) × ℂ => particleDerivative p.1 i p.2) :=
  continuous_snd.neg.mul (continuous_factorProduct (Finset.univ.erase i))

theorem continuous_glMartingaleCoefficient (i : Fin n) :
    Continuous (fun p : (Fin n → ℝ) × ℂ => glMartingaleCoefficient p.1 i p.2) :=
  (continuous_particleDerivative i).mul
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst))

theorem continuous_glDrift_reversePolynomial (θ : ℝ) :
    Continuous (fun p : (Fin n → ℝ) × ℂ => glDrift θ (reversePolynomial p.1) p.2) := by
  have h₁ : (fun p : (Fin n → ℝ) × ℂ => deriv (reversePolynomial p.1) p.2) =
      fun p => ∑ i, -(p.1 i : ℂ) * omitOne p.1 i p.2 :=
    funext fun p => (hasDerivAt_reversePolynomial p.1 p.2).deriv
  have hd₁ : Continuous (fun p : (Fin n → ℝ) × ℂ => deriv (reversePolynomial p.1) p.2) := by
    rw [h₁]
    exact continuous_finsetSum _ fun i _ =>
      (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).neg.mul
        (continuous_factorProduct (Finset.univ.erase i))
  have h₂ : (fun p : (Fin n → ℝ) × ℂ => deriv₂ (reversePolynomial p.1) p.2) =
      fun p => ∑ i, ∑ j ∈ Finset.univ.erase i, (p.1 i : ℂ) * (p.1 j : ℂ) * omitTwo p.1 i j p.2 :=
    funext fun p => deriv₂_reversePolynomial p.1 p.2
  have hd₂ : Continuous (fun p : (Fin n → ℝ) × ℂ => deriv₂ (reversePolynomial p.1) p.2) := by
    rw [h₂]
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    have h (k : Fin n) := Complex.continuous_ofReal.comp ((continuous_apply k).comp
      (continuous_fst : Continuous (Prod.fst : (Fin n → ℝ) × ℂ → (Fin n → ℝ))))
    exact ((h i).mul (h j)).mul (continuous_factorProduct ((Finset.univ.erase i).erase j))
  unfold glDrift
  exact ((continuous_const.mul continuous_snd).mul hd₁).sub
    (((continuous_snd.pow 2).div_const 2).mul hd₂)

/-- The diagonal and off-diagonal bracket densities agree with a single
jointly continuous expression in the row and the two spectral variables. -/
theorem continuous_covariationDensity_reversePolynomial :
    Continuous (fun p : (Fin n → ℝ) × ℂ × ℂ => covariationDensity (reversePolynomial p.1) p.2.1 p.2.2) := by
  rw [show (fun p : (Fin n → ℝ) × ℂ × ℂ =>
      covariationDensity (reversePolynomial p.1) p.2.1 p.2.2) =
    (fun p => ∑ i, glMartingaleCoefficient p.1 i p.2.1 * glMartingaleCoefficient p.1 i p.2.2)
      from funext fun p => (finiteGLCovariationIdentity_proved n p.1 p.2.1 p.2.2).symm]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_glMartingaleCoefficient i).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).mul
      ((continuous_glMartingaleCoefficient i).comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd)))

theorem continuous_reversePolynomialEntire :
    Continuous (reversePolynomialEntire : (Fin n → ℝ) → Entire) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Fin n → ℝ) × ℂ => reversePolynomial p.1 p.2)
  exact continuous_reversePolynomial

theorem scaledRow_antitone (x : WPlus n) : Antitone (scaledRow x.1) :=
  fun _ _ hij => div_le_div_of_nonneg_right (x.2.1 hij) (Nat.cast_nonneg n)

theorem scaledRow_nonneg (x : WPlus n) (i : Fin n) : 0 ≤ scaledRow x.1 i :=
  div_nonneg (x.2.2 i) (Nat.cast_nonneg n)

/-- The source polynomial uses the row in (7) divided by its rank. -/
noncomputable def finiteGLPolynomial (n : ℕ) : C(WPlus n, LPPlus) where
  toFun x :=
    ⟨reversePolynomialEntire (scaledRow x.1),
      finitePositiveState ⟨scaledRow x.1, scaledRow_antitone x, scaledRow_nonneg x⟩,
      fun z => (positiveProduct_finitePositiveState
        ⟨scaledRow x.1, scaledRow_antitone x, scaledRow_nonneg x⟩ z).symm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_reversePolynomialEntire.comp
    exact continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).div_const _

/-- The map on paths is continuous in the nested compact-open topologies. -/
theorem continuous_finiteGLPolynomial_path (n : ℕ) :
    Continuous (fun p : Path (WPlus n) => (finiteGLPolynomial n).comp p) :=
  (finiteGLPolynomial n).continuous_postcomp

/-- The finite GL polynomial law in Proposition 2.17 is the actual pushforward. -/
noncomputable def finiteGLPolynomialLaw (μ : PathLaw (WPlus n)) : PathLaw LPPlus :=
  μ.map (fun p => (finiteGLPolynomial n).comp p)

theorem finiteGLPolynomialLaw_graph (μ : PathLaw (WPlus n)) :
    graphLaw (fun p q => ∀ t z, (q t).1.1 z = reversePolynomial (scaledRow (p t).1) z)
      μ (finiteGLPolynomialLaw μ) := by
  let f := fun p : Path (WPlus n) => (finiteGLPolynomial n).comp p
  have hf : Measurable f := (continuous_finiteGLPolynomial_path n).measurable
  refine ⟨f, hf, Filter.Eventually.of_forall fun _ _ _ => rfl, ?_⟩
  exact (ProbabilityMeasure.toMeasure_map (f := f) μ).symm

end GLNSpde
