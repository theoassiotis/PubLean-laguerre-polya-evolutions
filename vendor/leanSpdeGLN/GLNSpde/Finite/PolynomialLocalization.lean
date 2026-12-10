module

public import GLNSpde.Finite.PolynomialPath
public import GLNSpde.Entire.GLResidual
public import GLNSpde.Stochastic.AmplitudeExit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A canonical localization for the finite GL polynomial. Evaluation at
`-1` bounds every nonnegative particle, so the stopping clock is already in
the polynomial's own filtration. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Interval

namespace GLNSpde

open Draft

/-- The real evaluation at `-1` determines a bounding continuous observation. -/
noncomputable def glPolynomialObservation : C(LPPlus, ℝ) :=
  ⟨fun f => ((f.1.1 : ℂ → ℂ) (-1)).re,
    Complex.continuous_re.comp ((continuous_eval_const (-1 : ℂ)).comp
      (continuous_subtype_val.comp continuous_subtype_val))⟩

noncomputable def glPolynomialStop (k : ℕ) (p : Path LPPlus) : Time :=
  amplitudeExit (glPolynomialObservation.comp p) k

theorem isStoppingTime_glPolynomialStop (k : ℕ) :
    IsStoppingTime pathFiltration (fun p => (glPolynomialStop k p : WithTop Time)) :=
  isStoppingTime_amplitudeExit (fun p => glPolynomialObservation.comp p)
    (fun t => glPolynomialObservation.continuous.measurable.comp
      (pathFiltration_measurable_eval t t le_rfl)) k

theorem monotone_glPolynomialStop (p : Path LPPlus) : Monotone (fun k => glPolynomialStop k p) :=
  amplitudeExit_mono (glPolynomialObservation.comp p)

theorem eventually_le_glPolynomialStop (p : Path LPPlus) (T : Time) :
    ∀ᶠ k in atTop, T ≤ glPolynomialStop k p :=
  amplitudeExit_eventually_ge (glPolynomialObservation.comp p) T

private theorem row_le_observation {n : ℕ} (v : WPlus n) (i : Fin n) :
    scaledRow v.1 i ≤ ‖glPolynomialObservation (finiteGLPolynomial n v)‖ := by
  have hemi : Complex.re (reversePolynomial (scaledRow v.1) (-1)) =
      ∏ i, (1 + scaledRow v.1 i) := by
    unfold reversePolynomial
    have he : (∏ j : Fin n, (1 - (-1 : ℂ) * (scaledRow v.1 j : ℂ))) =
        ((∏ j : Fin n, (1 + scaledRow v.1 j) : ℝ) : ℂ) := by
      push_cast
      simp [sub_neg_eq_add]
    rw [he, Complex.ofReal_re]
  have hb : 1 + scaledRow v.1 i ≤ ∏ j : Fin n, (1 + scaledRow v.1 j) := by
    let f (j : Fin n) : ℝ≥0 := ⟨1 + scaledRow v.1 j, by
      have := scaledRow_nonneg v j
      linarith⟩
    have h := Finset.single_le_prod (f := f)
      (fun j _ => show (1 : ℝ) ≤ (f j : ℝ) from le_add_of_nonneg_right (scaledRow_nonneg v j))
      (Finset.mem_univ i)
    change (f i : ℝ) ≤ ∏ j, (f j : ℝ)
    rw [← NNReal.coe_prod]
    exact NNReal.coe_le_coe.mpr h
  change scaledRow v.1 i ≤ ‖(reversePolynomial (scaledRow v.1) (-1)).re‖
  rw [hemi]
  exact (le_add_of_nonneg_left zero_le_one).trans (hb.trans (Real.le_norm_self _))

private theorem scaledRow_mem_box {n : ℕ} (k : ℕ) (p : Path (WPlus n))
    (hp : 0 < glPolynomialStop k ((finiteGLPolynomial n).comp p))
    {t : Time} (ht : t ≤ glPolynomialStop k ((finiteGLPolynomial n).comp p)) :
    scaledRow (p t).1 ∈ Icc (0 : Fin n → ℝ) (fun _ => (k : ℝ)) := by
  refine ⟨scaledRow_nonneg (p t), ?_⟩
  intro i
  have hb := amplitudeExit_through
    (glPolynomialObservation.comp ((finiteGLPolynomial n).comp p)) k hp ht
  exact (row_le_observation (p t) i).trans hb

/-- On the stopped prefix, the finite polynomial residual and all of its
driver amplitudes admit deterministic bounds. These bounds also control
the product-rule amplitudes of the compensated complex bracket. -/
theorem finiteGLPolynomial_prefix_bound (n k : ℕ) (θ : ℝ) (z : ℂ) :
    ∃ C : ℝ≥0, ∀ (p : Path (WPlus n)),
      let q := (finiteGLPolynomial n).comp p
      0 < glPolynomialStop k q → ∀ t ≤ glPolynomialStop k q,
        ‖(glResidualPath θ q t).1 z‖ ≤ (C : ℝ) ∧
          ∀ j, ‖glMartingaleCoefficient (scaledRow (p t).1) j z‖ ≤ (C : ℝ) := by
  let box := Icc (0 : Fin n → ℝ) (fun _ => (k : ℝ))
  have hbox : IsCompact box := isCompact_Icc
  let g (x : Fin n → ℝ) := ‖reversePolynomial x z‖ +
    ‖glDrift θ (reversePolynomial x) z‖ + ∑ j, ‖glMartingaleCoefficient x j z‖
  have hc : Continuous g :=
    (((continuous_reversePolynomial.comp (continuous_id.prodMk continuous_const)).norm).add
      (((continuous_glDrift_reversePolynomial θ).comp (continuous_id.prodMk continuous_const)).norm)).add
    (continuous_finsetSum _ fun j _ =>
      ((continuous_glMartingaleCoefficient j).comp (continuous_id.prodMk continuous_const)).norm)
  obtain ⟨D, hD⟩ := hbox.exists_bound_of_continuousOn hc.continuousOn
  let D' : ℝ≥0 := D.toNNReal
  have hg (x : Fin n → ℝ) (hx : x ∈ box) : g x ≤ (D' : ℝ) :=
    (Real.le_norm_self _).trans ((hD x hx).trans (Real.le_coe_toNNReal _))
  have hsum (x : Fin n → ℝ) : 0 ≤ ∑ j, ‖glMartingaleCoefficient x j z‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hP (x : Fin n → ℝ) (hx : x ∈ box) : ‖reversePolynomial x z‖ ≤ (D' : ℝ) := by
    dsimp only [g] at hg
    linarith only [hg x hx, norm_nonneg (glDrift θ (reversePolynomial x) z), hsum x]
  have hDr (x : Fin n → ℝ) (hx : x ∈ box) : ‖glDrift θ (reversePolynomial x) z‖ ≤ (D' : ℝ) := by
    dsimp only [g] at hg
    linarith only [hg x hx, norm_nonneg (reversePolynomial x z), hsum x]
  have hN (x : Fin n → ℝ) (hx : x ∈ box) (j : Fin n) :
      ‖glMartingaleCoefficient x j z‖ ≤ (D' : ℝ) := by
    have h := Finset.single_le_sum (fun j _ => norm_nonneg (glMartingaleCoefficient x j z))
      (Finset.mem_univ j)
    dsimp only [g] at hg
    linarith only [hg x hx, norm_nonneg (reversePolynomial x z),
      norm_nonneg (glDrift θ (reversePolynomial x) z), h]
  refine ⟨(2 + (k : ℝ≥0)) * D', ?_⟩
  intro p
  dsimp only
  intro hp t ht
  let q := (finiteGLPolynomial n).comp p
  have hx (s : Time) (hs : s ≤ t) : scaledRow (p s).1 ∈ box :=
    scaledRow_mem_box k p hp (hs.trans ht)
  have heval (s : Time) : ((q s).1.1 : ℂ → ℂ) = reversePolynomial (scaledRow (p s).1) := rfl
  have hI : ‖timeIntegral (fun r => glDrift θ (q r).1.1 z) t‖ ≤ (t : ℝ) * (D' : ℝ) := by
    unfold timeIntegral
    have hb : ∀ r ∈ Ι (0 : ℝ) (t : ℝ), ‖glDrift θ (q r.toNNReal).1.1 z‖ ≤ (D' : ℝ) := by
      intro r hr
      rw [uIoc_of_le t.coe_nonneg] at hr
      rw [heval]
      exact hDr _ (hx _ (Real.toNNReal_le_iff_le_coe.mpr hr.2))
    simpa only [sub_zero, abs_of_nonneg t.coe_nonneg, mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  have ht' : (t : ℝ) ≤ (k : ℝ) := by
    have h := ht.trans (amplitudeExit_le (glPolynomialObservation.comp q) k)
    exact_mod_cast h
  have hDle : (D' : ℝ) ≤ (↑((2 + (k : ℝ≥0)) * D') : ℝ) := by
    push_cast
    nlinarith [D'.coe_nonneg, Nat.cast_nonneg (α := ℝ) k]
  constructor
  · change ‖(glResidualPath θ q t).1 z‖ ≤ _
    rw [glResidualPath_eval]
    calc
      _ ≤ ‖(q t).1.1 z - (q 0).1.1 z‖ + ‖timeIntegral (fun r => glDrift θ (q r).1.1 z) t‖ :=
        norm_sub_le _ _
      _ ≤ (D' : ℝ) + (D' : ℝ) + (t : ℝ) * (D' : ℝ) :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add (hP _ (hx _ le_rfl))
          (hP _ (hx _ bot_le)))) hI
      _ ≤ _ := by
        push_cast
        have hmul := mul_le_mul_of_nonneg_right ht' D'.coe_nonneg
        linarith only [hmul]
  · exact fun j => (hN _ (hx _ le_rfl) j).trans hDle

end GLNSpde
