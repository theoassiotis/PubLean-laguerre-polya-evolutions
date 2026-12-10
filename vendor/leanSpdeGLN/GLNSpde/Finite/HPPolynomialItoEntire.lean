module

public import GLNSpde.Finite.HPPolynomialItoLaw

/-! The entire-valued continuous local-martingale residual in the corrected
finite Cauchy equation, Proposition 3.1 of arXiv:2605.06429v1. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace GLNSpde

open Draft



noncomputable def finiteHPDriftEntire (n : ℕ) (s : ℂ) (f : Entire) : Entire := by
  have hf : Differentiable ℂ (f.1 : ℂ → ℂ) := f.2
  have hd : Differentiable ℂ (deriv f.1) := (entireDeriv f).2
  have hdd : Differentiable ℂ (deriv (deriv f.1)) := (entireDeriv (entireDeriv f)).2
  have h : Differentiable ℂ (finiteHPDriftProposed n s f.1) := by
    unfold finiteHPDriftProposed hpDrift deriv₂
    fun_prop
  exact ⟨⟨finiteHPDriftProposed n s f.1, h.continuous⟩, h⟩

theorem continuous_finiteHPDriftEntire (n : ℕ) (s : ℂ) : Continuous (finiteHPDriftEntire n s) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Entire × ℂ => finiteHPDriftProposed n s p.1.1 p.2)
  have h₀ := continuous_entire_eval
  have h₁ : Continuous (fun p : Entire × ℂ => deriv p.1.1 p.2) :=
    continuous_entire_eval.comp ((continuous_entireDeriv.comp continuous_fst).prodMk continuous_snd)
  have h₂ : Continuous (fun p : Entire × ℂ => deriv (deriv p.1.1) p.2) :=
    continuous_entire_eval.comp (((continuous_entireDeriv.comp continuous_entireDeriv).comp
      continuous_fst).prodMk continuous_snd)
  unfold finiteHPDriftProposed hpDrift deriv₂
  fun_prop

/-- The finite signed row gives its literal rank-scaled entire polynomial. -/
noncomputable def hpPolynomialEntireValue (n : ℕ) : C(W n, Entire) where
  toFun x := reversePolynomialEntire (scaledRow x.1)
  continuous_toFun := continuous_reversePolynomialEntire.comp
    (continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).div_const _)

noncomputable def hpPolynomialEntireDriftPath {n : ℕ} (s : ℂ) (p : Path (W n)) : Path Entire :=
  (⟨finiteHPDriftEntire n s, continuous_finiteHPDriftEntire n s⟩ : C(Entire, Entire)).comp
    ((hpPolynomialEntireValue n).comp p)

theorem continuous_hpPolynomialEntireDriftPath {n : ℕ} (s : ℂ) :
    Continuous (hpPolynomialEntireDriftPath (n := n) s) :=
  ContinuousMap.continuous_postcomp _ |>.comp (ContinuousMap.continuous_postcomp _)

/-- The finite Cauchy martingale as an entire function at each time. -/
noncomputable def hpPolynomialResidualAt {n : ℕ} (s : ℂ) (p : Path (W n)) (t : Time) : Entire := by
  let a := hpPolynomialEntireValue n (p t)
  let b := hpPolynomialEntireValue n (p 0)
  let q := entireTimeIntegral (hpPolynomialEntireDriftPath s p) t
  have hd : Differentiable ℂ (fun z => a.1 z - b.1 z - q.1 z) := (a.2.sub b.2).sub q.2
  exact ⟨⟨_, hd.continuous⟩, hd⟩

theorem hpPolynomialResidualAt_eval {n : ℕ} (s z : ℂ) (p : Path (W n)) (t : Time) :
    (hpPolynomialResidualAt s p t).1 z = hpPolynomialResidual s z t p := rfl

theorem continuous_hpPolynomialResidualAt {n : ℕ} (s : ℂ) :
    Continuous (fun q : Path (W n) × Time => hpPolynomialResidualAt s q.1 q.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun q : Path (W n) × Time =>
    (hpPolynomialEntireValue n (q.1 q.2)).1 - (hpPolynomialEntireValue n (q.1 0)).1 -
      (entireTimeIntegral (hpPolynomialEntireDriftPath s q.1) q.2).1)
  have he (g : Path (W n) × Time → Time) (hg : Continuous g) :
      Continuous (fun q : Path (W n) × Time => (hpPolynomialEntireValue n (q.1 (g q))).1) :=
    continuous_subtype_val.comp ((hpPolynomialEntireValue n).continuous.comp
      (continuous_eval.comp (continuous_fst.prodMk hg)))
  have hi : Continuous (fun q : Path (W n) × Time =>
      (entireTimeIntegral (hpPolynomialEntireDriftPath s q.1) q.2).1) :=
    continuous_subtype_val.comp (continuous_entireTimeIntegral.comp
      (((continuous_hpPolynomialEntireDriftPath s).comp continuous_fst).prodMk continuous_snd))
  exact ((he _ continuous_snd).sub (he _ continuous_const)).sub hi

/-- A single continuous entire-valued path realizes all spectral residuals. -/
noncomputable def hpPolynomialResidualPath {n : ℕ} (s : ℂ) (p : Path (W n)) : Path Entire :=
  ⟨hpPolynomialResidualAt s p,
    Continuous.comp (g := fun q : Path (W n) × Time => hpPolynomialResidualAt s q.1 q.2)
      (f := fun t : Time => (p, t)) (continuous_hpPolynomialResidualAt s)
      (continuous_const.prodMk continuous_id)⟩

theorem continuous_hpPolynomialResidualPath {n : ℕ} (s : ℂ) :
    Continuous (hpPolynomialResidualPath (n := n) s) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_hpPolynomialResidualAt s)

theorem hpPolynomialResidualPath_eval {n : ℕ} (s z : ℂ) (p : Path (W n)) (t : Time) :
    (hpPolynomialResidualPath s p t).1 z = hpPolynomialResidual s z t p := rfl

/-- Equation (61) holds for every path, time, and spectral argument with
this canonical entire-valued residual. Its martingale assertions use the
finite Cauchy weak law in the next theorem. -/
theorem hpPolynomialResidualPath_equation {n : ℕ} (s : ℂ) (p : Path (W n)) (t : Time) (z : ℂ) :
    reversePolynomial (scaledRow (p t).1) z = reversePolynomial (scaledRow (p 0).1) z +
      (hpPolynomialResidualPath s p t).1 z +
        timeIntegral (fun r => finiteHPDriftProposed n s (reversePolynomial (scaledRow (p r).1)) z) t := by
  rw [hpPolynomialResidualPath_eval]
  unfold hpPolynomialResidual hpPolynomialValue hpPolynomialDriftValue
  simp only [ContinuousMap.coe_mk]
  ring

/-- The actual finite Cauchy law has a continuous entire-valued residual,
with the corrected finite drift and the corrected bilinear bracket on
its natural particle filtration. Initial ties require no extra hypothesis. -/
theorem finiteHPPolynomialLaw_entire_martingales {n : ℕ} (s : ℂ) (hn : n ≠ 0) (μ : PathLaw (W n))
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => hpFiniteDiffusion x.1 i)
      (fun x i => hpFiniteDrift s x.1 i)) :
    Measurable (hpPolynomialResidualPath (n := n) s) ∧
      (∀ (p : Path (W n)) (t : Time) (z : ℂ), reversePolynomial (scaledRow (p t).1) z = reversePolynomial (scaledRow (p 0).1) z +
        (hpPolynomialResidualPath s p t).1 z +
          timeIntegral (fun r => finiteHPDriftProposed n s (reversePolynomial (scaledRow (p r).1)) z) t) ∧
      (∀ z, isComplexLocalMartingale (μ : Measure (Path (W n))) pathFiltration
        (fun t p => (hpPolynomialResidualPath s p t).1 z)) ∧
      (∀ z w, isComplexLocalMartingale (μ : Measure (Path (W n))) pathFiltration
        (fun t p => (hpPolynomialResidualPath s p t).1 z * (hpPolynomialResidualPath s p t).1 w -
          timeIntegral (fun r => 2 * covariationDensity (reversePolynomial (scaledRow (p r).1)) z w +
            finiteHPBracketError (scaledRow (p r).1) z w) t)) := by
  obtain ⟨hM, hBracket⟩ := finiteHPPolynomialLaw_martingales s hn μ hSDE
  refine ⟨(continuous_hpPolynomialResidualPath s).measurable,
    hpPolynomialResidualPath_equation s, ?_, ?_⟩
  · simpa only [hpPolynomialResidualPath_eval] using hM
  · intro z w
    change isComplexLocalMartingale (μ : Measure (Path (W n))) pathFiltration
      (hpPolynomialCompensatedBracket s z w)
    exact hBracket z w

end GLNSpde
