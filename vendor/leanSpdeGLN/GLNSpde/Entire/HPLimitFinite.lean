module

public import GLNSpde.Entire.HPLimitTransfer
public import GLNSpde.Entire.HPLimitResidual

/-! The exact finite Cauchy tests on the actual LP and augmented path laws.
The only stochastic input is the supplied raw finite weak SDE law. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace GLNSpde

open Draft

noncomputable def hpFiniteAugState (n : ℕ) : C(W n, HPApproxState) :=
  ⟨fun x => (1 / (n : ℝ), finiteSignedPolynomial n x),
    continuous_const.prodMk (finiteSignedPolynomial n).continuous⟩

noncomputable def hpFiniteAugRecovery (n : ℕ) : C(HPApproxState, W n) :=
  (hpFiniteRowRecovery n).comp ⟨Prod.snd, continuous_snd⟩

theorem hpFiniteAugRecovery_inverse {n : ℕ} (hn : n ≠ 0) (x : W n) :
    hpFiniteAugRecovery n (hpFiniteAugState n x) = x := hpFiniteRowRecovery_inverse hn x

theorem hpAugResidual_finite {n : ℕ} (s z : ℂ) (p : Path (W n)) (t : Time) :
    (hpAugResidualPath s ((hpFiniteAugState n).comp p) t).1 z = hpPolynomialResidual s z t p := by
  rw [hpAugResidualPath_eval]
  change reversePolynomial (scaledRow (p t).1) z - reversePolynomial (scaledRow (p 0).1) z -
    timeIntegral (fun r => hpApproxDrift (1 / (n : ℝ)) s (reversePolynomial (scaledRow (p r).1)) z) t = _
  simp_rw [hpApproxDrift_rank]
  rfl

theorem hpAugBracket_finite {n : ℕ} (z w : ℂ) (x : W n) :
    hpAugBracketValue z w (hpFiniteAugState n x) = hpPolynomialBracketValue n z w x := by
  change 2 * covariationDensity (reversePolynomial (scaledRow x.1)) z w +
    hpBracketCorrection (1 / (n : ℝ)) (reversePolynomialEntire (scaledRow x.1)) z w = _
  rw [← hp_bracketError_eq_correction]
  rfl

theorem hpAugCompensatedBracket_finite {n : ℕ} (s z w : ℂ) (p : Path (W n)) (t : Time) :
    hpAugCompensatedBracket s z w t ((hpFiniteAugState n).comp p) =
      hpPolynomialCompensatedBracket s z w t p := by
  unfold hpAugCompensatedBracket hpPolynomialCompensatedBracket
  simp_rw [hpAugResidual_finite]
  change _ - timeIntegral (fun r => hpAugBracketValue z w (hpFiniteAugState n (p r))) t = _
  simp_rw [hpAugBracket_finite]

/-- The exact finite corrected residual and bilinear bracket on the
augmented natural filtration, with the supplied finite weak law explicit. -/
theorem hpFiniteAugLaw_martingales {n : ℕ} (s : ℂ) (hn : n ≠ 0) (μ : PathLaw (W n))
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => hpFiniteDiffusion x.1 i)
      (fun x i => hpFiniteDrift s x.1 i)) :
    (∀ z, isComplexLocalMartingale
      ((μ : Measure (Path (W n))).map (fun p => (hpFiniteAugState n).comp p)) pathFiltration
      (fun t p => (hpAugResidualPath s p t).1 z)) ∧
    (∀ z w, isComplexLocalMartingale
      ((μ : Measure (Path (W n))).map (fun p => (hpFiniteAugState n).comp p)) pathFiltration
      (hpAugCompensatedBracket s z w)) := by
  obtain ⟨hM, hB⟩ := finiteHPPolynomialLaw_martingales s hn μ hSDE
  constructor
  · intro z
    apply hp_isComplexLocalMartingale_map_of_state_retraction μ (hpFiniteAugState n) (hpFiniteAugRecovery n)
      (Eventually.of_forall fun p t => hpFiniteAugRecovery_inverse hn (p t))
      _ (fun t => measurable_hpAugResidual_eval s z t)
      (continuous_hpAugResidual_path s z)
    simpa only [hpAugResidual_finite] using hM z
  · intro z w
    apply hp_isComplexLocalMartingale_map_of_state_retraction μ (hpFiniteAugState n) (hpFiniteAugRecovery n)
      (Eventually.of_forall fun p t => hpFiniteAugRecovery_inverse hn (p t))
      _ (measurable_hpAugCompensatedBracket s z w)
      (continuous_hpAugCompensatedBracket_path s z w)
    simpa only [hpAugCompensatedBracket_finite] using hB z w

/-- The finite augmented law is the constant-inverse-rank lift of the
literal finite polynomial law. -/
theorem hpFiniteAugLaw_eq {n : ℕ} (μ : PathLaw (W n)) :
    (μ.map (fun p => (hpFiniteAugState n).comp p)) =
      hpAugLaw (1 / (n : ℝ)) (finiteSignedPolynomialLaw μ) := by
  apply Subtype.ext
  change (μ : Measure (Path (W n))).map _ =
    ((μ : Measure (Path (W n))).map (fun p => (finiteSignedPolynomial n).comp p)).map (hpAugPath (1 / (n : ℝ)))
  rw [Measure.map_map (f := fun p : Path (W n) => (finiteSignedPolynomial n).comp p)
    (g := hpAugPath (1 / (n : ℝ))) (continuous_hpAugPath_const _).measurable
    (finiteSignedPolynomial n).continuous_postcomp.measurable]
  rfl

/-- The residual tests also hold directly on the finite LP path law. -/
theorem finiteSignedPolynomialLaw_martingales {n : ℕ} (s : ℂ) (hn : n ≠ 0) (μ : PathLaw (W n))
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => hpFiniteDiffusion x.1 i)
      (fun x i => hpFiniteDrift s x.1 i)) :
    (∀ z, isComplexLocalMartingale (finiteSignedPolynomialLaw μ : Measure (Path (LP (1 / 2)))) pathFiltration
      (fun t p => (hpAugResidualPath s (hpAugPath (1 / (n : ℝ)) p) t).1 z)) ∧
    (∀ z w, isComplexLocalMartingale (finiteSignedPolynomialLaw μ : Measure (Path (LP (1 / 2)))) pathFiltration
      (fun t p => hpAugCompensatedBracket s z w t (hpAugPath (1 / (n : ℝ)) p))) := by
  obtain ⟨hM, hB⟩ := finiteHPPolynomialLaw_martingales s hn μ hSDE
  have hR : ∀ᵐ p ∂(μ : Measure (Path (W n))), ∀ t,
      hpFiniteRowRecovery n (finiteSignedPolynomial n (p t)) = p t :=
    Eventually.of_forall fun p t => hpFiniteRowRecovery_inverse hn (p t)
  have ha (t : Time) :
      (pathFiltration (S := HPApproxState) t).comap (hpAugPath (1 / (n : ℝ))) ≤
        pathFiltration (S := LP (1 / 2)) t :=
    pathFiltration_comap_le (S := HPApproxState) pathFiltration (hpAugPath (1 / (n : ℝ)))
      (fun r => (show Measurable[pathFiltration r]
        (fun p : Path (LP (1 / 2)) => (1 / (n : ℝ), p r)) from
          measurable_const.prodMk (pathFiltration_measurable_eval r r le_rfl))) t
  constructor
  · intro z
    apply hp_isComplexLocalMartingale_map_of_state_retraction μ (finiteSignedPolynomial n) (hpFiniteRowRecovery n)
      hR _ (fun t => (measurable_hpAugResidual_eval s z t).comp
        (measurable_iff_comap_le.mpr (ha t)))
      (fun p => continuous_hpAugResidual_path s z (hpAugPath (1 / (n : ℝ)) p))
    change isComplexLocalMartingale (μ : Measure (Path (W n))) pathFiltration
      (fun t p => (hpAugResidualPath s ((hpFiniteAugState n).comp p) t).1 z)
    simpa only [hpAugResidual_finite] using hM z
  · intro z w
    apply hp_isComplexLocalMartingale_map_of_state_retraction μ (finiteSignedPolynomial n) (hpFiniteRowRecovery n)
      hR _ (fun t => (measurable_hpAugCompensatedBracket s z w t).comp
        (measurable_iff_comap_le.mpr (ha t)))
      (fun p => continuous_hpAugCompensatedBracket_path s z w (hpAugPath (1 / (n : ℝ)) p))
    change isComplexLocalMartingale (μ : Measure (Path (W n))) pathFiltration
      (fun t p => hpAugCompensatedBracket s z w t ((hpFiniteAugState n).comp p))
    simpa only [hpAugCompensatedBracket_finite] using hB z w

end GLNSpde
