module

public import GLNSpde.Entire.HPLimitTransfer
public import GLNSpde.Entire.RiderValkoLimitResidual

/-! The exact finite Rider–Valkó tests on the actual LP and augmented path laws.
The only stochastic input is the supplied raw finite weak SDE law. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace GLNSpde

open Draft

/-- Recover the finite raw positive row from its canonical LP+ parameters. -/
noncomputable def rvLimitFiniteRowRecovery (n : ℕ) : C(LPPlus, WPlus n) where
  toFun f := ⟨fun i => (n : ℝ) * (positiveCanonicalHomeomorph.symm f).1.1 i,
    (fun i j hij => mul_le_mul_of_nonneg_left ((positiveCanonicalHomeomorph.symm f).2.1.1 hij) (Nat.cast_nonneg n)),
    (fun i => mul_nonneg (Nat.cast_nonneg n) ((positiveCanonicalHomeomorph.symm f).2.1.2 i))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hc : Continuous (fun v : UpsilonPlus => v.1.1 i) :=
      (continuous_apply (i : ℕ)).comp (continuous_fst.comp continuous_subtype_val)
    exact continuous_const.mul (hc.comp positiveCanonicalHomeomorph.symm.continuous)

theorem rvLimitFiniteRowRecovery_inverse {n : ℕ} (hn : n ≠ 0) (x : WPlus n) :
    rvLimitFiniteRowRecovery n (finiteGLPolynomial n x) = x := by
  have hP : finiteGLPolynomial n x = positiveCanonicalHomeomorph
      (finitePositiveState ⟨scaledRow x.1, scaledRow_antitone x, scaledRow_nonneg x⟩) := by
    ext z
    change reversePolynomial (scaledRow x.1) z = _
    rw [positiveCanonicalHomeomorph_apply, positiveProduct_finitePositiveState]
  apply Subtype.ext
  ext i
  rw [hP]
  change (n : ℝ) * (positiveCanonicalHomeomorph.symm (positiveCanonicalHomeomorph
    (finitePositiveState ⟨scaledRow x.1, scaledRow_antitone x, scaledRow_nonneg x⟩))).1.1 i = x.1 i
  rw [Homeomorph.symm_apply_apply]
  change (n : ℝ) * zeroPad (scaledRow x.1) i = x.1 i
  rw [zeroPad, dite_eq_left i.isLt]
  unfold scaledRow
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

noncomputable def rvLimitFiniteAugState (n : ℕ) : C(WPlus n, RVApproxState) :=
  ⟨fun x => (1 / (n : ℝ), finiteGLPolynomial n x),
    continuous_const.prodMk (finiteGLPolynomial n).continuous⟩

noncomputable def rvLimitFiniteAugRecovery (n : ℕ) : C(RVApproxState, WPlus n) :=
  (rvLimitFiniteRowRecovery n).comp ⟨Prod.snd, continuous_snd⟩

theorem rvLimitFiniteAugRecovery_inverse {n : ℕ} (hn : n ≠ 0) (x : WPlus n) :
    rvLimitFiniteAugRecovery n (rvLimitFiniteAugState n x) = x := rvLimitFiniteRowRecovery_inverse hn x

theorem rvLimitAugResidual_finite {n : ℕ} (ν : ℝ) (z : ℂ) (p : Path (WPlus n)) (t : Time) :
    (rvLimitAugResidualPath ν ((rvLimitFiniteAugState n).comp p) t).1 z = rvItoPolynomialResidual ν z t p := by
  rw [rvLimitAugResidualPath_eval]
  change reversePolynomial (scaledRow (p t).1) z - reversePolynomial (scaledRow (p 0).1) z -
    timeIntegral (fun r => rvLimitApproxDrift (1 / (n : ℝ)) ν (reversePolynomial (scaledRow (p r).1)) z) t = _
  simp_rw [rvLimitApproxDrift_rank]
  rfl

theorem rvLimitAugBracket_finite {n : ℕ} (z w : ℂ) (x : WPlus n) :
    rvLimitAugBracketValue z w (rvLimitFiniteAugState n x) = rvItoPolynomialBracketValue n z w x := rfl

theorem rvLimitAugCompensatedBracket_finite {n : ℕ} (ν : ℝ) (z w : ℂ) (p : Path (WPlus n)) (t : Time) :
    rvLimitAugCompensatedBracket ν z w t ((rvLimitFiniteAugState n).comp p) =
      rvItoPolynomialCompensatedBracket ν z w t p := by
  unfold rvLimitAugCompensatedBracket rvItoPolynomialCompensatedBracket
  simp_rw [rvLimitAugResidual_finite]
  change _ - timeIntegral (fun r => rvLimitAugBracketValue z w (rvLimitFiniteAugState n (p r))) t = _
  simp_rw [rvLimitAugBracket_finite]

/-- The exact finite residual and bilinear bracket on the
augmented natural filtration, with the supplied finite weak law explicit. -/
theorem rvLimitFiniteAugLaw_martingales {n : ℕ} (ν : ℝ) (hn : n ≠ 0) (μ : PathLaw (WPlus n))
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => rvItoDiffusion x.1 i)
      (fun x i => rvFiniteDrift ν x.1 i)) :
    (∀ z, isComplexLocalMartingale
      ((μ : Measure (Path (WPlus n))).map (fun p => (rvLimitFiniteAugState n).comp p)) pathFiltration
      (fun t p => (rvLimitAugResidualPath ν p t).1 z)) ∧
    (∀ z w, isComplexLocalMartingale
      ((μ : Measure (Path (WPlus n))).map (fun p => (rvLimitFiniteAugState n).comp p)) pathFiltration
      (rvLimitAugCompensatedBracket ν z w)) := by
  obtain ⟨hM, hB⟩ := finiteRVPolynomialLaw_martingales ν hn μ hSDE
  constructor
  · intro z
    apply hp_isComplexLocalMartingale_map_of_state_retraction μ (rvLimitFiniteAugState n) (rvLimitFiniteAugRecovery n)
      (Eventually.of_forall fun p t => rvLimitFiniteAugRecovery_inverse hn (p t))
      _ (fun t => measurable_rvLimitAugResidual_eval ν z t)
      (continuous_rvLimitAugResidual_path ν z)
    simpa only [rvLimitAugResidual_finite] using hM z
  · intro z w
    apply hp_isComplexLocalMartingale_map_of_state_retraction μ (rvLimitFiniteAugState n) (rvLimitFiniteAugRecovery n)
      (Eventually.of_forall fun p t => rvLimitFiniteAugRecovery_inverse hn (p t))
      _ (measurable_rvLimitAugCompensatedBracket ν z w)
      (continuous_rvLimitAugCompensatedBracket_path ν z w)
    simpa only [rvLimitAugCompensatedBracket_finite] using hB z w

/-- The finite augmented law is the constant-inverse-rank lift of the
literal finite polynomial law. -/
theorem rvLimitFiniteAugLaw_eq {n : ℕ} (μ : PathLaw (WPlus n)) :
    (μ.map (fun p => (rvLimitFiniteAugState n).comp p)) =
      rvLimitAugLaw (1 / (n : ℝ)) (finiteGLPolynomialLaw μ) := by
  apply Subtype.ext
  change (μ : Measure (Path (WPlus n))).map _ =
    ((μ : Measure (Path (WPlus n))).map (fun p => (finiteGLPolynomial n).comp p)).map (rvLimitAugPath (1 / (n : ℝ)))
  rw [Measure.map_map (f := fun p : Path (WPlus n) => (finiteGLPolynomial n).comp p)
    (g := rvLimitAugPath (1 / (n : ℝ))) (continuous_rvLimitAugPath_const _).measurable
    (finiteGLPolynomial n).continuous_postcomp.measurable]
  rfl

/-- The residual tests also hold directly on the finite LP path law. -/
theorem finiteRVPolynomialLaw_pushed_martingales {n : ℕ} (ν : ℝ) (hn : n ≠ 0) (μ : PathLaw (WPlus n))
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => rvItoDiffusion x.1 i)
      (fun x i => rvFiniteDrift ν x.1 i)) :
    (∀ z, isComplexLocalMartingale (finiteGLPolynomialLaw μ : Measure (Path (LPPlus))) pathFiltration
      (fun t p => (rvLimitAugResidualPath ν (rvLimitAugPath (1 / (n : ℝ)) p) t).1 z)) ∧
    (∀ z w, isComplexLocalMartingale (finiteGLPolynomialLaw μ : Measure (Path (LPPlus))) pathFiltration
      (fun t p => rvLimitAugCompensatedBracket ν z w t (rvLimitAugPath (1 / (n : ℝ)) p))) := by
  obtain ⟨hM, hB⟩ := finiteRVPolynomialLaw_martingales ν hn μ hSDE
  have hR : ∀ᵐ p ∂(μ : Measure (Path (WPlus n))), ∀ t,
      rvLimitFiniteRowRecovery n (finiteGLPolynomial n (p t)) = p t :=
    Eventually.of_forall fun p t => rvLimitFiniteRowRecovery_inverse hn (p t)
  have ha (t : Time) :
      (pathFiltration (S := RVApproxState) t).comap (rvLimitAugPath (1 / (n : ℝ))) ≤
        pathFiltration (S := LPPlus) t :=
    pathFiltration_comap_le (S := RVApproxState) pathFiltration (rvLimitAugPath (1 / (n : ℝ)))
      (fun r => (show Measurable[pathFiltration r]
        (fun p : Path (LPPlus) => (1 / (n : ℝ), p r)) from
          measurable_const.prodMk (pathFiltration_measurable_eval r r le_rfl))) t
  constructor
  · intro z
    apply hp_isComplexLocalMartingale_map_of_state_retraction μ (finiteGLPolynomial n) (rvLimitFiniteRowRecovery n)
      hR _ (fun t => (measurable_rvLimitAugResidual_eval ν z t).comp
        (measurable_iff_comap_le.mpr (ha t)))
      (fun p => continuous_rvLimitAugResidual_path ν z (rvLimitAugPath (1 / (n : ℝ)) p))
    change isComplexLocalMartingale (μ : Measure (Path (WPlus n))) pathFiltration
      (fun t p => (rvLimitAugResidualPath ν ((rvLimitFiniteAugState n).comp p) t).1 z)
    simpa only [rvLimitAugResidual_finite] using hM z
  · intro z w
    apply hp_isComplexLocalMartingale_map_of_state_retraction μ (finiteGLPolynomial n) (rvLimitFiniteRowRecovery n)
      hR _ (fun t => (measurable_rvLimitAugCompensatedBracket ν z w t).comp
        (measurable_iff_comap_le.mpr (ha t)))
      (fun p => continuous_rvLimitAugCompensatedBracket_path ν z w (rvLimitAugPath (1 / (n : ℝ)) p))
    change isComplexLocalMartingale (μ : Measure (Path (WPlus n))) pathFiltration
      (fun t p => rvLimitAugCompensatedBracket ν z w t ((rvLimitFiniteAugState n).comp p))
    simpa only [rvLimitAugCompensatedBracket_finite] using hB z w

end GLNSpde
