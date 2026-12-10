module

public import GLNSpde.Entire.RiderValkoLimitWeak

/-! The conditional limiting Rider–Valkó SPDE on its genuine LP+ natural
filtration. Finite weak laws and their compact-open path limit stay explicit. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace GLNSpde

open Draft

noncomputable def rvLimitAugProjection : C(RVApproxState, LPPlus) := ⟨Prod.snd, continuous_snd⟩
noncomputable def rvLimitAugSection (u : ℝ) : C(LPPlus, RVApproxState) :=
  ⟨fun f => (u, f), continuous_const.prodMk continuous_id⟩

theorem rvLimitAugLaw_projection (u : ℝ) (μ : PathLaw (LPPlus)) :
    (rvLimitAugLaw u μ).map (fun p => rvLimitAugProjection.comp p) = μ := by
  apply Subtype.ext
  change ((μ : Measure (Path (LPPlus))).map (rvLimitAugPath u)).map (fun p => rvLimitAugProjection.comp p) = _
  rw [Measure.map_map rvLimitAugProjection.continuous_postcomp.measurable (continuous_rvLimitAugPath_const u).measurable]
  have he : (fun p => rvLimitAugProjection.comp (rvLimitAugPath u p)) = id := by funext p; ext t; rfl
  simp only [Function.comp_def, he, Measure.map_id]
  rfl

theorem rvLimitAugLaw_supported (u : ℝ) (μ : PathLaw (LPPlus)) :
    ∀ᵐ p ∂(rvLimitAugLaw u μ : Measure (Path RVApproxState)),
      (rvLimitAugSection u).comp (rvLimitAugProjection.comp p) = p := by
  have hm : MeasurableSet {p : Path RVApproxState |
      (rvLimitAugSection u).comp (rvLimitAugProjection.comp p) = p} :=
    (isClosed_eq ((rvLimitAugSection u).continuous_postcomp.comp rvLimitAugProjection.continuous_postcomp)
      continuous_id).measurableSet
  change ∀ᵐ p ∂(μ : Measure (Path (LPPlus))).map (rvLimitAugPath u), _
  rw [ae_map_iff (continuous_rvLimitAugPath_const u).measurable.aemeasurable hm]
  exact Eventually.of_forall fun p => ContinuousMap.ext fun t => rfl

noncomputable def rvLimitResidualPath (νpar : ℝ) (p : Path (LPPlus)) : Path Entire :=
  rvLimitAugResidualPath νpar (rvLimitAugPath 0 p)

theorem continuous_rvLimitResidualPath (νpar : ℝ) : Continuous (rvLimitResidualPath νpar) :=
  (continuous_rvLimitAugResidualPath νpar).comp (continuous_rvLimitAugPath_const 0)

theorem rvLimitResidualPath_eval (νpar : ℝ) (p : Path (LPPlus)) (t : Time) (z : ℂ) :
    (rvLimitResidualPath νpar p t).1 z = (p t).1.1 z - (p 0).1.1 z -
      timeIntegral (fun r => rvDrift νpar (p r).1.1 z) t := by
  rw [rvLimitResidualPath, rvLimitAugResidualPath_eval]
  change _ - _ - timeIntegral (fun r => rvLimitApproxDrift 0 νpar (p r).1.1 z) t = _
  simp only [rvLimitApproxDrift_zero]
  rfl

theorem rvLimitResidualPath_equation (νpar : ℝ) (p : Path (LPPlus)) (t : Time) (z : ℂ) :
    (p t).1.1 z = (p 0).1.1 z + (rvLimitResidualPath νpar p t).1 z +
      timeIntegral (fun r => rvDrift νpar (p r).1.1 z) t := by rw [rvLimitResidualPath_eval]; ring

theorem rvLimitAugSection_filtration (u : ℝ) (t : Time) :
    (pathFiltration (S := RVApproxState) t).comap (rvLimitAugPath u) ≤ pathFiltration (S := LPPlus) t :=
  pathFiltration_comap_le (S := RVApproxState) pathFiltration (rvLimitAugPath u)
    (fun r => (show Measurable[pathFiltration r] (fun p : Path (LPPlus) => (u, p r)) from
      measurable_const.prodMk (pathFiltration_measurable_eval r r le_rfl))) t

theorem rvLimitAugProjection_filtration (t : Time) :
    (pathFiltration (S := LPPlus) t).comap (fun p => rvLimitAugProjection.comp p) ≤
      pathFiltration (S := RVApproxState) t :=
  pathFiltration_comap_le pathFiltration _
    (fun r => rvLimitAugProjection.continuous.measurable.comp (pathFiltration_measurable_eval r r le_rfl)) t

theorem measurable_rvLimitResidual_eval (νpar : ℝ) (z : ℂ) (t : Time) :
    Measurable[pathFiltration t] (fun p : Path (LPPlus) => (rvLimitResidualPath νpar p t).1 z) :=
  (measurable_rvLimitAugResidual_eval νpar z t).comp (measurable_iff_comap_le.mpr (rvLimitAugSection_filtration 0 t))

theorem continuous_rvLimitResidual_path (νpar : ℝ) (z : ℂ) (p : Path (LPPlus)) :
    Continuous (fun t => (rvLimitResidualPath νpar p t).1 z) := continuous_rvLimitAugResidual_path νpar z (rvLimitAugPath 0 p)

noncomputable def rvLimitCompensatedBracket (νpar : ℝ) (z w : ℂ) (t : Time) (p : Path (LPPlus)) : ℂ :=
  rvLimitAugCompensatedBracket νpar z w t (rvLimitAugPath 0 p)

theorem rvLimitAugBracketValue_zero (z w : ℂ) (f : LPPlus) :
    rvLimitAugBracketValue z w (0, f) = covariationDensity f.1.1 z w := by
  rfl

theorem rvLimitCompensatedBracket_eval (νpar : ℝ) (z w : ℂ) (t : Time) (p : Path (LPPlus)) :
    rvLimitCompensatedBracket νpar z w t p =
      (rvLimitResidualPath νpar p t).1 z * (rvLimitResidualPath νpar p t).1 w -
        timeIntegral (fun r => covariationDensity (p r).1.1 z w) t := by
  unfold rvLimitCompensatedBracket rvLimitAugCompensatedBracket
  change _ * _ - timeIntegral (fun r => rvLimitAugBracketValue z w (0, p r)) t = _
  simp_rw [rvLimitAugBracketValue_zero]
  rfl

theorem measurable_rvLimitCompensatedBracket (νpar : ℝ) (z w : ℂ) (t : Time) :
    Measurable[pathFiltration t] (rvLimitCompensatedBracket νpar z w t) :=
  (measurable_rvLimitAugCompensatedBracket νpar z w t).comp
    (measurable_iff_comap_le.mpr (rvLimitAugSection_filtration 0 t))

theorem continuous_rvLimitCompensatedBracket_path (νpar : ℝ) (z w : ℂ) (p : Path (LPPlus)) :
    Continuous (fun t => rvLimitCompensatedBracket νpar z w t p) :=
  continuous_rvLimitAugCompensatedBracket_path νpar z w (rvLimitAugPath 0 p)

/-- Zero-inverse-rank martingale tests descend to the actual LP natural
filtration and give the exact limiting drift and complex bracket scale1. -/
theorem rvLimitSPDE_of_augmented_martingales (νpar : ℝ) (μ : PathLaw (LPPlus))
    (hM : ∀ z, isComplexLocalMartingale (rvLimitAugLaw 0 μ : Measure (Path RVApproxState)) pathFiltration
      (fun t p => (rvLimitAugResidualPath νpar p t).1 z))
    (hB : ∀ z w, isComplexLocalMartingale (rvLimitAugLaw 0 μ : Measure (Path RVApproxState)) pathFiltration
      (rvLimitAugCompensatedBracket νpar z w)) :
    solvesSPDE Subtype.val μ (rvDrift νpar) 1 := by
  let ν := rvLimitAugLaw 0 μ
  have hSup := rvLimitAugLaw_supported 0 μ
  have hRQ : ∀ᵐ p ∂(ν : Measure (Path RVApproxState)), ∀ t,
      rvLimitAugSection 0 (rvLimitAugProjection (p t)) = p t :=
    hSup.mono fun p rvLimit t => congrArg (fun q : Path RVApproxState => q t) rvLimit
  have hResidual (z : ℂ) : isComplexLocalMartingale (μ : Measure (Path (LPPlus))) pathFiltration
      (fun t p => (rvLimitResidualPath νpar p t).1 z) := by
    have hPull : isComplexLocalMartingale (ν : Measure (Path RVApproxState)) pathFiltration
        (fun t p => (rvLimitResidualPath νpar (rvLimitAugProjection.comp p) t).1 z) :=
      hp_isComplexLocalMartingale_congr (hM z)
      (fun t => (measurable_rvLimitResidual_eval νpar z t).comp
        (measurable_iff_comap_le.mpr (rvLimitAugProjection_filtration t)))
      (fun p => continuous_rvLimitResidual_path νpar z (rvLimitAugProjection.comp p))
      (hSup.mono fun p rvLimit t => by
        change (rvLimitAugResidualPath νpar p t).1 z =
          (rvLimitAugResidualPath νpar ((rvLimitAugSection 0).comp (rvLimitAugProjection.comp p)) t).1 z
        rw [rvLimit])
    have h := hp_isComplexLocalMartingale_map_of_state_retraction ν rvLimitAugProjection (rvLimitAugSection 0)
      hRQ (fun t p => (rvLimitResidualPath νpar p t).1 z) (fun t => measurable_rvLimitResidual_eval νpar z t) (continuous_rvLimitResidual_path νpar z) hPull
    change isComplexLocalMartingale ((ν.map (fun p => rvLimitAugProjection.comp p)) : Measure (Path (LPPlus))) pathFiltration _ at h
    rw [rvLimitAugLaw_projection] at h
    exact h
  have hBracket (z w : ℂ) : isComplexLocalMartingale (μ : Measure (Path (LPPlus))) pathFiltration
      (rvLimitCompensatedBracket νpar z w) := by
    have hPull : isComplexLocalMartingale (ν : Measure (Path RVApproxState)) pathFiltration
        (fun t p => rvLimitCompensatedBracket νpar z w t (rvLimitAugProjection.comp p)) :=
      hp_isComplexLocalMartingale_congr (hB z w)
      (fun t => (measurable_rvLimitCompensatedBracket νpar z w t).comp
        (measurable_iff_comap_le.mpr (rvLimitAugProjection_filtration t)))
      (fun p => continuous_rvLimitCompensatedBracket_path νpar z w (rvLimitAugProjection.comp p))
      (hSup.mono fun p rvLimit t => by
        change rvLimitAugCompensatedBracket νpar z w t p =
          rvLimitAugCompensatedBracket νpar z w t ((rvLimitAugSection 0).comp (rvLimitAugProjection.comp p))
        rw [rvLimit])
    have h := hp_isComplexLocalMartingale_map_of_state_retraction ν rvLimitAugProjection (rvLimitAugSection 0)
      hRQ (rvLimitCompensatedBracket νpar z w) (measurable_rvLimitCompensatedBracket νpar z w) (continuous_rvLimitCompensatedBracket_path νpar z w) hPull
    change isComplexLocalMartingale ((ν.map (fun p => rvLimitAugProjection.comp p)) : Measure (Path (LPPlus))) pathFiltration _ at h
    rw [rvLimitAugLaw_projection] at h
    exact h
  refine ⟨rvLimitResidualPath νpar, (continuous_rvLimitResidualPath νpar).measurable,
    Eventually.of_forall fun p t z => rvLimitResidualPath_equation νpar p t z, hResidual, ?_⟩
  intro z w
  have h := hBracket z w
  have he : rvLimitCompensatedBracket νpar z w = (fun t p =>
      (rvLimitResidualPath νpar p t).1 z * (rvLimitResidualPath νpar p t).1 w -
        timeIntegral (fun r => covariationDensity (p r).1.1 z w) t) :=
    funext fun t => funext fun p => rvLimitCompensatedBracket_eval νpar z w t p
  rw [he] at h
  simpa only [Complex.ofReal_one, one_mul] using h

/-- The Rider–Valkó branch of Theorem 1.6 of arXiv:2605.06429v1:
any supplied weak compact-open limit of the exact finite Rider–Valkó
polynomial laws solves the limiting Rider–Valkó SPDE. -/
theorem rvLimitSPDE_of_weakLimit_finiteGLPolynomialLaw (νpar : ℝ) {rank : ℕ → ℕ}
    (μN : (k : ℕ) → PathLaw (WPlus (rank k))) (hrank : ∀ k, rank k ≠ 0)
    (hRank : Tendsto (fun k => 1 / (rank k : ℝ)) atTop (𝓝 0))
    (hSDE : ∀ k, solvesSDE (μN k) (fun x i => x.1 i) (fun x i => rvItoDiffusion x.1 i)
      (fun x i => rvFiniteDrift νpar x.1 i))
    (μ : PathLaw (LPPlus))
    (hμ : Tendsto (fun k => finiteGLPolynomialLaw (μN k)) atTop (𝓝 μ)) :
    solvesSPDE Subtype.val μ (rvDrift νpar) 1 := by
  obtain ⟨hM, hB⟩ := rvLimitAugLimit_martingales νpar μN hrank hRank hSDE μ hμ
  exact rvLimitSPDE_of_augmented_martingales νpar μ hM hB

/-- The same conclusion from the supplied enhanced positive path limit and
its exact finite graph lifts, using the proved canonical homeomorphism. -/
theorem rvLimitSPDE_of_enhanced_positive_path_limit (νpar : ℝ) {rank : ℕ → ℕ}
    (μN : (k : ℕ) → PathLaw (WPlus (rank k))) (hrank : ∀ k, rank k ≠ 0)
    (hRank : Tendsto (fun k => 1 / (rank k : ℝ)) atTop (𝓝 0))
    (hSDE : ∀ k, solvesSDE (μN k) (fun x i => x.1 i) (fun x i => rvItoDiffusion x.1 i)
      (fun x i => rvFiniteDrift νpar x.1 i))
    (νN : ℕ → PathLaw UpsilonPlus) (ν : PathLaw UpsilonPlus)
    (hGraph : ∀ k, graphLaw (fun p q => ∀ t, (q t).1 = positiveEmbedding (p t).1) (μN k) (νN k))
    (hν : Tendsto νN atTop (𝓝 ν)) :
    solvesSPDE Subtype.val (positiveCanonicalPathLaw ν) (rvDrift νpar) 1 := by
  have hμ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous νN ν hν
    positiveCanonicalPathHomeomorph.continuous
  change Tendsto (fun k => positiveCanonicalPathLaw (νN k)) atTop
    (𝓝 (positiveCanonicalPathLaw ν)) at hμ
  apply rvLimitSPDE_of_weakLimit_finiteGLPolynomialLaw νpar μN hrank hRank hSDE _
  simpa only [fun k => positiveCanonicalPathLaw_of_finite_graph (hGraph k)] using hμ

/-- Source ranks k+1 need no separate inverse-rank convergence premise. -/
theorem rvLimitSPDE_of_enhanced_positive_path_limit_successor (νpar : ℝ)
    (μN : (k : ℕ) → PathLaw (WPlus (k + 1)))
    (hSDE : ∀ k, solvesSDE (μN k) (fun x i => x.1 i) (fun x i => rvItoDiffusion x.1 i)
      (fun x i => rvFiniteDrift νpar x.1 i))
    (νN : ℕ → PathLaw UpsilonPlus) (ν : PathLaw UpsilonPlus)
    (hGraph : ∀ k, graphLaw (fun p q => ∀ t, (q t).1 = positiveEmbedding (p t).1) (μN k) (νN k))
    (hν : Tendsto νN atTop (𝓝 ν)) :
    solvesSPDE Subtype.val (positiveCanonicalPathLaw ν) (rvDrift νpar) 1 := by
  apply rvLimitSPDE_of_enhanced_positive_path_limit νpar μN (fun k => Nat.succ_ne_zero k) _ hSDE νN ν hGraph hν
  simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat

end GLNSpde
