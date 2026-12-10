module

public import GLNSpde.Entire.HPLimitWeak

/-! The conditional limiting Cauchy SPDE on its genuine signed LP natural
filtration. Finite weak laws and their compact-open path limit stay explicit. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace GLNSpde

open Draft

noncomputable def hpAugProjection : C(HPApproxState, LP (1 / 2)) := ⟨Prod.snd, continuous_snd⟩
noncomputable def hpAugSection (u : ℝ) : C(LP (1 / 2), HPApproxState) :=
  ⟨fun f => (u, f), continuous_const.prodMk continuous_id⟩

theorem hpAugLaw_projection (u : ℝ) (μ : PathLaw (LP (1 / 2))) :
    (hpAugLaw u μ).map (fun p => hpAugProjection.comp p) = μ := by
  apply Subtype.ext
  change ((μ : Measure (Path (LP (1 / 2)))).map (hpAugPath u)).map (fun p => hpAugProjection.comp p) = _
  rw [Measure.map_map hpAugProjection.continuous_postcomp.measurable (continuous_hpAugPath_const u).measurable]
  have he : (fun p => hpAugProjection.comp (hpAugPath u p)) = id := by funext p; ext t; rfl
  simp only [Function.comp_def, he, Measure.map_id]
  rfl

theorem hpAugLaw_supported (u : ℝ) (μ : PathLaw (LP (1 / 2))) :
    ∀ᵐ p ∂(hpAugLaw u μ : Measure (Path HPApproxState)),
      (hpAugSection u).comp (hpAugProjection.comp p) = p := by
  have hm : MeasurableSet {p : Path HPApproxState |
      (hpAugSection u).comp (hpAugProjection.comp p) = p} :=
    (isClosed_eq ((hpAugSection u).continuous_postcomp.comp hpAugProjection.continuous_postcomp)
      continuous_id).measurableSet
  change ∀ᵐ p ∂(μ : Measure (Path (LP (1 / 2)))).map (hpAugPath u), _
  rw [ae_map_iff (continuous_hpAugPath_const u).measurable.aemeasurable hm]
  exact Eventually.of_forall fun p => ContinuousMap.ext fun t => rfl

noncomputable def hpResidualPath (s : ℂ) (p : Path (LP (1 / 2))) : Path Entire :=
  hpAugResidualPath s (hpAugPath 0 p)

theorem continuous_hpResidualPath (s : ℂ) : Continuous (hpResidualPath s) :=
  (continuous_hpAugResidualPath s).comp (continuous_hpAugPath_const 0)

theorem hpResidualPath_eval (s : ℂ) (p : Path (LP (1 / 2))) (t : Time) (z : ℂ) :
    (hpResidualPath s p t).1 z = (p t).1.1 z - (p 0).1.1 z -
      timeIntegral (fun r => hpDrift s (p r).1.1 z) t := by
  rw [hpResidualPath, hpAugResidualPath_eval]
  change _ - _ - timeIntegral (fun r => hpApproxDrift 0 s (p r).1.1 z) t = _
  simp only [hpApproxDrift_zero]
  rfl

theorem hpResidualPath_equation (s : ℂ) (p : Path (LP (1 / 2))) (t : Time) (z : ℂ) :
    (p t).1.1 z = (p 0).1.1 z + (hpResidualPath s p t).1 z +
      timeIntegral (fun r => hpDrift s (p r).1.1 z) t := by rw [hpResidualPath_eval]; ring

theorem hpAugSection_filtration (u : ℝ) (t : Time) :
    (pathFiltration (S := HPApproxState) t).comap (hpAugPath u) ≤ pathFiltration (S := LP (1 / 2)) t :=
  pathFiltration_comap_le (S := HPApproxState) pathFiltration (hpAugPath u)
    (fun r => (show Measurable[pathFiltration r] (fun p : Path (LP (1 / 2)) => (u, p r)) from
      measurable_const.prodMk (pathFiltration_measurable_eval r r le_rfl))) t

theorem hpAugProjection_filtration (t : Time) :
    (pathFiltration (S := LP (1 / 2)) t).comap (fun p => hpAugProjection.comp p) ≤
      pathFiltration (S := HPApproxState) t :=
  pathFiltration_comap_le pathFiltration _
    (fun r => hpAugProjection.continuous.measurable.comp (pathFiltration_measurable_eval r r le_rfl)) t

theorem measurable_hpResidual_eval (s z : ℂ) (t : Time) :
    Measurable[pathFiltration t] (fun p : Path (LP (1 / 2)) => (hpResidualPath s p t).1 z) :=
  (measurable_hpAugResidual_eval s z t).comp (measurable_iff_comap_le.mpr (hpAugSection_filtration 0 t))

theorem continuous_hpResidual_path (s z : ℂ) (p : Path (LP (1 / 2))) :
    Continuous (fun t => (hpResidualPath s p t).1 z) := continuous_hpAugResidual_path s z (hpAugPath 0 p)

noncomputable def hpCompensatedBracket (s z w : ℂ) (t : Time) (p : Path (LP (1 / 2))) : ℂ :=
  hpAugCompensatedBracket s z w t (hpAugPath 0 p)

theorem hpAugBracketValue_zero (z w : ℂ) (f : LP (1 / 2)) :
    hpAugBracketValue z w (0, f) = 2 * covariationDensity f.1.1 z w := by
  simp [hpAugBracketValue, hpBracketCorrection]

theorem hpCompensatedBracket_eval (s z w : ℂ) (t : Time) (p : Path (LP (1 / 2))) :
    hpCompensatedBracket s z w t p =
      (hpResidualPath s p t).1 z * (hpResidualPath s p t).1 w -
        timeIntegral (fun r => 2 * covariationDensity (p r).1.1 z w) t := by
  unfold hpCompensatedBracket hpAugCompensatedBracket
  change _ * _ - timeIntegral (fun r => hpAugBracketValue z w (0, p r)) t = _
  simp_rw [hpAugBracketValue_zero]
  rfl

theorem measurable_hpCompensatedBracket (s z w : ℂ) (t : Time) :
    Measurable[pathFiltration t] (hpCompensatedBracket s z w t) :=
  (measurable_hpAugCompensatedBracket s z w t).comp
    (measurable_iff_comap_le.mpr (hpAugSection_filtration 0 t))

theorem continuous_hpCompensatedBracket_path (s z w : ℂ) (p : Path (LP (1 / 2))) :
    Continuous (fun t => hpCompensatedBracket s z w t p) :=
  continuous_hpAugCompensatedBracket_path s z w (hpAugPath 0 p)

/-- Zero-inverse-rank martingale tests descend to the actual LP natural
filtration and give the exact limiting drift and complex bracket scale2. -/
theorem hpSPDE_of_augmented_martingales (s : ℂ) (μ : PathLaw (LP (1 / 2)))
    (hM : ∀ z, isComplexLocalMartingale (hpAugLaw 0 μ : Measure (Path HPApproxState)) pathFiltration
      (fun t p => (hpAugResidualPath s p t).1 z))
    (hB : ∀ z w, isComplexLocalMartingale (hpAugLaw 0 μ : Measure (Path HPApproxState)) pathFiltration
      (hpAugCompensatedBracket s z w)) :
    solvesSPDE Subtype.val μ (hpDrift s) 2 := by
  let ν := hpAugLaw 0 μ
  have hSup := hpAugLaw_supported 0 μ
  have hRQ : ∀ᵐ p ∂(ν : Measure (Path HPApproxState)), ∀ t,
      hpAugSection 0 (hpAugProjection (p t)) = p t :=
    hSup.mono fun p hp t => congrArg (fun q : Path HPApproxState => q t) hp
  have hResidual (z : ℂ) : isComplexLocalMartingale (μ : Measure (Path (LP (1 / 2)))) pathFiltration
      (fun t p => (hpResidualPath s p t).1 z) := by
    have hPull : isComplexLocalMartingale (ν : Measure (Path HPApproxState)) pathFiltration
        (fun t p => (hpResidualPath s (hpAugProjection.comp p) t).1 z) :=
      hp_isComplexLocalMartingale_congr (hM z)
      (fun t => (measurable_hpResidual_eval s z t).comp
        (measurable_iff_comap_le.mpr (hpAugProjection_filtration t)))
      (fun p => continuous_hpResidual_path s z (hpAugProjection.comp p))
      (hSup.mono fun p hp t => by
        change (hpAugResidualPath s p t).1 z =
          (hpAugResidualPath s ((hpAugSection 0).comp (hpAugProjection.comp p)) t).1 z
        rw [hp])
    have h := hp_isComplexLocalMartingale_map_of_state_retraction ν hpAugProjection (hpAugSection 0)
      hRQ (fun t p => (hpResidualPath s p t).1 z) (fun t => measurable_hpResidual_eval s z t) (continuous_hpResidual_path s z) hPull
    change isComplexLocalMartingale ((ν.map (fun p => hpAugProjection.comp p)) : Measure (Path (LP (1 / 2)))) pathFiltration _ at h
    rw [hpAugLaw_projection] at h
    exact h
  have hBracket (z w : ℂ) : isComplexLocalMartingale (μ : Measure (Path (LP (1 / 2)))) pathFiltration
      (hpCompensatedBracket s z w) := by
    have hPull : isComplexLocalMartingale (ν : Measure (Path HPApproxState)) pathFiltration
        (fun t p => hpCompensatedBracket s z w t (hpAugProjection.comp p)) :=
      hp_isComplexLocalMartingale_congr (hB z w)
      (fun t => (measurable_hpCompensatedBracket s z w t).comp
        (measurable_iff_comap_le.mpr (hpAugProjection_filtration t)))
      (fun p => continuous_hpCompensatedBracket_path s z w (hpAugProjection.comp p))
      (hSup.mono fun p hp t => by
        change hpAugCompensatedBracket s z w t p =
          hpAugCompensatedBracket s z w t ((hpAugSection 0).comp (hpAugProjection.comp p))
        rw [hp])
    have h := hp_isComplexLocalMartingale_map_of_state_retraction ν hpAugProjection (hpAugSection 0)
      hRQ (hpCompensatedBracket s z w) (measurable_hpCompensatedBracket s z w) (continuous_hpCompensatedBracket_path s z w) hPull
    change isComplexLocalMartingale ((ν.map (fun p => hpAugProjection.comp p)) : Measure (Path (LP (1 / 2)))) pathFiltration _ at h
    rw [hpAugLaw_projection] at h
    exact h
  refine ⟨hpResidualPath s, (continuous_hpResidualPath s).measurable,
    Eventually.of_forall fun p t z => hpResidualPath_equation s p t z, hResidual, ?_⟩
  intro z w
  have h := hBracket z w
  have he : hpCompensatedBracket s z w = (fun t p =>
      (hpResidualPath s p t).1 z * (hpResidualPath s p t).1 w -
        timeIntegral (fun r => 2 * covariationDensity (p r).1.1 z w) t) :=
    funext fun t => funext fun p => hpCompensatedBracket_eval s z w t p
  rw [he] at h
  simpa only [Complex.ofReal_ofNat] using h

/-- The passage to the limiting Cauchy SPDE in §3.2 of arXiv:2605.06429v1,
after the finite Itô calculation of Proposition 3.1. -/
theorem hpSPDE_of_weakLimit_finiteSignedPolynomialLaw (s : ℂ) {rank : ℕ → ℕ}
    (μN : (k : ℕ) → PathLaw (W (rank k))) (hrank : ∀ k, rank k ≠ 0)
    (hRank : Tendsto (fun k => 1 / (rank k : ℝ)) atTop (𝓝 0))
    (hSDE : ∀ k, solvesSDE (μN k) (fun x i => x.1 i) (fun x i => hpFiniteDiffusion x.1 i)
      (fun x i => hpFiniteDrift s x.1 i))
    (μ : PathLaw (LP (1 / 2)))
    (hμ : Tendsto (fun k => finiteSignedPolynomialLaw (μN k)) atTop (𝓝 μ)) :
    solvesSPDE Subtype.val μ (hpDrift s) 2 := by
  obtain ⟨hM, hB⟩ := hpAugLimit_martingales s μN hrank hRank hSDE μ hμ
  exact hpSPDE_of_augmented_martingales s μ hM hB

/-- The same conclusion from the supplied enhanced signed path limit and
its exact finite graph lifts, using the proved canonical homeomorphism. -/
theorem hpSPDE_of_enhanced_signed_path_limit (s : ℂ) {rank : ℕ → ℕ}
    (μN : (k : ℕ) → PathLaw (W (rank k))) (hrank : ∀ k, rank k ≠ 0)
    (hRank : Tendsto (fun k => 1 / (rank k : ℝ)) atTop (𝓝 0))
    (hSDE : ∀ k, solvesSDE (μN k) (fun x i => x.1 i) (fun x i => hpFiniteDiffusion x.1 i)
      (fun x i => hpFiniteDrift s x.1 i))
    (νN : ℕ → PathLaw Upsilon) (ν : PathLaw Upsilon)
    (hGraph : ∀ k, graphLaw (fun p q => ∀ t, (q t).1 = signedEmbedding (p t).1) (μN k) (νN k))
    (hν : Tendsto νN atTop (𝓝 ν)) :
    solvesSPDE Subtype.val (signedCanonicalPathLaw ν) (hpDrift s) 2 :=
  hpSPDE_of_weakLimit_finiteSignedPolynomialLaw s μN hrank hRank hSDE _
    ((finiteSignedPolynomialLaw_tendsto_iff_enhanced μN νN ν hGraph).mpr hν)

/-- Source ranks k+1 need no separate inverse-rank convergence premise. -/
theorem hpSPDE_of_enhanced_signed_path_limit_successor (s : ℂ)
    (μN : (k : ℕ) → PathLaw (W (k + 1)))
    (hSDE : ∀ k, solvesSDE (μN k) (fun x i => x.1 i) (fun x i => hpFiniteDiffusion x.1 i)
      (fun x i => hpFiniteDrift s x.1 i))
    (νN : ℕ → PathLaw Upsilon) (ν : PathLaw Upsilon)
    (hGraph : ∀ k, graphLaw (fun p q => ∀ t, (q t).1 = signedEmbedding (p t).1) (μN k) (νN k))
    (hν : Tendsto νN atTop (𝓝 ν)) :
    solvesSPDE Subtype.val (signedCanonicalPathLaw ν) (hpDrift s) 2 := by
  apply hpSPDE_of_enhanced_signed_path_limit s μN (fun k => Nat.succ_ne_zero k) _ hSDE νN ν hGraph hν
  simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat

end GLNSpde
