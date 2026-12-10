module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftRandomInitial
public import InterlacingDiffusions.Analysis.DoobL2Continuous
public import MatrixBougerol.FiniteDriverDifferenceEnergy
public import MatrixBougerol.L2PicardMomentProfile
public import LaguerreEvolution.Internal.IntegralGronwallBound

/-! A common-basis L² comparison of actual bounded scalar SDEs with
random initial states. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousPredictableL2 MatrixBougerol.L2FiniteDriverPicardStep
open MatrixBougerol.L2PicardMomentProfile MatrixBougerol.FiniteDriverDifferenceEnergy

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {hσc : Continuous σ} {ξ η : Ω → ℝ}

theorem RandomInitialScalarSolution.initial_stronglyMeasurable
    (X : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc ξ) :
    StronglyMeasurable[ℱ 0] ξ := by
  convert X.adapted 0 using 1
  exact (funext X.initial).symm

private theorem squareMean_le_const_of_norm_le
    (f : Ω → ℝ) (hfm : AEStronglyMeasurable f P) (C : ℝ≥0)
    (hb : ∀ ω, ‖f ω‖ ≤ (C : ℝ)) :
    MemLp f 2 P ∧ (∫ ω, (f ω)^2 ∂P) ≤ (C : ℝ)^2 := by
  have h2 : MemLp f 2 P := (memLp_const (C : ℝ)).of_le hfm
    (Eventually.of_forall fun ω => by simpa only [Real.norm_of_nonneg C.coe_nonneg] using hb ω)
  refine ⟨h2, ?_⟩
  calc
    _ ≤ ∫ _ : Ω, (C : ℝ)^2 ∂P := by
      apply integral_mono h2.integrable_sq (integrable_const _)
      intro ω
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hb ω) 2
    _ = _ := by simp

/-- With bounded noise and an L² initial state, the actual scalar solution
is a martingale and each of its deterministic-time values is in L². -/
theorem RandomInitialScalarSolution.martingale_memLp_of_bounded
    (X : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc ξ)
    (C : ℝ≥0) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ)) (hξ2 : MemLp ξ 2 P) :
    Martingale X.path ℱ P ∧ ∀ t, MemLp (X.path t) 2 P := by
  let K := fun t ω => σ (X.path t ω)
  have hKa : StronglyAdapted ℱ K := fun t => hσc.comp_stronglyMeasurable (X.adapted t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    Eventually.of_forall fun ω => hσc.comp (X.continuous_path ω)
  have hK2 t := squareMean_le_const_of_norm_le (P := P) (K t)
    (((hKa t).mono (ℱ.le t)).aestronglyMeasurable) C (fun ω => hσb (X.path t ω))
  have hH (t : ℝ≥0) :=
    (horizon_memLp_and_energy ℱ K hKa hKc (fun s => (hK2 s).1) t (C^2)
      (fun s _ => by simpa only [NNReal.coe_pow] using (hK2 s).2)).1
  let J := continuousLocalIto hB ℱ hBa hind K hKa hKc
  have hJm := continuousLocalIto_martingale_of_memLp hB ℱ hBa hind K hKa hKc hH
  have hJ2 := fun t => continuousLocalIto_memLp_of_memLp hB ℱ hBa hind K hKa hKc t (hH t)
  have he t : (fun ω => ξ ω + J t ω) =ᵐ[P] X.path t :=
    X.equation.mono fun _ h => (h t).symm
  exact ⟨((martingale_const_fun ℱ P X.initial_stronglyMeasurable (hξ2.integrable (by norm_num))).add hJm).congr
    X.adapted he, fun t => (hξ2.add (hJ2 t)).ae_eq (he t)⟩

private theorem martingale_squareMean_continuous
    (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hM2 : ∀ t, MemLp (M t) 2 P)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    Continuous (fun t => ∫ ω, (M t ω)^2 ∂P) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨V, _, hV2, _, hV, _⟩ :=
    InterlacingDiffusions.exists_L2_maximal_dominator ℱ M hM hM2 hMc (t+1)
  refine continuousAt_of_dominated
    (Eventually.of_forall fun s => (hM2 s).integrable_sq.aestronglyMeasurable)
    ?_ hV2.integrable_sq ?_
  · filter_upwards [Iio_mem_nhds (show t < t+1 from lt_add_of_pos_right _ (by norm_num))] with s hs
    filter_upwards [hV] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (hω s (le_of_lt hs)) 2
  · exact hMc.mono fun _ h => (h.pow 2).continuousAt

/-- Two actual solutions with bounded Lipschitz noise, driven by the same
Brownian path, are mean-square stable in the random initial states. -/
theorem randomInitialScalarSolution_squareStability
    (X : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc ξ)
    (Y : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc η)
    (L C : ℝ≥0) (hσL : LipschitzWith L σ) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
    (hξ2 : MemLp ξ 2 P) (hη2 : MemLp η 2 P) (t : ℝ≥0) :
    (∫ ω, (X.path t ω - Y.path t ω)^2 ∂P) ≤
      2 * (∫ ω, (ξ ω - η ω)^2 ∂P) * Real.exp (2*(L : ℝ)^2*(t : ℝ)) := by
  obtain ⟨hXM,hX2⟩ := X.martingale_memLp_of_bounded C hσb hξ2
  obtain ⟨hYM,hY2⟩ := Y.martingale_memLp_of_bounded C hσb hη2
  let M := fun t ω => X.path t ω - Y.path t ω
  let f := fun t => ∫ ω, (M t ω)^2 ∂P
  let D := fun ω => ξ ω - η ω
  have hD2 : MemLp D 2 P := hξ2.sub hη2
  have hM2 (s : ℝ≥0) : MemLp (M s) 2 P := (hX2 s).sub (hY2 s)
  have hf : Continuous f :=
    martingale_squareMean_continuous M (hXM.sub hYM) hM2
      (Eventually.of_forall fun ω => (X.continuous_path ω).sub (Y.continuous_path ω))
  let KX := fun t ω => σ (X.path t ω)
  let KY := fun t ω => σ (Y.path t ω)
  have hXa : StronglyAdapted ℱ KX := fun s => hσc.comp_stronglyMeasurable (X.adapted s)
  have hYa : StronglyAdapted ℱ KY := fun s => hσc.comp_stronglyMeasurable (Y.adapted s)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun s => KX s ω) :=
    Eventually.of_forall fun ω => hσc.comp (X.continuous_path ω)
  have hYc : ∀ᵐ ω ∂P, Continuous (fun s => KY s ω) :=
    Eventually.of_forall fun ω => hσc.comp (Y.continuous_path ω)
  let K := fun s ω => KX s ω - KY s ω
  have hKa : StronglyAdapted ℱ K := fun s => (hXa s).sub (hYa s)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun s => K s ω) :=
    (hXc.and hYc).mono fun _ h => h.1.sub h.2
  have hKb s ω : ‖K s ω‖ ≤ ((C+C : ℝ≥0) : ℝ) :=
    (norm_sub_le _ _).trans (add_le_add (hσb _) (hσb _))
  have hK2 s := (squareMean_le_const_of_norm_le (P := P) _ ((hKa s).mono (ℱ.le s)).aestronglyMeasurable
    (C+C) (hKb s)).1
  have hE (s : ℝ≥0) : (∫ ω, (K s ω)^2 ∂P) ≤ (L : ℝ)^2 * f s := by
    rw [← integral_const_mul]
    apply integral_mono (hK2 s).integrable_sq ((hM2 s).integrable_sq.const_mul _)
    intro ω
    have hd := hσL.dist_le_mul (X.path s ω) (Y.path s ω)
    rw [dist_eq_norm, dist_eq_norm] at hd
    simpa only [K, KX, KY, M, Real.norm_eq_abs, mul_pow, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) hd 2
  let J := continuousLocalIto hB ℱ hBa hind K hKa hKc
  have hJ : ∀ᵐ ω ∂P, ∀ s, M s ω = D ω + J s ω := by
    filter_upwards [X.equation, Y.equation,
      MatrixBougerol.FiniteDriverDifferenceEnergy.continuousLocalIto_sub
        hB ℱ hBa hind KX KY hXa hYa hXc hYc] with ω hx hy hsub s
    have hdiff := hsub s
    change J s ω = _ at hdiff
    change X.path s ω - Y.path s ω = ξ ω - η ω + J s ω
    linarith only [hx s,hy s,hdiff]
  let A := 2 * ∫ ω, (D ω)^2 ∂P
  let c := 2*(L : ℝ)^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  have hfn (s : ℝ) : 0 ≤ f s.toNNReal := integral_nonneg fun _ => sq_nonneg _
  have hbound (s : ℝ) (hs : 0 ≤ s) :
      f s.toNNReal ≤ A + c*(∫ r in (0 : ℝ)..s, f r.toNNReal) := by
    obtain ⟨hH,hHe⟩ := horizon_memLp_and_profile_energy ℱ K hKa hKc hK2
      (fun r => (L : ℝ)^2*f r) (continuous_const.mul hf) s.toNNReal (fun r _ => hE r)
    have hJ2 := continuousLocalIto_memLp_of_memLp hB ℱ hBa hind K hKa hKc s.toNNReal hH
    have hJe := (continuousLocalIto_energy_of_memLp hB ℱ hBa hind K hKa hKc s.toNNReal hH).le.trans hHe
    rw [Real.coe_toNNReal _ hs, integral_const_mul, ← intervalIntegral.integral_of_le hs] at hJe
    calc
      _ = ∫ ω, (D ω + J s.toNNReal ω)^2 ∂P :=
        integral_congr_ae (hJ.mono fun _ h => congrArg (· ^ 2) (h s.toNNReal))
      _ ≤ ∫ ω, 2*(D ω)^2 + 2*(J s.toNNReal ω)^2 ∂P := by
        apply integral_mono (hD2.add hJ2).integrable_sq
          ((hD2.integrable_sq.const_mul _).add (hJ2.integrable_sq.const_mul _))
        intro ω
        change (D ω + J s.toNNReal ω)^2 ≤ 2*(D ω)^2 + 2*(J s.toNNReal ω)^2
        nlinarith only [sq_nonneg (D ω - J s.toNNReal ω)]
      _ = A + 2 * (∫ ω, (J s.toNNReal ω)^2 ∂P) := by
        rw [integral_add (hD2.integrable_sq.const_mul 2) (hJ2.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hJe (by norm_num : (0 : ℝ) ≤ 2)
        dsimp only [c]
        linarith only [h]
  have h := continuous_volterra_le_exp (fun r => f r.toNNReal)
    (hf.comp continuous_real_toNNReal) A c (t : ℝ) hA hc
    (fun r _ => hfn r) (fun r hr => hbound r hr.1) t ⟨t.coe_nonneg,le_rfl⟩
  simpa only [Real.toNNReal_coe, f, M, A, D, c] using h

/-- The same comparison controls every sample time on a fixed horizon
through a single square-integrable maximal dominator. -/
theorem randomInitialScalarSolution_maximalSquareStability
    (X : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc ξ)
    (Y : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc η)
    (L C : ℝ≥0) (hσL : LipschitzWith L σ) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
    (hξ2 : MemLp ξ 2 P) (hη2 : MemLp η 2 P) (T : ℝ≥0) :
    ∃ V : Ω → ℝ, Measurable V ∧ MemLp V 2 P ∧ (∀ ω, 0 ≤ V ω) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, ‖X.path t ω - Y.path t ω‖ ≤ V ω) ∧
      (∫ ω, (V ω)^2 ∂P) ≤
        8 * (∫ ω, (ξ ω - η ω)^2 ∂P) * Real.exp (2*(L : ℝ)^2*(T : ℝ)) := by
  obtain ⟨hXM,hX2⟩ := X.martingale_memLp_of_bounded C hσb hξ2
  obtain ⟨hYM,hY2⟩ := Y.martingale_memLp_of_bounded C hσb hη2
  obtain ⟨V,hVm,hV2,hV0,hV,hVe⟩ := InterlacingDiffusions.exists_L2_maximal_dominator ℱ
    (fun t ω => X.path t ω - Y.path t ω) (hXM.sub hYM) (fun t => (hX2 t).sub (hY2 t))
    (Eventually.of_forall fun ω => (X.continuous_path ω).sub (Y.continuous_path ω)) T
  refine ⟨V,hVm,hV2,hV0,hV,hVe.trans ?_⟩
  convert mul_le_mul_of_nonneg_left
    (randomInitialScalarSolution_squareStability X Y L C hσL hσb hξ2 hη2 T)
    (by norm_num : (0 : ℝ) ≤ 4) using 1
  ring

/-- Equality almost surely of the initial states gives indistinguishable
solutions on the same Brownian basis. -/
theorem randomInitialScalarSolution_indistinguishable
    (X : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc ξ)
    (Y : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc η)
    (L C : ℝ≥0) (hσL : LipschitzWith L σ) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
    (hξ2 : MemLp ξ 2 P) (hη2 : MemLp η 2 P) (he : ξ =ᵐ[P] η) :
    ∀ᵐ ω ∂P, ∀ t, X.path t ω = Y.path t ω := by
  have hz : (∫ ω, (ξ ω - η ω)^2 ∂P) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (he.mono fun ω h => by simp [h]), integral_zero]
  have hcap (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0), X.path t ω = Y.path t ω := by
    obtain ⟨V,_,hV2,_,hV,hVe⟩ := randomInitialScalarSolution_maximalSquareStability
      X Y L C hσL hσb hξ2 hη2 n
    rw [hz, mul_zero, zero_mul] at hVe
    have hVz : (fun ω => (V ω)^2) =ᵐ[P] fun _ => 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (V ω)) hV2.integrable_sq).mp
        (le_antisymm hVe (integral_nonneg fun _ => sq_nonneg _))
    filter_upwards [hV,hVz] with ω hb hz t ht
    have h0 : V ω = 0 := by
      by_contra h
      exact (pow_ne_zero 2 h) hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ((hb t ht).trans_eq h0) (norm_nonneg _)))
  filter_upwards [ae_all_iff.mpr hcap] with ω hω t
  exact hω ⌈t⌉₊ t (Nat.le_ceil t)

/-- An L² approximation of the initial states yields a subsequence of actual
solutions converging uniformly almost surely on the given finite horizon. -/
theorem randomInitialScalarSolutions_exists_seq_uniform_of_start
    (ξs : ℕ → Ω → ℝ)
    (X : ∀ n, RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc (ξs n))
    (Y : RandomInitialScalarSolution P B hB ℱ hBa hind σ hσc η)
    (L C : ℝ≥0) (hσL : LipschitzWith L σ) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
    (hξ2 : ∀ n, MemLp (ξs n) 2 P) (hη2 : MemLp η 2 P)
    (hξ : Tendsto (fun n => ∫ ω, (ξs n ω - η ω)^2 ∂P) atTop (𝓝 0)) (T : ℝ≥0) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, ∀ ε > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ t ≤ T, dist ((X (ns n)).path t ω) (Y.path t ω) < ε := by
  have hMax (n : ℕ) := randomInitialScalarSolution_maximalSquareStability
    (X n) Y L C hσL hσb (hξ2 n) hη2 T
  choose V _ hV2 _ hV hVe using hMax
  have hLimit : Tendsto (fun n => ∫ ω, (V n ω)^2 ∂P) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hVe
    simpa only [mul_zero, zero_mul] using
      (hξ.const_mul 8).mul_const (Real.exp (2*(L : ℝ)^2*(T : ℝ)))
  have hProb : TendstoInMeasure P V atTop (fun _ => 0) :=
    real_tendstoInMeasure_of_mean_square_tendsto V (fun _ => 0)
      (by simpa only [sub_zero] using hV2) (by simpa only [sub_zero] using hLimit)
  obtain ⟨ns, hns, hlim⟩ := hProb.exists_seq_tendsto_ae
  refine ⟨ns,hns,?_⟩
  filter_upwards [hlim,ae_all_iff.mpr hV] with ω hlim hVω ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_eq_norm]
  exact (hVω (ns n) t ht).trans_lt hn

end InterlacingDiffusions.Stochastic.ScalarStartLaw
