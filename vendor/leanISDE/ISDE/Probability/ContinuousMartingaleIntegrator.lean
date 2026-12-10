import ISDE.Probability.ContinuousMartingaleDyadic

/-! Terminal L² convergence of the left-endpoint sums for a bounded
continuous predictable integrand. The increasing compensator of the
integrator's square controls the refinement error. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable (ℱ : Filtration ℝ≥0 mΩ)

/-- Continuous left-endpoint approximants on the fixed dyadic time horizon. -/
noncomputable def martingaleDyadicIntegral (X H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  martingaleMeshIntegralProcess X (martingaleDyadicTime T n) (fun j => H (martingaleDyadicTime T n j)) (2^n)

/-- Predictable bounded integrands give L² martingale approximants. -/
theorem martingale_martingaleDyadicIntegral
    (X H : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (hH : StronglyAdapted ℱ H) (C T : ℝ≥0)
    (hHb : ∀ᵐ w ∂P, ∀ r, ‖H r w‖ ≤ (C : ℝ)) (n : ℕ) :
    Martingale (martingaleDyadicIntegral X H T n) ℱ P :=
  martingale_martingaleMeshIntegralProcess ℱ X hX hX₂ _ (monotone_martingaleDyadicTime T n)
    _ _ (fun _ => hH _) C (fun j => hHb.mono fun _ h => h (martingaleDyadicTime T n j))

omit [IsProbabilityMeasure P] in
/-- The approximants preserve L² at each observation time. -/
theorem memLp_martingaleDyadicIntegral
    (X H : ℝ≥0 → Ω → ℝ) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (hH : StronglyAdapted ℱ H) (C T : ℝ≥0)
    (hHb : ∀ᵐ w ∂P, ∀ r, ‖H r w‖ ≤ (C : ℝ)) (n : ℕ) (r : ℝ≥0) :
    MemLp (martingaleDyadicIntegral X H T n r) 2 P :=
  memLp_martingaleMeshIntegralProcess ℱ X hX₂ _ (monotone_martingaleDyadicTime T n)
    _ _ (fun _ => hH _) C (fun j => hHb.mono fun _ h => h (martingaleDyadicTime T n j)) r

/-- The dyadic approximants are continuous wherever the driver is continuous. -/
theorem continuous_martingaleDyadicIntegral
    (X H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (w : Ω)
    (hX : Continuous (fun t => X t w)) : Continuous (fun t => martingaleDyadicIntegral X H T n t w) :=
  continuous_martingaleMeshIntegralProcess X _ _ _ w hX

/-- A dyadic approximant on `[0,T]` is constant beyond its terminal time. -/
theorem martingaleDyadicIntegral_min (X H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (t : ℝ≥0) :
    martingaleDyadicIntegral X H T n (min t T) = martingaleDyadicIntegral X H T n t := by
  funext w
  unfold martingaleDyadicIntegral martingaleMeshIntegralProcess
  apply Finset.sum_congr rfl
  intro j hj
  have hj₁ : martingaleDyadicTime T n (j + 1) ≤ T :=
    (monotone_martingaleDyadicTime T n (Finset.mem_range.mp hj)).trans_eq (martingaleDyadicTime_end T n)
  have hj₀ : martingaleDyadicTime T n j ≤ T :=
    (monotone_martingaleDyadicTime T n (Nat.le_succ j)).trans hj₁
  simp only [martingaleIntervalIntegral, LaguerreGeneral.Internal.brownianIntervalIntegral, min_assoc,
    min_eq_right hj₁, min_eq_right hj₀]

private noncomputable def gridLeft (T : ℝ≥0) (n r j : ℕ) : ℝ≥0 :=
  martingaleDyadicTime T n (j / 2^(r - n))

private theorem gridLeft_le (T : ℝ≥0) {n r : ℕ} (hnr : n ≤ r) (j : ℕ) :
    gridLeft T n r j ≤ martingaleDyadicTime T r j := by
  have h := monotone_martingaleDyadicTime T (n + (r - n)) (Nat.div_mul_le_self j (2^(r - n)))
  rw [martingaleDyadicTime_refine, Nat.add_sub_of_le hnr] at h
  exact h

private theorem dist_gridLeft_le (T : ℝ≥0) {n r : ℕ} (hnr : n ≤ r) (j : ℕ) :
    dist (gridLeft T n r j) (martingaleDyadicTime T r j) ≤ (T : ℝ) / (2 : ℝ)^n := by
  have h := dist_martingaleDyadicTime_refine T n (r - n) j
  rw [Nat.add_sub_of_le hnr] at h
  exact h

private theorem martingaleDyadicIntegral_refine (X H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    {n r : ℕ} (hnr : n ≤ r) : martingaleDyadicIntegral X H T n =
      martingaleMeshIntegralProcess X (martingaleDyadicTime T r) (fun j => H (gridLeft T n r j)) (2^r) := by
  unfold martingaleDyadicIntegral
  have h := martingaleMeshIntegralProcess_dyadic_refine X T n (r - n) (fun j => H (martingaleDyadicTime T n j))
  rw [Nat.add_sub_of_le hnr] at h
  exact h

private theorem sum_dyadic_weighted_le (A : ℝ≥0 → Ω → ℝ) (w : Ω)
    (hA : Monotone fun t => A t w) (T : ℝ≥0) (n : ℕ) (ξ : ℕ → ℝ) (C : ℝ)
    (hξ : ∀ j < 2^n, ‖ξ j‖ ≤ C) :
    0 ≤ (∑ j ∈ Finset.range (2^n), ξ j ^ 2 *
        (A (martingaleDyadicTime T n (j + 1)) w - A (martingaleDyadicTime T n j) w)) ∧
    (∑ j ∈ Finset.range (2^n), ξ j ^ 2 *
        (A (martingaleDyadicTime T n (j + 1)) w - A (martingaleDyadicTime T n j) w)) ≤
      C ^ 2 * (A T w - A 0 w) := by
  let f j := A (martingaleDyadicTime T n j) w
  have hf : Monotone f := hA.comp (monotone_martingaleDyadicTime T n)
  have hΔ (j : ℕ) : 0 ≤ f (j + 1) - f j := sub_nonneg.mpr (hf j.le_succ)
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hΔ j)
  calc
    _ ≤ ∑ j ∈ Finset.range (2^n), C ^ 2 * (f (j + 1) - f j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hp : ξ j ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs (ξ j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hξ j (Finset.mem_range.mp hj)) 2
      exact mul_le_mul_of_nonneg_right hp (hΔ j)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub]
      simp [f]

/-- The terminal differences of dyadic left-endpoint approximants tend to
zero in mean square. The only bracket hypothesis is an increasing compensator
for the square of the actual driving martingale. -/
theorem tendsto_integral_sq_martingaleDyadicIntegral_diff
    (X A H : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (hComp : Martingale (fun t w => X t w * X t w - A t w) ℱ P)
    (hA : ∀ᵐ w ∂P, Monotone (fun t => A t w))
    (hH : StronglyAdapted ℱ H) (hHc : ∀ᵐ w ∂P, Continuous (fun t => H t w))
    (C T : ℝ≥0) (hHb : ∀ᵐ w ∂P, ∀ t, ‖H t w‖ ≤ (C : ℝ)) :
    Tendsto (fun p : ℕ × ℕ => ∫ w,
      (martingaleDyadicIntegral X H T p.1 T w - martingaleDyadicIntegral X H T p.2 T w)^2 ∂P)
      atTop (𝓝 0) := by
  let r (p : ℕ × ℕ) := max p.1 p.2
  let ξ (p : ℕ × ℕ) (j : ℕ) := H (gridLeft T p.1 (r p) j) - H (gridLeft T p.2 (r p) j)
  let W (p : ℕ × ℕ) (w : Ω) := ∑ j ∈ Finset.range (2^(r p)), (ξ p j w)^2 *
    (A (martingaleDyadicTime T (r p) (j + 1)) w - A (martingaleDyadicTime T (r p) j) w)
  have hAi (s : ℝ≥0) : Integrable (A s) P :=
    integrable_martingale_compensator ℱ X X A hX₂ hX₂ hComp s
  have hm (p : ℕ × ℕ) (j : ℕ) : StronglyMeasurable[ℱ (martingaleDyadicTime T (r p) j)] (ξ p j) :=
    ((hH _).mono (ℱ.mono (gridLeft_le T (le_max_left _ _) j))).sub
      ((hH _).mono (ℱ.mono (gridLeft_le T (le_max_right _ _) j)))
  have hbound (p : ℕ × ℕ) (w : Ω) (hb : ∀ t, ‖H t w‖ ≤ (C : ℝ)) (j : ℕ) :
      ‖ξ p j w‖ ≤ ((C + C : ℝ≥0) : ℝ) :=
    (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))
  have hident (p : ℕ × ℕ) :
      (∫ w, (martingaleDyadicIntegral X H T p.1 T w - martingaleDyadicIntegral X H T p.2 T w)^2 ∂P) =
        ∫ w, W p w ∂P := by
    have he := martingaleMeshIntegral_mixed_isometry ℱ X X A hX hX hX₂ hX₂ hComp
      (martingaleDyadicTime T (r p)) (monotone_martingaleDyadicTime T (r p)) (2^(r p))
      (ξ p) (ξ p) (hm p) (hm p) (C + C) (C + C)
      (fun j => hHb.mono fun w hw => hbound p w hw j) (fun j => hHb.mono fun w hw => hbound p w hw j)
    simp only [← pow_two] at he
    have hterm (ζ : ℕ → Ω → ℝ) := martingaleMeshIntegralProcess_eq_terminal X
      (martingaleDyadicTime T (r p)) (monotone_martingaleDyadicTime T (r p)) ζ (2^(r p)) T
        (by rw [martingaleDyadicTime_end])
    rw [martingaleDyadicIntegral_refine X H T (le_max_left p.1 p.2),
      martingaleDyadicIntegral_refine X H T (le_max_right p.1 p.2), hterm, hterm]
    convert he using 1
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    simp only [martingaleMeshIntegral, ξ, r, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp_rw [hident]
  rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P from by simp]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun w => (((C + C : ℝ≥0) : ℝ)) ^ 2 * (A T w - A 0 w))
  · refine Eventually.of_forall fun p => ?_
    apply Integrable.aestronglyMeasurable
    apply integrable_finsetSum
    intro j _
    have hξm : AEStronglyMeasurable (ξ p j) P :=
      ((hm p j).mono (ℱ.le (martingaleDyadicTime T (r p) j))).aestronglyMeasurable
    refine ((hAi _).sub (hAi _)).bdd_mul (c := (((C + C : ℝ≥0) : ℝ)) ^ 2) (hξm.pow 2) ?_
    filter_upwards [hHb] with w hw
    simpa only [norm_pow] using pow_le_pow_left₀ (norm_nonneg _) (hbound p w hw j) 2
  · refine Eventually.of_forall fun p => ?_
    filter_upwards [hA, hHb] with w hw hb
    rcases sum_dyadic_weighted_le A w hw T (r p) (fun j => ξ p j w) _
      (fun j _ => hbound p w hb j) with ⟨h0, hle⟩
    have h0' : 0 ≤ W p w := h0
    simpa only [Real.norm_eq_abs, abs_of_nonneg h0'] using hle
  · exact ((hAi T).sub (hAi 0)).const_mul _
  · filter_upwards [hA, hHc] with w hw hcont
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D := A T w - A 0 w
    have hD : 0 ≤ D := sub_nonneg.mpr (hw (show 0 ≤ T from bot_le))
    let e := Real.sqrt (ε / (D + 1))
    have he : 0 < e := Real.sqrt_pos.2 (div_pos hε (by positivity))
    have heD : e ^ 2 * D < ε := by
      dsimp [e]
      rw [Real.sq_sqrt (div_nonneg hε.le (by positivity))]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < D + 1)]
      nlinarith only [hε]
    have hunif := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous
      (hcont.continuousOn : ContinuousOn (fun t => H t w) (Icc (0 : ℝ≥0) T)))
    obtain ⟨δ,hδ,hclose⟩ := hunif (e / 2) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_martingaleDyadicTime_width T).eventually (gt_mem_nhds hδ))
    refine ⟨(N,N), fun p hp => ?_⟩
    have hpoint (j : ℕ) (hj : j < 2^(r p)) : ‖ξ p j w‖ ≤ e := by
      have hft := (monotone_martingaleDyadicTime T (r p) hj.le).trans_eq
        (martingaleDyadicTime_end T (r p))
      have hmem : martingaleDyadicTime T (r p) j ∈ Icc (0 : ℝ≥0) T := ⟨bot_le, hft⟩
      have h₁ := gridLeft_le T (le_max_left p.1 p.2) j
      have h₂ := gridLeft_le T (le_max_right p.1 p.2) j
      have hnear₁ := hclose _ ⟨bot_le, h₁.trans hft⟩ _ hmem
        ((dist_gridLeft_le T (le_max_left p.1 p.2) j).trans_lt (hN p.1 hp.1))
      have hnear₂ := hclose _ ⟨bot_le, h₂.trans hft⟩ _ hmem
        ((dist_gridLeft_le T (le_max_right p.1 p.2) j).trans_lt (hN p.2 hp.2))
      change dist (H (gridLeft T p.1 (r p) j) w) (H (gridLeft T p.2 (r p) j) w) ≤ e
      exact (dist_triangle_right _ _ _).trans (by linarith only [hnear₁, hnear₂])
    rcases sum_dyadic_weighted_le A w hw T (r p) (fun j => ξ p j w) e hpoint with ⟨h0,hle⟩
    change 0 ≤ W p w at h0
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg h0] using hle.trans_lt heD

end ISDE
