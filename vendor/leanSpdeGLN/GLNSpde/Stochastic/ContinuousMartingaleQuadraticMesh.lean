import ISDE.Probability.ContinuousMartingaleDyadic
import ISDE.Probability.ContinuousMartingaleWeightedBracket
import LaguerreEvolution.Internal.BrownianTaylorRemainderLimit

/-! Weighted quadratic mesh estimates directly from bracket martingales.
The martingales may have random brackets, and a Brownian representation
is unnecessary. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace GLNSpde

open ISDE LaguerreGeneral.Internal

local notation "Time" => ℝ≥0

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable (F : Filtration Time mΩ)

private theorem memLp_of_uniformNorm {X : Ω → ℝ} (hX : StronglyMeasurable X)
    (C : ℝ) (hB : ∀ p, ‖X p‖ ≤ C) : MemLp X 2 P :=
  (memLp_const C).mono hX.aestronglyMeasurable
    (ae_of_all _ fun p => (hB p).trans (le_abs_self C))

/-- Distinct square-integrable centered cells are orthogonal, even when
the cells are not increments of a pre-existing continuous process. -/
theorem integral_sq_sum_eq_sum_integral_sq_of_cellCentered (g : ℕ → Time) (hg : Monotone g)
    (D : ℕ → Ω → ℝ) (hDa : ∀ j, StronglyMeasurable[F (g (j+1))] (D j))
    (hD₂ : ∀ j, MemLp (D j) 2 P)
    (hD₀ : ∀ j, P[D j | F (g j)] =ᵐ[P] 0) (N : ℕ) :
    (∫ p, (∑ j ∈ Finset.range N, D j p)^2 ∂P) =
      ∫ p, ∑ j ∈ Finset.range N, (D j p)^2 ∂P := by
  have hOrth {j k : ℕ} (hjk : j < k) : (∫ p, D j p * D k p ∂P) = 0 :=
    integral_mul_eq_zero_of_condExp_zero (F.le (g k))
      ((hDa j).mono (F.mono (hg (Nat.succ_le_of_lt hjk)))) (hD₂ j) (hD₂ k) (hD₀ k)
  have hCross {j k : ℕ} (hjk : j ≠ k) : (∫ p, D j p * D k p ∂P) = 0 := by
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hOrth h
    · simp_rw [mul_comm (D j _), hOrth h]
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  have hi (j k : ℕ) : Integrable (fun p => D j p * D k p) P := (hD₂ j).integrable_mul (hD₂ k)
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k)),
    integral_finsetSum _ (fun j _ => hi j j)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_finsetSum _ (fun k _ => hi j k),
    Finset.sum_eq_single_of_mem j hj (fun k _ hkj => hCross (Ne.symm hkj))]

/-- The increment of a process across one mesh cell. -/
def martingaleMeshIncrement (X : Time → Ω → ℝ) (g : ℕ → Time) (j : ℕ) (p : Ω) : ℝ :=
  X (g (j+1)) p - X (g j) p

private theorem stronglyMeasurable_meshIncrement (g : ℕ → Time) (hg : Monotone g)
    (X : Time → Ω → ℝ) (hX : StronglyAdapted F X) (j : ℕ) :
    StronglyMeasurable[F (g (j+1))] (martingaleMeshIncrement X g j) :=
  (hX _).sub ((hX _).mono (F.mono (hg (Nat.le_succ j))))

private theorem norm_meshIncrement_le {X : Time → Ω → ℝ}
    {C : ℝ≥0} (hX : ∀ t p, ‖X t p‖ ≤ (C : ℝ)) (g : ℕ → Time) (j : ℕ) (p : Ω) :
    ‖martingaleMeshIncrement X g j p‖ ≤ (2 : ℝ) * C := (norm_sub_le _ _).trans (by
  linarith only [hX (g (j+1)) p, hX (g j) p])

private theorem meshSquaredIncrements_uniform_secondMoment_of_variation
    (X A : Time → Ω → ℝ) (hX : Martingale X F P)
    (hXA : Martingale (fun t p => X t p * X t p - A t p) F P)
    (C : ℝ≥0) (hXb : ∀ t p, ‖X t p‖ ≤ (C : ℝ)) (T : Time)
    (V : Ω → ℝ) (hVi : Integrable V P)
    (hA : ∀ (g : ℕ → Time) (N : ℕ), Monotone g → g 0 = 0 → g N = T →
      ∀ᵐ p ∂P, (∑ j ∈ Finset.range N, |A (g (j+1)) p - A (g j) p|) ≤ V p) :
    ∃ B : ℝ, ∀ (g : ℕ → Time) (N : ℕ), Monotone g → g 0 = 0 → g N = T →
      MemLp (fun p => ∑ j ∈ Finset.range N, (martingaleMeshIncrement X g j p)^2) 2 P ∧
      (∫ p, (∑ j ∈ Finset.range N, (martingaleMeshIncrement X g j p)^2)^2 ∂P) ≤ B := by
  let fac : ℝ := (C : ℝ)^2
  let K : ℝ := fac * ∫ p, V p ∂P
  refine ⟨8 * fac^2 + 8 * K, ?_⟩
  intro g N hg h0 hT
  let S := martingaleMeshIntegral X g (fun j => X (g j)) N
  let Q := fun p => ∑ j ∈ Finset.range N, (martingaleMeshIncrement X g j p)^2
  have hX₂ (t : Time) : MemLp (X t) 2 P :=
    memLp_of_uniformNorm ((hX.stronglyMeasurable t).mono (F.le t)) C (hXb t)
  have hS₂ : MemLp S 2 P :=
    memLp_martingaleMeshIntegral F X hX₂ g _ (fun j => hX.stronglyMeasurable (g j)) C
      (fun j => ae_of_all _ (hXb (g j))) N
  have hAi (t : Time) : Integrable (A t) P :=
    integrable_martingale_compensator F X X A hX₂ hX₂ hXA t
  have hi (j : ℕ) : Integrable (fun p =>
      (X (g j) p * X (g j) p) * (A (g (j+1)) p - A (g j) p)) P :=
    ((hAi _).sub (hAi _)).bdd_mul
      ((hX₂ (g j)).aestronglyMeasurable.mul (hX₂ (g j)).aestronglyMeasurable)
      (ae_of_all _ fun p => by rw [norm_mul, ← pow_two]; exact pow_le_pow_left₀ (norm_nonneg _) (hXb _ _) 2)
  have hf (t : Time) (p : Ω) : (X t p)^2 ≤ fac := by
    rw [← sq_abs (X t p), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (hXb t p) 2
  have hSBound : (∫ p, (S p)^2 ∂P) ≤ K := by
    have hIso := martingaleMeshIntegral_mixed_isometry F X X A hX hX hX₂ hX₂ hXA g hg N
      (fun j => X (g j)) (fun j => X (g j)) (fun j => hX.stronglyMeasurable (g j))
      (fun j => hX.stronglyMeasurable (g j)) C C (fun j => ae_of_all _ (hXb (g j)))
      (fun j => ae_of_all _ (hXb (g j)))
    simp_rw [pow_two]
    change (∫ p, martingaleMeshIntegral X g (fun j => X (g j)) N p *
      martingaleMeshIntegral X g (fun j => X (g j)) N p ∂P) ≤ K
    rw [hIso]
    have hIn : Integrable (fun p => ∑ j ∈ Finset.range N,
        (X (g j) p * X (g j) p) * (A (g (j+1)) p - A (g j) p)) P :=
      integrable_finsetSum _ (fun j _ => hi j)
    unfold K
    rw [← integral_const_mul]
    apply integral_mono_ae hIn (hVi.const_mul _)
    filter_upwards [hA g N hg h0 hT] with p hp
    change (∑ j ∈ Finset.range N, _) ≤ fac * V p
    calc
      _ ≤ ∑ j ∈ Finset.range N, fac * |A (g (j+1)) p - A (g j) p| := by
        apply Finset.sum_le_sum
        intro j _
        rw [← pow_two]
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (hf _ _) (abs_nonneg _))
      _ = fac * (∑ j ∈ Finset.range N, |A (g (j+1)) p - A (g j) p|) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ fac * V p := mul_le_mul_of_nonneg_left hp (sq_nonneg _)

  have hTel (p : Ω) : Q p = (X T p)^2 - (X 0 p)^2 - 2 * S p := by
    have hs := Finset.sum_range_sub (fun j => (X (g j) p)^2) N
    rw [h0, hT] at hs
    rw [← hs]
    simp only [Q, S, martingaleMeshIntegral, Finset.mul_sum, ← Finset.sum_sub_distrib,
      martingaleMeshIncrement]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hE₂ (t : Time) : MemLp (fun p => (X t p)^2) 2 P :=
    memLp_of_uniformNorm (((hX.stronglyMeasurable t).mono (F.le t)).pow 2) fac
      (fun p => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hf t p)
  have hQLp : MemLp Q 2 P :=
    (memLp_congr_ae (ae_of_all _ hTel)).mpr (((hE₂ T).sub (hE₂ 0)).sub (hS₂.const_mul 2))
  refine ⟨hQLp, ?_⟩
  have hSQ : Integrable (fun p => 8 * fac^2 + 8 * (S p)^2) P :=
    (integrable_const _).add (hS₂.integrable_sq.const_mul _)
  have hQBound (p : Ω) : (Q p)^2 ≤ 8 * fac^2 + 8 * (S p)^2 := by
    have hDiff : |(X T p)^2 - (X 0 p)^2| ≤ 2 * fac := by
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (sq_nonneg (X T p)), abs_of_nonneg (sq_nonneg (X 0 p))]
        linarith only [hf T p, hf 0 p])
    have hDiffSq : ((X T p)^2 - (X 0 p)^2)^2 ≤ (2 * fac)^2 := by
      rw [← sq_abs ((X T p)^2 - (X 0 p)^2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hDiff 2
    rw [hTel]
    nlinarith only [hDiffSq, sq_nonneg ((X T p)^2 - (X 0 p)^2 + 2 * S p)]
  calc
    _ ≤ ∫ p, 8 * fac^2 + 8 * (S p)^2 ∂P := integral_mono hQLp.integrable_sq hSQ hQBound
    _ = 8 * fac^2 + 8 * (∫ p, (S p)^2 ∂P) := by
      rw [integral_add (integrable_const _) (hS₂.integrable_sq.const_mul _),
        integral_const_mul (8 : ℝ) (fun p => (S p)^2)]
      simp
    _ ≤ _ := by linarith only [hSBound]

private theorem meshSquaredIncrements_uniform_secondMoment_of_ae_monotone (X A : Time → Ω → ℝ)
    (hX : Martingale X F P) (hXA : Martingale (fun t p => X t p * X t p - A t p) F P)
    (hA : ∀ᵐ p ∂P, Monotone (fun t => A t p))
    (C : ℝ≥0) (hXb : ∀ t p, ‖X t p‖ ≤ (C : ℝ)) (T : Time) :
    ∃ B : ℝ, ∀ (g : ℕ → Time) (N : ℕ), Monotone g → g 0 = 0 → g N = T →
      MemLp (fun p => ∑ j ∈ Finset.range N, (martingaleMeshIncrement X g j p)^2) 2 P ∧
      (∫ p, (∑ j ∈ Finset.range N, (martingaleMeshIncrement X g j p)^2)^2 ∂P) ≤ B := by
  have hX₂ (t : Time) : MemLp (X t) 2 P :=
    memLp_of_uniformNorm ((hX.stronglyMeasurable t).mono (F.le t)) C (hXb t)
  have hAi (t : Time) : Integrable (A t) P :=
    integrable_martingale_compensator F X X A hX₂ hX₂ hXA t
  apply meshSquaredIncrements_uniform_secondMoment_of_variation F X A hX hXA C hXb T
    (fun p => A T p - A 0 p) ((hAi T).sub (hAi 0))
  intro g N hg h0 hT
  filter_upwards [hA] with p hp
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (hp (hg (Nat.le_succ _))))]
  rw [Finset.sum_range_sub (fun j => A (g j) p), h0, hT]

/-- The sum of squared increments of a bounded martingale has a uniform
second-moment bound over all monotone meshes with the same endpoints.
The estimate uses its increasing bracket. -/
theorem meshSquaredIncrements_uniform_secondMoment (X A : Time → Ω → ℝ)
    (hX : Martingale X F P) (hXA : Martingale (fun t p => X t p * X t p - A t p) F P)
    (hA : ∀ p, Monotone (fun t => A t p))
    (C : ℝ≥0) (hXb : ∀ t p, ‖X t p‖ ≤ (C : ℝ)) (T : Time) :
    ∃ B : ℝ, ∀ (g : ℕ → Time) (N : ℕ), Monotone g → g 0 = 0 → g N = T →
      MemLp (fun p => ∑ j ∈ Finset.range N, (martingaleMeshIncrement X g j p)^2) 2 P ∧
      (∫ p, (∑ j ∈ Finset.range N, (martingaleMeshIncrement X g j p)^2)^2 ∂P) ≤ B := by
  exact meshSquaredIncrements_uniform_secondMoment_of_ae_monotone F X A hX hXA
    (ae_of_all _ hA) C hXb T

private theorem meshSquaredIncrements_uniform_secondMoment_of_lipschitz
    (X A : Time → Ω → ℝ) (hX : Martingale X F P)
    (hXA : Martingale (fun t p => X t p * X t p - A t p) F P)
    (C K : ℝ≥0) (hXb : ∀ t p, ‖X t p‖ ≤ (C : ℝ))
    (hA : ∀ p (s t : Time), s ≤ t → ‖A t p - A s p‖ ≤ (K : ℝ) * ((t : ℝ) - (s : ℝ)))
    (T : Time) :
    ∃ B : ℝ, ∀ (g : ℕ → Time) (N : ℕ), Monotone g → g 0 = 0 → g N = T →
      MemLp (fun p => ∑ j ∈ Finset.range N, (martingaleMeshIncrement X g j p)^2) 2 P ∧
      (∫ p, (∑ j ∈ Finset.range N, (martingaleMeshIncrement X g j p)^2)^2 ∂P) ≤ B := by
  apply meshSquaredIncrements_uniform_secondMoment_of_variation F X A hX hXA C hXb T
    (fun _ => (K : ℝ) * (T : ℝ)) (integrable_const _)
  intro g N hg h0 hT
  exact ae_of_all _ fun p => by
    calc
      _ ≤ ∑ j ∈ Finset.range N, (K : ℝ) * ((g (j+1) : ℝ) - (g j : ℝ)) :=
        Finset.sum_le_sum fun j _ => by
          rw [← Real.norm_eq_abs]
          exact hA p _ _ (hg (Nat.le_succ j))
      _ = (K : ℝ) * (T : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => (g j : ℝ)), h0, hT]
        simp

/-- Uniform continuity on the fixed prefix controls every cell of
a sufficiently fine dyadic mesh. -/
theorem dyadic_path_increments_eventually_small {E : Type} [PseudoMetricSpace E]
    (X : Time → E) (hX : Continuous X) (T : Time) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j < 2^n,
      dist (X (martingaleDyadicTime T n (j+1))) (X (martingaleDyadicTime T n j)) < ε := by
  have huc := (isCompact_Icc : IsCompact (Icc (0 : Time) T)).uniformContinuousOn_of_continuous
    hX.continuousOn
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [(tendsto_martingaleDyadicTime_width T).eventually (gt_mem_nhds hd)] with n hn
  intro j hj
  let g := martingaleDyadicTime T n
  have hm := monotone_martingaleDyadicTime T n
  have hEnd : g (2^n) = T := martingaleDyadicTime_end T n
  have hR : g (j+1) ≤ T := (hm (Nat.succ_le_of_lt hj)).trans_eq hEnd
  have hL : g j ≤ g (j+1) := hm (Nat.le_succ j)
  apply hu (g (j+1)) ⟨bot_le, hR⟩ (g j) ⟨bot_le, hL.trans hR⟩
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hL)),
    martingaleDyadicTime_increment]
  exact hn

private theorem tendsto_integral_sum_sq_mixedMeshIncrements_of_energy (X Y : Time → Ω → ℝ)
    (hX : Martingale X F P) (hYA : StronglyAdapted F Y)
    (hYc : ∀ᵐ p ∂P, Continuous (fun t => Y t p))
    (D : ℝ≥0) (hYb : ∀ t p, ‖Y t p‖ ≤ (D : ℝ)) (T : Time)
    (hEnergy : ∃ B : ℝ, ∀ (g : ℕ → Time) (N : ℕ), Monotone g → g 0 = 0 → g N = T →
      MemLp (fun p => ∑ j ∈ Finset.range N, (martingaleMeshIncrement X g j p)^2) 2 P ∧
      (∫ p, (∑ j ∈ Finset.range N, (martingaleMeshIncrement X g j p)^2)^2 ∂P) ≤ B) :
    Tendsto (fun n => ∫ p, ∑ j ∈ Finset.range (2^n),
      (martingaleMeshIncrement X (martingaleDyadicTime T n) j p *
        martingaleMeshIncrement Y (martingaleDyadicTime T n) j p)^2 ∂P) atTop (𝓝 0) := by
  let x (n j : ℕ) := martingaleMeshIncrement X (martingaleDyadicTime T n) j
  let y (n j : ℕ) := martingaleMeshIncrement Y (martingaleDyadicTime T n) j
  let Q (n : ℕ) (p : Ω) := ∑ j ∈ Finset.range (2^n), (x n j p)^2
  let R (n : ℕ) (p : Ω) := ∑ j ∈ Finset.range (2^n), (x n j p * y n j p)^2
  let ρ (n : ℕ) (p : Ω) := R n p / Q n p
  let K : ℝ := ((2 : ℝ) * D)^2
  obtain ⟨B, hB⟩ := hEnergy
  have hQ (n : ℕ) : MemLp (Q n) 2 P ∧ (∫ p, (Q n p)^2 ∂P) ≤ B :=
    hB _ _ (monotone_martingaleDyadicTime T n) (martingaleDyadicTime_zero T n)
      (martingaleDyadicTime_end T n)
  have hRa (n : ℕ) : AEStronglyMeasurable (R n) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    let g := martingaleDyadicTime T n
    have ha := stronglyMeasurable_meshIncrement F g (monotone_martingaleDyadicTime T n)
      X hX.stronglyAdapted j
    have hb := stronglyMeasurable_meshIncrement F g (monotone_martingaleDyadicTime T n) Y hYA j
    exact (((ha.mul hb).pow 2).mono (F.le (g (j+1)))).aestronglyMeasurable
  have hρa (n : ℕ) : AEStronglyMeasurable (ρ n) P :=
    ((hRa n).aemeasurable.div (hQ n).1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hQ0 (n : ℕ) (p : Ω) : 0 ≤ Q n p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR0 (n : ℕ) (p : Ω) : 0 ≤ R n p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hρ0 (n : ℕ) (p : Ω) : 0 ≤ ρ n p := div_nonneg (hR0 n p) (hQ0 n p)
  have hComparison (n : ℕ) (p : Ω) (L : ℝ)
      (hL : ∀ j < 2^n, (y n j p)^2 ≤ L) : R n p ≤ L * Q n p := by
    unfold R Q
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hL j (Finset.mem_range.mp hj)) (sq_nonneg _)
  have hRK (n : ℕ) (p : Ω) : R n p ≤ K * Q n p := by
    apply hComparison
    intro j _
    rw [← sq_abs (y n j p), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_meshIncrement_le hYb _ _ _) 2
  have hρ_le (n : ℕ) (p : Ω) {L : ℝ} (hL : 0 ≤ L) (h : R n p ≤ L * Q n p) :
      ρ n p ≤ L := by
    by_cases hz : Q n p = 0
    · simpa only [ρ, hz, div_zero] using hL
    · exact (div_le_iff₀ (lt_of_le_of_ne (hQ0 n p) (Ne.symm hz))).mpr h
  have hρK (n : ℕ) (p : Ω) : ρ n p ≤ K := hρ_le n p (sq_nonneg _) (hRK n p)
  have hR_eq (n : ℕ) (p : Ω) : R n p = ρ n p * Q n p := by
    by_cases hz : Q n p = 0
    · rw [hz, mul_zero]
      exact le_antisymm (by simpa only [hz, mul_zero] using hRK n p) (hR0 n p)
    · exact (div_mul_cancel₀ _ hz).symm
  have hρLim : ∀ᵐ p ∂P, Tendsto (fun n => ρ n p) atTop (𝓝 0) := by
    filter_upwards [hYc] with p hp
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he : 0 < Real.sqrt (ε / 2) := Real.sqrt_pos.2 (half_pos hε)
    filter_upwards [dyadic_path_increments_eventually_small (fun t => Y t p) hp T he] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ0 n p)]
    refine (hρ_le n p (half_pos hε).le (hComparison n p _ ?_)).trans_lt (half_lt_self hε)
    intro j hj
    rw [← sq_abs (y n j p), ← Real.norm_eq_abs, ← Real.sq_sqrt (half_pos hε).le]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [dist_eq_norm, y, martingaleMeshIncrement] using (hn j hj).le) 2
  have hρ₂ (n : ℕ) : MemLp (ρ n) 2 P :=
    (memLp_const K).mono (hρa n) (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hρ0 n p), Real.norm_of_nonneg (sq_nonneg _)]
      exact hρK n p)
  have hρSq : Tendsto (fun n => ∫ p, (ρ n p)^2 ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ => K^2) (f := fun _ => (0 : ℝ))
      (fun n => show AEStronglyMeasurable (fun p => (ρ n p)^2) P from (hρa n).pow 2)
      (integrable_const _)
      (fun n => ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hρ0 n p) (hρK n p) 2)
      (hρLim.mono fun p hp => by simpa only [zero_pow (by decide : 2 ≠ 0)] using hp.pow 2)
  have hCS (n : ℕ) : (∫ p, ρ n p * Q n p ∂P) ≤ Real.sqrt (∫ p, (ρ n p)^2 ∂P) * Real.sqrt B := by
    have h₂₂ : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have h := integral_mul_norm_le_Lp_mul_Lq h₂₂
      (by simpa only [ENNReal.ofReal_ofNat] using hρ₂ n)
      (by simpa only [ENNReal.ofReal_ofNat] using (hQ n).1)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hρ0 n _), abs_of_nonneg (hQ0 n _),
      ← Real.sqrt_eq_rpow, Real.rpow_two] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hQ n).2) (Real.sqrt_nonneg _))
  change Tendsto (fun n => ∫ p, R n p ∂P) atTop (𝓝 0)
  apply squeeze_zero (fun n => integral_nonneg (hR0 n))
  · intro n
    simp_rw [hR_eq]
    exact hCS n
  · simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).comp hρSq).mul_const (Real.sqrt B)

/-- Squared products of two small increments have vanishing aggregate
expectation. The first process supplies a bounded (L^2) mesh energy;
the second supplies almost-sure uniform continuity on the finite prefix. -/
theorem tendsto_integral_sum_sq_mixedMeshIncrements (X Y A : Time → Ω → ℝ)
    (hX : Martingale X F P) (hYA : StronglyAdapted F Y)
    (hXA : Martingale (fun t p => X t p * X t p - A t p) F P)
    (hA : ∀ p, Monotone (fun t => A t p))
    (hYc : ∀ᵐ p ∂P, Continuous (fun t => Y t p))
    (C D : ℝ≥0) (hXb : ∀ t p, ‖X t p‖ ≤ (C : ℝ))
    (hYb : ∀ t p, ‖Y t p‖ ≤ (D : ℝ)) (T : Time) :
    Tendsto (fun n => ∫ p, ∑ j ∈ Finset.range (2^n),
      (martingaleMeshIncrement X (martingaleDyadicTime T n) j p *
        martingaleMeshIncrement Y (martingaleDyadicTime T n) j p)^2 ∂P) atTop (𝓝 0) := by
  exact tendsto_integral_sum_sq_mixedMeshIncrements_of_energy F X Y hX hYA hYc D hYb T
    (meshSquaredIncrements_uniform_secondMoment F X A hX hXA hA C hXb T)

/-- Predictably weighted mixed quadratic increments, centered by the
increments of the product compensator. -/
def weightedMixedMartingaleMeshError (X Y B H : Time → Ω → ℝ) (T : Time)
    (n : ℕ) (p : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2^n), H (martingaleDyadicTime T n j) p *
    (martingaleMeshIncrement X (martingaleDyadicTime T n) j p *
      martingaleMeshIncrement Y (martingaleDyadicTime T n) j p -
      martingaleMeshIncrement B (martingaleDyadicTime T n) j p)

private theorem weightedMixedMartingaleMeshError_spec_of_energy (X Y B H : Time → Ω → ℝ)
    (hX : Martingale X F P) (hY : Martingale Y F P)
    (hXYB : Martingale (fun t p => X t p * Y t p - B t p) F P)
    (hYc : ∀ᵐ p ∂P, Continuous (fun t => Y t p))
    (hH : StronglyAdapted F H) (C D L K : ℝ≥0)
    (hXb : ∀ t p, ‖X t p‖ ≤ (C : ℝ)) (hYb : ∀ t p, ‖Y t p‖ ≤ (D : ℝ))
    (hHb : ∀ t p, ‖H t p‖ ≤ (L : ℝ))
    (hB : ∀ p (s t : Time), s ≤ t → ‖B t p - B s p‖ ≤ (K : ℝ) * ((t : ℝ) - (s : ℝ)))
    (T : Time)
    (hEnergy : ∃ B : ℝ, ∀ (g : ℕ → Time) (N : ℕ), Monotone g → g 0 = 0 → g N = T →
      MemLp (fun p => ∑ j ∈ Finset.range N, (martingaleMeshIncrement X g j p)^2) 2 P ∧
      (∫ p, (∑ j ∈ Finset.range N, (martingaleMeshIncrement X g j p)^2)^2 ∂P) ≤ B) :
    (∀ n, MemLp (weightedMixedMartingaleMeshError X Y B H T n) 2 P) ∧
    Tendsto (fun n => ∫ p, (weightedMixedMartingaleMeshError X Y B H T n p)^2 ∂P)
      atTop (𝓝 0) := by
  let g := martingaleDyadicTime T
  let U (n j : ℕ) (p : Ω) := martingaleMeshIncrement X (g n) j p *
    martingaleMeshIncrement Y (g n) j p
  let V (n j : ℕ) := martingaleMeshIncrement B (g n) j
  let R (n j : ℕ) (p : Ω) := H (g n j) p * (U n j p - V n j p)
  let d (n : ℕ) : ℝ := (T : ℝ) / (2 : ℝ)^n
  have hBa (t : Time) : StronglyMeasurable[F t] (B t) := by
    convert ((hX.stronglyMeasurable t).mul (hY.stronglyMeasurable t)).sub
      (hXYB.stronglyMeasurable t) using 1
    ext p
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have hm (n : ℕ) : Monotone (g n) := monotone_martingaleDyadicTime T n
  have hj (n j : ℕ) : g n j ≤ g n (j+1) := hm n (Nat.le_succ j)
  have hV (n j : ℕ) (p : Ω) : ‖V n j p‖ ≤ (K : ℝ) * d n := by
    have h := hB p (g n j) (g n (j+1)) (hj n j)
    rw [martingaleDyadicTime_increment] at h
    exact h
  have hU (n j : ℕ) (p : Ω) : ‖U n j p‖ ≤ ((2 : ℝ) * C) * ((2 : ℝ) * D) := by
    change ‖martingaleMeshIncrement X (g n) j p *
      martingaleMeshIncrement Y (g n) j p‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (norm_meshIncrement_le hXb _ _ _) (norm_meshIncrement_le hYb _ _ _)
      (norm_nonneg _) (by positivity)
  have hUa (n j : ℕ) : StronglyMeasurable[F (g n (j+1))] (U n j) :=
    (stronglyMeasurable_meshIncrement F _ (hm n) X hX.stronglyAdapted j).mul
      (stronglyMeasurable_meshIncrement F _ (hm n) Y hY.stronglyAdapted j)
  have hVa (n j : ℕ) : StronglyMeasurable[F (g n (j+1))] (V n j) :=
    stronglyMeasurable_meshIncrement F _ (hm n) B hBa j
  have hRa (n j : ℕ) : StronglyMeasurable[F (g n (j+1))] (R n j) :=
    ((hH _).mono (F.mono (hj n j))).mul ((hUa n j).sub (hVa n j))
  have hU₂ (n j : ℕ) : MemLp (U n j) 2 P :=
    memLp_of_uniformNorm ((hUa n j).mono (F.le _)) _ (hU n j)
  have hV₂ (n j : ℕ) : MemLp (V n j) 2 P :=
    memLp_of_uniformNorm ((hVa n j).mono (F.le _)) _ (hV n j)
  have hR₂ (n j : ℕ) : MemLp (R n j) 2 P := by
    apply memLp_of_uniformNorm ((hRa n j).mono (F.le _))
      ((L : ℝ) * ((((2 : ℝ) * C) * ((2 : ℝ) * D)) + (K : ℝ) * d n))
    intro p
    change ‖H (g n j) p * (U n j p - V n j p)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hHb _ _) ((norm_sub_le _ _).trans (add_le_add (hU _ _ _) (hV _ _ _)))
      (norm_nonneg _) L.coe_nonneg
  have hX₂ (t : Time) : MemLp (X t) 2 P :=
    memLp_of_uniformNorm ((hX.stronglyMeasurable t).mono (F.le t)) C (hXb t)
  have hY₂ (t : Time) : MemLp (Y t) 2 P :=
    memLp_of_uniformNorm ((hY.stronglyMeasurable t).mono (F.le t)) D (hYb t)
  have hR₀ (n j : ℕ) : P[R n j | F (g n j)] =ᵐ[P] 0 := by
    have hZero : P[U n j - V n j | F (g n j)] =ᵐ[P] 0 :=
      martingale_mixedIncrement_sub_compensator_condExp_zero F X Y B hX hY hX₂ hY₂ hXYB (hj n j)
    have hMul := condExp_mul_of_stronglyMeasurable_left (hH (g n j))
      ((hR₂ n j).integrable (by norm_num))
      (((hU₂ n j).sub (hV₂ n j)).integrable (by norm_num))
    filter_upwards [hMul, hZero] with p hp hz
    change (P[H (g n j) * (U n j - V n j) | F (g n j)]) p =
      (H (g n j) * P[U n j - V n j | F (g n j)]) p at hp
    change (P[H (g n j) * (U n j - V n j) | F (g n j)]) p = 0
    rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
  have hEq (n : ℕ) : (∫ p, (∑ j ∈ Finset.range (2^n), R n j p)^2 ∂P) =
      ∫ p, ∑ j ∈ Finset.range (2^n), (R n j p)^2 ∂P :=
    integral_sq_sum_eq_sum_integral_sq_of_cellCentered F _ (hm n) _
      (hRa n) (hR₂ n) (hR₀ n) _
  have hStep (n j : ℕ) (p : Ω) :
      (R n j p)^2 ≤ 2 * (L : ℝ)^2 * ((U n j p)^2 + (V n j p)^2) := by
    have hHsq : (H (g n j) p)^2 ≤ (L : ℝ)^2 := by
      rw [← sq_abs (H (g n j) p), ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (hHb _ _) 2
    change (H (g n j) p * (U n j p - V n j p))^2 ≤ _
    rw [mul_pow]
    calc
      _ ≤ (L : ℝ)^2 * (U n j p - V n j p)^2 :=
        mul_le_mul_of_nonneg_right hHsq (sq_nonneg _)
      _ ≤ (L : ℝ)^2 * (2 * ((U n j p)^2 + (V n j p)^2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (U n j p + V n j p)])
          (sq_nonneg _)
      _ = _ := by ring
  have hSqI (Q : ℕ → ℕ → Ω → ℝ) (hQ : ∀ n j, MemLp (Q n j) 2 P) (n : ℕ) :
      Integrable (fun p => ∑ j ∈ Finset.range (2^n), (Q n j p)^2) P :=
    integrable_finsetSum _ fun j _ => (hQ n j).integrable_sq
  have hEst (n : ℕ) : (∫ p, ∑ j ∈ Finset.range (2^n), (R n j p)^2 ∂P) ≤
      (2 * (L : ℝ)^2) * ((∫ p, ∑ j ∈ Finset.range (2^n), (U n j p)^2 ∂P) +
        (∫ p, ∑ j ∈ Finset.range (2^n), (V n j p)^2 ∂P)) := by
    rw [← integral_add (hSqI U hU₂ n) (hSqI V hV₂ n), ← integral_const_mul]
    apply integral_mono (hSqI R hR₂ n) (((hSqI U hU₂ n).add (hSqI V hV₂ n)).const_mul _)
    intro p
    change (∑ j ∈ Finset.range (2^n), (R n j p)^2) ≤
      (2 * (L : ℝ)^2) * ((∑ j ∈ Finset.range (2^n), (U n j p)^2) +
        (∑ j ∈ Finset.range (2^n), (V n j p)^2))
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hStep n j p
  have hULim : Tendsto (fun n => ∫ p, ∑ j ∈ Finset.range (2^n), (U n j p)^2 ∂P) atTop (𝓝 0) :=
    tendsto_integral_sum_sq_mixedMeshIncrements_of_energy F X Y hX hY.stronglyAdapted hYc
      D hYb T hEnergy
  have hVEst (n : ℕ) (p : Ω) : (∑ j ∈ Finset.range (2^n), (V n j p)^2) ≤
      (K : ℝ)^2 * d n * (T : ℝ) := by
    have hStep' (j : ℕ) : (V n j p)^2 ≤ (K : ℝ)^2 * d n *
        ((g n (j+1) : ℝ) - (g n j : ℝ)) := by
      rw [martingaleDyadicTime_increment, ← sq_abs (V n j p), ← Real.norm_eq_abs]
      change ‖V n j p‖^2 ≤ (K : ℝ)^2 * d n * d n
      calc
        _ ≤ ((K : ℝ) * d n)^2 := pow_le_pow_left₀ (norm_nonneg _) (hV n j p) 2
        _ = _ := by ring
    have hTel := Finset.sum_range_sub (fun j => (g n j : ℝ)) (2^n)
    simp only [g, martingaleDyadicTime_end, martingaleDyadicTime_zero, NNReal.coe_zero,
      sub_zero] at hTel
    rw [← hTel, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hStep' j
  have hVLim : Tendsto (fun n => ∫ p, ∑ j ∈ Finset.range (2^n), (V n j p)^2 ∂P) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · intro n
      have h := integral_mono (hSqI V hV₂ n) (integrable_const _) (hVEst n)
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h
    · simpa only [mul_zero, zero_mul] using
        (((tendsto_martingaleDyadicTime_width T).const_mul ((K : ℝ)^2)).mul_const (T : ℝ))
  refine ⟨fun n => memLp_finsetSum _ (fun j _ => hR₂ n j), ?_⟩
  change Tendsto (fun n => ∫ p, (∑ j ∈ Finset.range (2^n), R n j p)^2 ∂P) atTop (𝓝 0)
  have hLim : Tendsto (fun n => (2 * (L : ℝ)^2) *
      ((∫ p, ∑ j ∈ Finset.range (2^n), (U n j p)^2 ∂P) +
        (∫ p, ∑ j ∈ Finset.range (2^n), (V n j p)^2 ∂P))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hULim.add hVLim).const_mul (2 * (L : ℝ)^2)
  exact squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _)
    (fun n => (hEq n).le.trans (hEst n)) hLim

/-- Bounded predictable weights preserve mean-square convergence of the
centered mixed quadratic sums. The cross-bracket can be random and is only
required to have a deterministic Lipschitz bound. -/
theorem weightedMixedMartingaleMeshError_spec (X Y A B H : Time → Ω → ℝ)
    (hX : Martingale X F P) (hY : Martingale Y F P)
    (hXA : Martingale (fun t p => X t p * X t p - A t p) F P)
    (hXYB : Martingale (fun t p => X t p * Y t p - B t p) F P)
    (hA : ∀ p, Monotone (fun t => A t p))
    (hYc : ∀ᵐ p ∂P, Continuous (fun t => Y t p))
    (hH : StronglyAdapted F H) (C D L K : ℝ≥0)
    (hXb : ∀ t p, ‖X t p‖ ≤ (C : ℝ)) (hYb : ∀ t p, ‖Y t p‖ ≤ (D : ℝ))
    (hHb : ∀ t p, ‖H t p‖ ≤ (L : ℝ))
    (hB : ∀ p (s t : Time), s ≤ t → ‖B t p - B s p‖ ≤ (K : ℝ) * ((t : ℝ) - (s : ℝ)))
    (T : Time) :
    (∀ n, MemLp (weightedMixedMartingaleMeshError X Y B H T n) 2 P) ∧
    Tendsto (fun n => ∫ p, (weightedMixedMartingaleMeshError X Y B H T n p)^2 ∂P)
      atTop (𝓝 0) := by
  exact weightedMixedMartingaleMeshError_spec_of_energy F X Y B H hX hY hXYB hYc hH
    C D L K hXb hYb hHb hB T
    (meshSquaredIncrements_uniform_secondMoment F X A hX hXA hA C hXb T)

/-- For a bounded martingale with a Lipschitz square compensator, the
centered unweighted quadratic sums converge to zero in mean square.
The Lipschitz condition alone supplies the mesh second-moment estimate. -/
theorem squareMartingaleMeshError_spec_of_lipschitz
    (X A : Time → Ω → ℝ) (hX : Martingale X F P)
    (hXA : Martingale (fun t p => X t p * X t p - A t p) F P)
    (hXc : ∀ᵐ p ∂P, Continuous (fun t => X t p))
    (C K : ℝ≥0) (hXb : ∀ t p, ‖X t p‖ ≤ (C : ℝ))
    (hA : ∀ p (s t : Time), s ≤ t → ‖A t p - A s p‖ ≤ (K : ℝ) * ((t : ℝ) - (s : ℝ)))
    (T : Time) :
    (∀ n, MemLp (weightedMixedMartingaleMeshError X X A (fun _ _ => 1) T n) 2 P) ∧
    Tendsto (fun n => ∫ p, (weightedMixedMartingaleMeshError X X A (fun _ _ => 1) T n p)^2 ∂P)
      atTop (𝓝 0) :=
  weightedMixedMartingaleMeshError_spec_of_energy F X X A (fun _ _ => 1) hX hX hXA hXc
    (fun _ => stronglyMeasurable_const) C C 1 K hXb hXb (fun _ _ => by norm_num) hA T
    (meshSquaredIncrements_uniform_secondMoment_of_lipschitz F X A hX hXA C K hXb hA T)

open scoped Interval

/-- The actual weighted mixed sums converge in probability to the
integral of the bracket density against the predictable weight. The
density may jump after a stop, while the weight is pathwise continuous. -/
theorem tendstoInMeasure_weightedMixedMartingaleMesh_of_ae_monotone (X Y A B H : Time → Ω → ℝ)
    (b : ℝ → Ω → ℝ) (hX : Martingale X F P) (hY : Martingale Y F P)
    (hXA : Martingale (fun t p => X t p * X t p - A t p) F P)
    (hXYB : Martingale (fun t p => X t p * Y t p - B t p) F P)
    (hA : ∀ᵐ p ∂P, Monotone (fun t => A t p))
    (hYc : ∀ᵐ p ∂P, Continuous (fun t => Y t p))
    (hH : StronglyAdapted F H) (hHc : ∀ᵐ p ∂P, Continuous (fun t => H t p))
    (C D L K : ℝ≥0)
    (hXb : ∀ t p, ‖X t p‖ ≤ (C : ℝ)) (hYb : ∀ t p, ‖Y t p‖ ≤ (D : ℝ))
    (hHb : ∀ t p, ‖H t p‖ ≤ (L : ℝ))
    (hB : ∀ p (t : Time), B t p = ∫ r in (0 : ℝ)..(t : ℝ), b r p)
    (hb : ∀ p (t : Time), IntervalIntegrable (fun r => b r p) volume 0 (t : ℝ))
    (hKb : ∀ p r, 0 ≤ r → ‖b r p‖ ≤ (K : ℝ))
    (T : Time) :
    TendstoInMeasure P (fun n p => ∑ j ∈ Finset.range (2^n), H (martingaleDyadicTime T n j) p *
      (martingaleMeshIncrement X (martingaleDyadicTime T n) j p *
        martingaleMeshIncrement Y (martingaleDyadicTime T n) j p)) atTop
      (fun p => ∫ r in (0 : ℝ)..(T : ℝ), H r.toNNReal p * b r p) := by
  let g := martingaleDyadicTime T
  let U (n : ℕ) (p : Ω) := ∑ j ∈ Finset.range (2^n), H (g n j) p *
    (martingaleMeshIncrement X (g n) j p * martingaleMeshIncrement Y (g n) j p)
  let V (n : ℕ) (p : Ω) := ∑ j ∈ Finset.range (2^n), H (g n j) p *
    martingaleMeshIncrement B (g n) j p
  let E := weightedMixedMartingaleMeshError X Y B H T
  let J (p : Ω) := ∫ r in (0 : ℝ)..(T : ℝ), H r.toNNReal p * b r p
  have hUV (n : ℕ) (p : Ω) : U n p = E n p + V n p := by
    simp only [U, E, V, weightedMixedMartingaleMeshError, g, mul_sub, Finset.sum_sub_distrib,
      sub_add_cancel]
  have hLip (p : Ω) (s t : Time) (hst : s ≤ t) :
      ‖B t p - B s p‖ ≤ (K : ℝ) * ((t : ℝ) - (s : ℝ)) := by
    have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
    have hTel := intervalIntegral.integral_add_adjacent_intervals (hb p s)
      ((hb p s).symm.trans (hb p t))
    have he : B t p - B s p = ∫ r in (s : ℝ)..(t : ℝ), b r p := by
      rw [hB p t, hB p s]
      linarith only [hTel]
    rw [he]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (s : ℝ)) (b := (t : ℝ)) (f := fun r => b r p) (C := (K : ℝ)) fun r hr => by
        rw [uIoc_of_le hst'] at hr
        exact hKb p r (s.coe_nonneg.trans hr.1.le)
    rwa [abs_of_nonneg (sub_nonneg.mpr hst')] at hh
  have hEData := weightedMixedMartingaleMeshError_spec_of_energy F X Y B H hX hY hXYB hYc
    hH C D L K hXb hYb hHb hLip T
    (meshSquaredIncrements_uniform_secondMoment_of_ae_monotone F X A hX hXA hA C hXb T)
  have hE : TendstoInMeasure P E atTop (fun _ => 0) :=
    real_tendstoInMeasure_of_mean_square_tendsto E (fun _ => 0)
      (fun n => by simpa only [sub_zero] using hEData.1 n)
      (by simpa only [sub_zero] using hEData.2)
  have hV : ∀ᵐ p ∂P, Tendsto (fun n => V n p) atTop (𝓝 (J p)) := by
    filter_upwards [hHc] with p hp
    have h := tendsto_martingaleDyadicIntegral_weighted_primitive
      (fun t => B t p) (fun t => H t p) (fun r => b r p)
      (hB p) (hb p) hp K (hKb p) T T
    have hTerm (n : ℕ) : martingaleDyadicIntegral (fun t (_ : Unit) => B t p)
        (fun t _ => H t p) T n T () = V n p := by
      unfold martingaleDyadicIntegral
      rw [martingaleMeshIntegralProcess_eq_terminal _ _ (monotone_martingaleDyadicTime T n)
        _ _ _ (by rw [martingaleDyadicTime_end])]
      rfl
    simpa only [hTerm, min_self] using h
  have hUa (n : ℕ) : AEStronglyMeasurable (U n) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    have hg := monotone_martingaleDyadicTime T n
    have hs := (hH (g n j)).mono (F.le (g n j))
    have hx := (stronglyMeasurable_meshIncrement F (g n) hg X hX.stronglyAdapted j).mono (F.le _)
    have hy := (stronglyMeasurable_meshIncrement F (g n) hg Y hY.stronglyAdapted j).mono (F.le _)
    exact (hs.mul (hx.mul hy)).aestronglyMeasurable
  change TendstoInMeasure P U atTop J
  apply (exists_seq_tendstoInMeasure_atTop_iff hUa).mpr
  intro ns hns
  obtain ⟨φ, hφ, hφa⟩ := (hE.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hφa, hV] with p hp hVp
  simp only [hUV]
  simpa only [Function.comp_def, zero_add] using
    hp.add (hVp.comp (hns.comp hφ).tendsto_atTop)

/-- The weighted quadratic mesh convergence for an everywhere
increasing square compensator. -/
theorem tendstoInMeasure_weightedMixedMartingaleMesh (X Y A B H : Time → Ω → ℝ)
    (b : ℝ → Ω → ℝ) (hX : Martingale X F P) (hY : Martingale Y F P)
    (hXA : Martingale (fun t p => X t p * X t p - A t p) F P)
    (hXYB : Martingale (fun t p => X t p * Y t p - B t p) F P)
    (hA : ∀ p, Monotone (fun t => A t p))
    (hYc : ∀ᵐ p ∂P, Continuous (fun t => Y t p))
    (hH : StronglyAdapted F H) (hHc : ∀ᵐ p ∂P, Continuous (fun t => H t p))
    (C D L K : ℝ≥0)
    (hXb : ∀ t p, ‖X t p‖ ≤ (C : ℝ)) (hYb : ∀ t p, ‖Y t p‖ ≤ (D : ℝ))
    (hHb : ∀ t p, ‖H t p‖ ≤ (L : ℝ))
    (hB : ∀ p (t : Time), B t p = ∫ r in (0 : ℝ)..(t : ℝ), b r p)
    (hb : ∀ p (t : Time), IntervalIntegrable (fun r => b r p) volume 0 (t : ℝ))
    (hKb : ∀ p r, 0 ≤ r → ‖b r p‖ ≤ (K : ℝ))
    (T : Time) :
    TendstoInMeasure P (fun n p => ∑ j ∈ Finset.range (2^n), H (martingaleDyadicTime T n j) p *
      (martingaleMeshIncrement X (martingaleDyadicTime T n) j p *
        martingaleMeshIncrement Y (martingaleDyadicTime T n) j p)) atTop
      (fun p => ∫ r in (0 : ℝ)..(T : ℝ), H r.toNNReal p * b r p) := by
  exact tendstoInMeasure_weightedMixedMartingaleMesh_of_ae_monotone F X Y A B H b hX hY hXA hXYB
    (ae_of_all _ hA) hYc hH hHc C D L K hXb hYb hHb hB hb hKb T

end GLNSpde
