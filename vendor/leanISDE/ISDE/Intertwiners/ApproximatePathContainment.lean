import ISDE.Intertwiners.FellerTimeAverage
import ISDE.Intertwiners.SemigroupPathModulus
import ISDE.Intertwiners.PathTightness
import ISDE.Intertwiners.CanonicalObservationLaws
import ISDE.Probability.PolishPath

/-! Compact containment for continuous Feller paths under uniform
semigroup approximation, without model-specific moment assumptions. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Interval NNReal Topology ZeroAtInfty ProbabilityTheory

namespace ISDE

section Embed

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

/-- Composition of a continuous path with the actual state embedding. -/
def embeddedPath (e : C(X, S)) : Path X → Path S := e.comp

theorem continuous_embeddedPath (e : C(X, S)) : Continuous (embeddedPath e) :=
  ContinuousMap.continuous_postcomp e

end Embed

private theorem measureReal_le_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    {f : Ω → ℝ} (hi : Integrable f μ) (h₀ : ∀ w, 0 ≤ f w)
    {c : ℝ} (hc : 0 < c) (hAf : ∀ w ∈ A, c ≤ f w) :
    μ.real A ≤ (∫ w, f w ∂μ) / c := by
  have hpoint (w : Ω) : A.indicator (fun _ => c) w ≤ f w := by
    by_cases h : w ∈ A
    · rw [indicator_of_mem h]
      exact hAf w h
    · rw [indicator_of_notMem h]
      exact h₀ w
  have he := integral_mono ((integrable_const c).indicator hA) hi hpoint
  rw [integral_indicator_const _ hA, smul_eq_mul] at he
  exact (le_div_iff₀ hc).mpr he

section Exit

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [LocallyCompactSpace X] [MetrizableSpace X] [SecondCountableTopology X]
  {P : MarkovSemigroup X} {μ : ProbabilityMeasure (Path X)}

private theorem stopped_average_exit_bound (F : IsFeller P) (hM : StrongMarkovLaw P μ)
    {L : Time} (hL : 0 < L) (f : C₀(X, ℝ)) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (T : Time) :
    let u := fellerTimeAverage F L f
    μ.toMeasure.real {p | ∃ t ≤ T, u (p t) < 1 / 4} ≤
      6 * (1 - ∫ p, u (p 0) ∂μ.toMeasure) + 2 * (T : ℝ) / (L : ℝ) := by
  let u := fellerTimeAverage F L f
  let τ := pathTestExitTime u.toContinuousMap (1 / 2) T (fun _ => 0)
  have hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)) :=
    isStoppingTime_pathTestExitTime _ _ _ (isStoppingTime_const _ (0 : Time))
  have hτm : Measurable τ := WithTop.measurable_untopA.comp hτ.measurable'
  have hcap (p : Path X) : τ p ≤ T := pathTestExitTime_le_cap _ _ _ _ _
  have hu (x : X) : u x ∈ Icc (0 : ℝ) 1 := fellerTimeAverage_mem_unitInterval F hL f hf x
  let A := {p : Path X | u (p 0) < 3 / 4}
  let B := {p : Path X | u (p (τ p)) ≤ 1 / 2}
  have hA : MeasurableSet A :=
    measurableSet_lt (u.continuous.measurable.comp (ContinuousMap.measurable_eval 0)) measurable_const
  have hUτ : Measurable (fun p : Path X => u (p (τ p))) :=
    u.continuous.measurable.comp (continuous_eval.measurable.comp (measurable_id.prodMk hτm))
  have hB : MeasurableSet B := measurableSet_le hUτ measurable_const
  have hInc : {p : Path X | ∃ t ≤ T, u (p t) < 1 / 4} ⊆ A ∪ B := by
    rintro p ⟨t, ht, ht'⟩
    by_cases hp : p ∈ A
    · exact Or.inl hp
    · have hp' : 3 / 4 ≤ u (p 0) := le_of_not_gt hp
      have hτt : τ p < t := by
        by_contra! hle
        have hh := norm_through_pathTestExitTime u.toContinuousMap
          (by norm_num : (0 : ℝ) ≤ 1 / 2) T (fun _ => 0) p bot_le hle
        change ‖u (p t) - u (p 0)‖ ≤ 1 / 2 at hh
        rw [Real.norm_eq_abs, abs_of_neg (by linarith only [hp', ht'])] at hh
        linarith only [hh, hp', ht']
      have hh := norm_at_pathTestExitTime u.toContinuousMap (by norm_num : (0 : ℝ) < 1 / 2)
        T (fun _ => 0) p (hτt.trans_le ht)
      change ‖u (p (τ p)) - u (p 0)‖ = 1 / 2 at hh
      have hn : u (p (τ p)) - u (p 0) < 0 := by
        by_contra! hn
        rw [Real.norm_of_nonneg hn] at hh
        linarith only [hh, hp', (hu (p (τ p))).2]
      rw [Real.norm_eq_abs, abs_of_neg hn] at hh
      exact Or.inr (show u (p (τ p)) ≤ 1 / 2 by linarith only [hh, (hu (p 0)).2])
  have hI {g : Path X → ℝ} (hm : Measurable g) (hg : ∀ p, g p ∈ Icc (0 : ℝ) 1) :
      Integrable g μ.toMeasure :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (hg p).1]; exact (hg p).2)
  have hIA : Integrable (fun p : Path X => u (p 0)) μ.toMeasure :=
    hI (u.continuous.measurable.comp (ContinuousMap.measurable_eval 0)) (fun p => hu (p 0))
  have hIB := hI hUτ (fun p => hu (p (τ p)))
  have hAp := measureReal_le_integral_bound hA ((integrable_const (1 : ℝ)).sub hIA)
    (fun p => sub_nonneg.mpr (hu (p 0)).2) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun p hp => by
      have hp' : u (p 0) < 3 / 4 := hp
      change 1 / 4 ≤ 1 - u (p 0)
      linarith only [hp'])
  have hBp := measureReal_le_integral_bound hB ((integrable_const (1 : ℝ)).sub hIB)
    (fun p => sub_nonneg.mpr (hu (p (τ p))).2) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun p hp => by
      have hp' : u (p (τ p)) ≤ 1 / 2 := hp
      change 1 / 2 ≤ 1 - u (p (τ p))
      linarith only [hp'])
  change μ.toMeasure.real A ≤ (∫ p, 1 - u (p 0) ∂μ.toMeasure) / (1 / 4) at hAp
  change μ.toMeasure.real B ≤ (∫ p, 1 - u (p (τ p)) ∂μ.toMeasure) / (1 / 2) at hBp
  rw [integral_sub (integrable_const _) hIA, integral_const, probReal_univ, one_smul] at hAp
  rw [integral_sub (integrable_const _) hIB, integral_const, probReal_univ, one_smul] at hBp
  have hStop := hM.integral_fellerTimeAverage_stopped_ge F hL f hf τ hτ T hcap
  change (∫ p, u (p 0) ∂μ.toMeasure) - (T : ℝ) / (L : ℝ) ≤
    ∫ p, u (p (τ p)) ∂μ.toMeasure at hStop
  have hMeas := (measureReal_mono hInc).trans (measureReal_union_le A B (μ := μ.toMeasure))
  change μ.toMeasure.real {p | ∃ t ≤ T, u (p t) < 1 / 4} ≤
    6 * (1 - ∫ p, u (p 0) ∂μ.toMeasure) + 2 * (T : ℝ) / (L : ℝ)
  rw [mul_div_assoc]
  linarith only [hAp, hBp, hMeas, hStop]

end Exit

section Approximation

variable {S : Type*} {E : ℕ → Type*}
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
  [PolishSpace S] [SigmaCompactSpace S]
  [∀ n, TopologicalSpace (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
  [∀ n, LocallyCompactSpace (E n)] [∀ n, PolishSpace (E n)]
  {P : MarkovSemigroup S} {Pₙ : ∀ n, MarkovSemigroup (E n)}
  (F : IsFeller P) (Fn : ∀ n, IsFeller (Pₙ n)) (Q : ∀ n, PathFamily (Pₙ n))
  (e : ∀ n, C(E n, S)) (π : ∀ n, C₀(S, ℝ) →L[ℝ] C₀(E n, ℝ))
  (hπ : ∀ n f x, π n f x = f (e n x)) (hApprox : UniformSemigroupApproximation F Fn π)

/-- Finite paths pushed forward by the given actual embedding. -/
noncomputable def embeddedFinitePathLaw (ν : ∀ n, ProbabilityMeasure (E n)) (n : ℕ) :
    ProbabilityMeasure (Path S) :=
  (pathLaw (Q n) (ν n)).map (embeddedPath (e n))

include hApprox in
private theorem fellerTimeAverage_approximation {L : Time} (hL : 0 < L) (f : C₀(S, ℝ)) :
    Tendsto (fun n => ‖fellerTimeAverage (Fn n) L (π n f) -
      π n (fellerTimeAverage F L f)‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hApprox f L (ε / 2) (half_pos hε)] with n hn
  let g (r : ℝ) := (Fn n).operator r.toNNReal (π n f)
  let h (r : ℝ) := F.operator r.toNNReal f
  have hg : IntervalIntegrable g volume 0 (L : ℝ) :=
    (((Fn n).continuous_operator _).comp continuous_real_toNNReal).intervalIntegrable _ _
  have hh : IntervalIntegrable h volume 0 (L : ℝ) :=
    ((F.continuous_operator _).comp continuous_real_toNNReal).intervalIntegrable _ _
  have hp := (π n).intervalIntegral_comp_comm hh
  have hl : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
    (a := (0 : ℝ)) (b := (L : ℝ)) (f := fun r => g r - π n (h r)) (by
      intro r hr
      rw [uIoc_of_le hl.le] at hr
      exact (hn r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)).le)
  rw [sub_zero, abs_of_nonneg hl.le] at hnorm
  have heq : fellerTimeAverage (Fn n) L (π n f) - π n (fellerTimeAverage F L f) =
      (L : ℝ)⁻¹ • ∫ r in (0 : ℝ)..(L : ℝ), g r - π n (h r) := by
    change (L : ℝ)⁻¹ • (∫ r in (0 : ℝ)..(L : ℝ), g r) -
      π n ((L : ℝ)⁻¹ • (∫ r in (0 : ℝ)..(L : ℝ), h r)) = _
    have hc : Continuous h := (F.continuous_operator _).comp continuous_real_toNNReal
    have hi : IntervalIntegrable (fun r => π n (h r)) volume 0 (L : ℝ) :=
      ((π n).continuous.comp hc).intervalIntegrable _ _
    rw [map_smul, ← hp, intervalIntegral.integral_sub hg hi]
    exact (smul_sub ((L : ℝ)⁻¹) (∫ r in (0 : ℝ)..(L : ℝ), g r)
      (∫ r in (0 : ℝ)..(L : ℝ), π n (h r))).symm
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), heq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hl.le)]
  have h := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hl.le)
  have he : (L : ℝ)⁻¹ * (ε / 2 * (L : ℝ)) = ε / 2 := by field_simp
  rw [he] at h
  exact h.trans_lt (half_lt_self hε)

include hπ hApprox in
/-- Compact containment for sufficiently high rank, under the actual
initial weak convergence and the uniform finite semigroup approximation. -/
theorem eventually_isCompact_containment_of_semigroupApproximation
    (ν : ∀ n, ProbabilityMeasure (E n)) {m : ProbabilityMeasure S}
    (hν : Tendsto (fun n => (ν n).map (e n)) atTop (𝓝 m))
    (T : Time) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set S, IsCompact K ∧ ∀ᶠ n in atTop,
      (embeddedFinitePathLaw Q e ν n).toMeasure.real (pathRangeExit T K) ≤ ε := by
  let d := ε / 32
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨l,hl⟩ := exists_nat_gt ((T : ℝ) / d)
  let L : Time := l
  have hLr : (L : ℝ) = (l : ℝ) := NNReal.coe_natCast _
  have hLp : 0 < (L : ℝ) := by rw [hLr]; exact (div_nonneg T.coe_nonneg hd.le).trans_lt hl
  have hL : 0 < L := NNReal.coe_pos.mp hLp
  have hTL : (T : ℝ) / (L : ℝ) ≤ d := by
    apply (div_le_iff₀ hLp).mpr
    rw [mul_comm, hLr]
    exact ((div_lt_iff₀ hd).mp hl).le
  obtain ⟨f,hf,hMean⟩ := exists_fellerTimeAverage_integral_gt F hL m (show 1 - d < 1 by linarith)
  let u := fellerTimeAverage F L f
  let K : Set S := {x | (1 / 8 : ℝ) ≤ u x}
  have hKu : IsCompact K := by
    obtain ⟨A,hA,hSub⟩ := Filter.mem_cocompact'.mp (show {x | dist (u x) 0 < (1 / 8 : ℝ)} ∈
        Filter.cocompact S from (zero_at_infty u) (Metric.ball_mem_nhds _ (by norm_num)))
    apply hA.of_isClosed_subset (isClosed_le continuous_const u.continuous)
    intro x hx
    apply hSub
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt]
    exact hx.trans (le_abs_self _)
  refine ⟨K,hKu,?_⟩
  have hI := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction u.toBCF).tendsto m).comp hν
  have hI' : ∀ᶠ n in atTop, (∫ x, u x ∂m.toMeasure) - d <
      ∫ x, u x ∂((ν n).map (e n)).toMeasure :=
    hI.eventually (Ioi_mem_nhds (sub_lt_self _ hd))
  have hSmall := fellerTimeAverage_approximation F Fn π hApprox hL f
  have hSmall' : ∀ᶠ n in atTop, ‖fellerTimeAverage (Fn n) L (π n f) - π n u‖ < min d (1 / 8) :=
    hSmall.eventually (Iio_mem_nhds (lt_min hd (by norm_num)))
  filter_upwards [hI', hSmall'] with n hIn hn
  let ρ := pathLaw (Q n) (ν n)
  let uₙ := fellerTimeAverage (Fn n) L (π n f)
  have hfₙ (x : E n) : π n f x ∈ Icc (0 : ℝ) 1 := by rw [hπ]; exact hf _
  have hDiff (x : E n) : |uₙ x - u (e n x)| ≤ min d (1 / 8) := by
    have h := (uₙ - π n u).toBCF.norm_coe_le_norm x
    change ‖uₙ x - π n u x‖ ≤ ‖uₙ - π n u‖ at h
    rw [hπ, Real.norm_eq_abs] at h
    exact h.trans hn.le
  have hU : 1 - 3 * d ≤ ∫ p, uₙ (p 0) ∂ρ.toMeasure := by
    have he : (∫ p, uₙ (p 0) ∂ρ.toMeasure) = ∫ x, uₙ x ∂(ν n).toMeasure := by
      have hTime : ρ.toMeasure.map (fun p : Path (E n) => p 0) = (ν n).toMeasure :=
        congrArg ProbabilityMeasure.toMeasure (timeLaw_zero_of_pathLaw (Q n) (ν n))
      calc
        _ = ∫ x, uₙ x ∂ρ.toMeasure.map (fun p : Path (E n) => p 0) :=
          (integral_map (f := fun x => uₙ x) (ContinuousMap.measurable_eval (0 : Time)).aemeasurable
            uₙ.continuous.measurable.aestronglyMeasurable).symm
        _ = _ := by rw [hTime]
    rw [he]
    have hMap : (∫ x, u x ∂((ν n).map (e n)).toMeasure) = ∫ x, u (e n x) ∂(ν n).toMeasure := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_map (f := fun x => u x) (e n).continuous.measurable.aemeasurable
        u.continuous.measurable.aestronglyMeasurable
    rw [hMap] at hIn
    have huₙ : Integrable (fun x => uₙ x) (ν n).toMeasure := uₙ.toBCF.integrable (ν n).toMeasure
    have hu' : Integrable (fun x => u (e n x)) (ν n).toMeasure :=
      (u.toBCF.compContinuous (e n)).integrable (ν n).toMeasure
    have hh := integral_mono_ae (hu'.sub (integrable_const d)) huₙ
      (Eventually.of_forall fun x => by
        have h := (abs_le.mp (hDiff x)).1.trans' (neg_le_neg (min_le_left _ _))
        change u (e n x) - d ≤ uₙ x
        linarith only [h])
    change (∫ x, u (e n x) - d ∂(ν n).toMeasure) ≤ ∫ x, uₙ x ∂(ν n).toMeasure at hh
    rw [integral_sub hu' (integrable_const d), integral_const, probReal_univ, one_smul] at hh
    change 1 - d < ∫ x, u x ∂m.toMeasure at hMean
    linarith only [hMean, hIn, hh]
  have hInc : embeddedPath (e n) ⁻¹' pathRangeExit T K ⊆
      {p : Path (E n) | ∃ t ≤ T, uₙ (p t) < 1 / 4} := by
    rintro p ⟨t,ht,hpt⟩
    have ho : u (e n (p t)) < 1 / 8 := lt_of_not_ge hpt
    have hm := (abs_le.mp (hDiff (p t))).2.trans (min_le_right _ _)
    exact ⟨t,ht,by linarith only [ho,hm]⟩
  have hOpen : MeasurableSet (pathRangeExit T K) :=
    by simpa only [compl_compl] using (isClosed_compl_pathRangeExit T hKu.isClosed).isOpen_compl.measurableSet
  change ((ρ.map (embeddedPath (e n))).toMeasure).real (pathRangeExit T K) ≤ ε
  rw [ProbabilityMeasure.toMeasure_map, Measure.real,
    Measure.map_apply (continuous_embeddedPath (e n)).measurable hOpen]
  have hMeas := (measureReal_mono (μ := ρ.toMeasure) hInc).trans
    (stopped_average_exit_bound (Fn n) ((Q n).strongMarkov (ν n)) hL (π n f) hfₙ T)
  change ρ.toMeasure.real (embeddedPath (e n) ⁻¹' pathRangeExit T K) ≤ ε
  change ρ.toMeasure.real (embeddedPath (e n) ⁻¹' pathRangeExit T K) ≤
    6 * (1 - ∫ p, uₙ (p 0) ∂ρ.toMeasure) + 2 * (T : ℝ) / (L : ℝ) at hMeas
  have hTL' : 2 * (T : ℝ) / (L : ℝ) ≤ 2 * d := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hTL (by norm_num)
  linarith only [hMeas, hU, hTL', hε, show d = ε / 32 from rfl]

end Approximation

end ISDE
