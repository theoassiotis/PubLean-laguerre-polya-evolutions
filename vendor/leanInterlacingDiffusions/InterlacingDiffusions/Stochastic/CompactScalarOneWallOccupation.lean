module

public import InterlacingDiffusions.Stochastic.CompactScalarRegularWall
public import InterlacingDiffusions.Stochastic.LinearTraceOccupationFaces
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension

/-! Zero time spent at the nondegenerate physical wall, for the actual
one-wall compact continuation. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic
open LinearTraceOccupation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {isLower : Bool} {l u : ℝ} {ξ : Ω → ℝ}

private def scalarPrefixOccupationData
    {lo hi : Ω → C(ℝ≥0, ℝ)} {ρ : Ω → ℝ≥0}
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lo hi ρ) :
    Data (ι := Unit) mΩ P where
  B := fun _ => B
  hB := fun _ => hB
  filtration := ℱ
  hBa := fun _ => hBa
  hind := fun _ => hind
  hcross := fun i j hij => (hij (Subsingleton.elim i j)).elim
  hjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
  X := fun t ω _ => S.auxiliaryPath t ω
  a := fun t ω _ => S.drift t ω
  K := fun t ω _ => S.noise t ω
  hXa := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun _ : Unit => (S.auxiliaryPath_adapted t).measurable).stronglyMeasurable
  hXc := S.auxiliaryPath_continuous.mono fun _ hc => continuous_pi (fun _ => hc)
  ha := fun _ => S.drift_integrable
  hKa := fun _ => S.noise_adapted
  hKc := fun _ => S.noise_continuous
  kL := fun _ => S.lowerPush
  kU := fun _ => S.upperPush
  hkL := fun _ => S.continuous_lower
  hkU := fun _ => S.continuous_upper
  hkL0 := fun _ => S.lower_zero
  hkU0 := fun _ => S.upper_zero
  hRa := fun _ => S.regulator_adapted
  hXI := fun _ => S.toPrefixSolution.integral_equation

/-- Almost every sample spends zero Lebesgue time at its physical reflecting
endpoint up to the exact opposite cutoff and any prescribed time cap. -/
theorem CompactScalarOneWallSolution.wall_occupation_zero
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u ξ)
    (hlu : l ≤ u) (hξ : ∀ ω, ξ ω ∈ Icc l u)
    (hb : ContinuousOn b (Icc l u)) (hσ : ContinuousOn σ (Icc l u))
    (hnondegenerate : σ (if isLower then l else u) ≠ 0) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict
      (Ioc (0 : ℝ) (compactScalarOneWallExit isLower l u (fun t ω => S.path ω t) T ω : ℝ)),
      S.path ω r.toNNReal ≠ (if isLower then l else u) := by
  classical
  let X : ℝ≥0 → Ω → ℝ := fun t ω => S.path ω t
  let τ := compactScalarOneWallExit isLower l u X T
  let e := if isLower then l else u
  have he : e ∈ Icc l u := by
    cases isLower
    · exact ⟨hlu, le_rfl⟩
    · exact ⟨le_rfl, hlu⟩
  have hτ := compactScalarOneWallExit_isStoppingTime S.adapted
    (fun ω => (S.path ω).continuous) isLower l u T
  have hτT (ω) : τ ω ≤ T := boundedClosedExitTime_le _ _ _
  have hdom : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, X t ω ∈ Icc l u := by
    filter_upwards [S.wall_bound] with ω hw t ht
    have h0 : X 0 ω ∈ Icc l u := by simpa only [X, S.initial] using hξ ω
    exact compactScalarOneWallExit_prefix_mem isLower l u (S.path ω).continuous h0 hw ht
  obtain ⟨A, hAX, hAκ⟩ := S.prefix_equation T
  let lo : Ω → C(ℝ≥0, ℝ) := compactScalarOneWall true l u
  let hi : Ω → C(ℝ≥0, ℝ) := compactScalarOneWall false l u
  let R := A.toTwoWall lo hi
    (hdom.mono fun ω h t ht => by rw [hAX]; exact (h t ht).1)
    (hdom.mono fun ω h t ht => by rw [hAX]; exact (h t ht).2)
  let D := scalarPrefixOccupationData R
  have hRpath : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, D.X t ω () = X t ω := by
    have h := R.auxiliaryPath_prefix
    filter_upwards [h] with ω hw t ht
    cases isLower <;> exact (hw t ht).trans (congrFun (congrFun hAX t) ω)
  have hRnoise : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, D.K t ω () = σ (X t ω) := by
    filter_upwards [A.noise_prefix] with ω hn t ht
    have ht' := hn t ht
    rw [hAX] at ht'
    cases isLower <;> exact ht'
  have hRdrift : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, D.a t ω () = b (X t ω) := by
    filter_upwards [A.drift_prefix] with ω hd t ht
    have ht' := hd t ht
    rw [hAX] at ht'
    cases isLower <;> exact ht'
  have hPush (t : ℝ≥0) (ω : Ω) :
      (D.kL () ω t - D.kL () ω 0) + (D.kU () ω t - D.kU () ω 0) = S.push ω t := by
    change (R.lowerPush ω t - R.lowerPush ω 0) + (R.upperPush ω t - R.upperPush ω 0) = _
    cases isLower <;> simp [R, OneWallPrefixEquation.toTwoWall, hAκ, S.push_zero]
  let k : ℝ≥0 → Ω → ℝ := fun t ω => S.push ω t
  let ρ (n : ℕ) (ω : Ω) := min (τ ω) (halfLineExitClock false (n : ℝ) k T ω)
  have hρτ (n : ℕ) (ω : Ω) : ρ n ω ≤ τ ω := min_le_left _ _
  have hρ (n : ℕ) : IsStoppingTime ℱ (fun ω => (ρ n ω : WithTop ℝ≥0)) := by
    have hStop := boundedClosedExitTime_isStoppingTime_of_continuous ℱ _
      (halfLineSensor_stronglyAdapted S.push_adapted false (n : ℝ))
      (fun ω => halfLineSensor_continuous false (n : ℝ) k ω (S.push_continuous ω)) T
    have hmin := hτ.min hStop
    simpa only [ρ, halfLineExitClock, WithTop.coe_min] using hmin
  obtain ⟨Cv, hCv⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  obtain ⟨Cb, hCb⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  let C : ℝ≥0 := Cv.toNNReal
  let G : ℝ≥0 := Cb.toNNReal
  let F : ℝ≥0 := (u - l).toNNReal
  have hOcc (n : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (ρ n ω : ℝ)),
      X r.toNNReal ω ≠ e := by
    have hBoundK : ∀ᵐ ω ∂P, ∀ t ≤ ρ n ω, ∀ i : Unit, ‖D.K t ω i‖ ≤ (C : ℝ) := by
      filter_upwards [hRnoise, hdom] with ω hk hx t ht i
      cases i
      rw [hk t (ht.trans (hρτ n ω))]
      exact (hCv _ (hx t (ht.trans (hρτ n ω)))).trans (Real.le_coe_toNNReal Cv)
    have hBoundX : ∀ᵐ ω ∂P, ∀ t ≤ ρ n ω, |D.X t ω () - e| ≤ (F : ℝ) := by
      filter_upwards [hRpath, hdom] with ω hR hx t ht
      have ht' := ht.trans (hρτ n ω)
      rw [hR t ht']
      apply (abs_le.mpr ⟨?_, ?_⟩ : |X t ω - e| ≤ u-l).trans (Real.le_coe_toNNReal _)
      · linarith [(hx t ht').1, he.2]
      · linarith [(hx t ht').2, he.1]
    have hBoundDrift : ∀ᵐ ω ∂P,
        (∫ r in Ioc (0 : ℝ) (ρ n ω : ℝ), |D.a r.toNNReal ω ()|) ≤ (G * T : ℝ≥0) := by
      filter_upwards [hRdrift, hdom] with ω hd hx
      have hi : ‖∫ r in Ioc (0 : ℝ) (ρ n ω : ℝ), |D.a r.toNNReal ω ()|‖ ≤
          (G : ℝ) * volume.real (Ioc (0 : ℝ) (ρ n ω : ℝ)) := by
        apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
        intro r hr
        have ht' := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (hρτ n ω)
        rw [hd _ ht', Real.norm_eq_abs, abs_abs]
        simpa only [← Real.norm_eq_abs] using
          (hCb _ (hx r.toNNReal ht')).trans (Real.le_coe_toNNReal Cb)
      rw [Real.volume_real_Ioc_of_le (ρ n ω).coe_nonneg, sub_zero] at hi
      exact (le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (hρτ n ω).trans (hτT ω)) G.coe_nonneg))
    have hBoundPush : ∀ᵐ ω ∂P,
        (D.kL () ω (ρ n ω) - D.kL () ω 0) + (D.kU () ω (ρ n ω) - D.kU () ω 0) ≤ (n : ℝ) := by
      apply Eventually.of_forall
      intro ω
      rw [hPush]
      apply halfLineExitClock_prefix_mem false (n : ℝ) k ω T (S.push_continuous ω)
      · simpa only [k, S.push_zero, closedHalfLine, Bool.false_eq_true, ite_false, mem_Iic]
          using (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      · exact min_le_right _ _
    have hPos : ∀ᵐ ω ∂P, ∀ t ≤ ρ n ω,
        trace (coordinateCoefficients ()) e (D.X t ω) = 0 →
        0 < quadratic (coordinateCoefficients ()) (D.K t ω) := by
      filter_upwards [hRnoise, hRpath] with ω hk hx t ht htrace
      have ht' := ht.trans (hρτ n ω)
      rw [coordinate_trace, hx t ht', sub_eq_zero] at htrace
      apply coordinate_quadratic_pos
      rwa [hk t ht', htrace]
    have h := ae_trace_ne_zero D (coordinateCoefficients ()) e (ρ n) (hρ n) T
      (fun ω => (hρτ n ω).trans (hτT ω)) (fun _ => C) F (G * T) (n : ℝ≥0)
      hBoundK (by simpa only [coordinate_trace] using hBoundX)
      (by simpa [coordinateCoefficients] using hBoundDrift)
      (by simpa [coordinateCoefficients] using hBoundPush) hPos
    filter_upwards [h, hRpath] with ω hω hp
    filter_upwards [hω, ae_restrict_mem measurableSet_Ioc] with r hr hm
    have hrt := (Real.toNNReal_le_iff_le_coe.mpr hm.2).trans (hρτ n ω)
    rw [coordinate_trace, hp _ hrt, sub_ne_zero] at hr
    exact hr
  filter_upwards [ae_all_iff.mpr hOcc] with ω hω
  obtain ⟨n, hn⟩ := exists_nat_gt (S.push ω T)
  have hq (t : ℝ≥0) (ht : t ≤ T) : 0 < halfLineSensor false (n : ℝ) k t ω :=
    sub_pos.mpr (((S.push ω).mono ht).trans_lt hn)
  have hc : halfLineExitClock false (n : ℝ) k T ω = T := by
    apply le_antisymm (boundedClosedExitTime_le _ _ _)
    by_contra! h
    exact (not_le_of_gt (hq _ h.le))
      (boundedClosedExitTime_touch _ _ _ (halfLineSensor_continuous false _ k ω (S.push_continuous ω)) h)
  have heq : ρ n ω = τ ω := by
    dsimp only [ρ]
    rw [hc, min_eq_left (hτT ω)]
  change ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (τ ω : ℝ)), X r.toNNReal ω ≠ e
  rw [← heq]
  exact hω n

/-- The original nondegenerate (BC+) coefficient at the physical endpoint
gives zero occupation for every constructed compact reflecting continuation. -/
theorem CompactScalarOneWallSolution.wall_occupation_zero_of_bcPlus
    {a : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) b isLower l u ξ)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I) (hlu : l ≤ u)
    (hξ : ∀ ω, ξ ω ∈ Icc l u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict
      (Ioc (0 : ℝ) (compactScalarOneWallExit isLower l u (fun t ω => S.path ω t) T ω : ℝ)),
      S.path ω r.toNNReal ≠ (if isLower then l else u) := by
  obtain ⟨hA, hB⟩ := D.continuousOn_compact R hdom
  exact S.wall_occupation_zero hlu hξ hB
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hA))
    (Real.sqrt_pos.2 (mul_pos (by norm_num) D.positive)).ne' T

end InterlacingDiffusions.Stochastic
