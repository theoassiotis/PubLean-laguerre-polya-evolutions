import ISDE.Finite.ParticleSquareDistanceIto

/-! The common-driver comparison without the energy stop, and the compact-time
Cauchy estimate for strict starts converging to a closed initial row. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The common-noise square distance has the same first-moment bound after
exhaustion of the bounded closed energy exits. -/
theorem particleSquareDistance_expectation_le (D : SourceBrownianBasis N Ω P)
    (X Y : ℝ≥0 → Ω → Fin N → ℝ)
    (hXa : StronglyAdapted D.filtration X) (hYa : StronglyAdapted D.filtration Y)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w)) (η : ℝ)
    (hX : AEUnscaledParticleDriftIntegrable (P := P) η X)
    (hY : AEUnscaledParticleDriftIntegrable (P := P) η Y)
    (hEX : AEUnscaledParticleEquation D η X hXa hXc)
    (hEY : AEUnscaledParticleEquation D η Y hYa hYc)
    (hStrict : ∀ᵐ w ∂P, ∀ u > 0, StrictAnti (X u w) ∧ StrictAnti (Y u w))
    (A : ℝ) (hA₀ : 0 ≤ A)
    (hInitial : (fun w => unscaledParticleSquareDistance (X 0 w) (Y 0 w)) =ᵐ[P] fun _ => A)
    (t : ℝ≥0) :
    Integrable (fun w => unscaledParticleSquareDistance (X t w) (Y t w)) P ∧
      (∫ w, unscaledParticleSquareDistance (X t w) (Y t w) ∂P) ≤
        A * Real.exp (max 0 ((N:ℝ)-η) * (t:ℝ)) := by
  let V (u : ℝ≥0) (w : Ω) := unscaledParticleSquareDistance (X u w) (Y u w)
  let R (n : ℕ) : ℝ≥0 := ((⌈A⌉₊ + n : ℕ) : ℝ≥0)
  let Z (n : ℕ) := stoppedParticleSquareDistance X Y (R n) t t
  let C := A * Real.exp (max 0 ((N:ℝ)-η) * (t:ℝ))
  have hR (n : ℕ) : A ≤ (R n : ℝ) := by
    calc
      A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ _ := by dsimp only [R]; exact_mod_cast (Nat.le_add_right ⌈A⌉₊ n)
  have hZ (n : ℕ) : Integrable (Z n) P ∧ (∫ w, Z n w ∂P) ≤ C :=
    stoppedParticleSquareDistance_expectation_le D X Y hXa hYa hXc hYc
      η hX hY hEX hEY hStrict A hA₀ hInitial (R n) t t (hR n) le_rfl
  have hnneg (u : ℝ≥0) (w : Ω) : 0 ≤ V u w := unscaledParticleSquareDistance_nonneg _ _
  have hExhaust : ∀ᵐ w ∂P, (fun n => Z n w) =ᶠ[atTop] fun _ => V t w := by
    filter_upwards [hXc, hYc] with w hwX hwY
    have hcw : Continuous (fun u => V u w) := continuous_unscaledParticleSquareDistance.comp (hwX.prodMk hwY)
    obtain ⟨B, hB⟩ := (isCompact_Icc.image hcw (s := Icc (0:ℝ≥0) t)).bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt B
    filter_upwards [eventually_ge_atTop k] with n hkn
    let f (u : ℝ≥0) (ω : Ω) := (R n:ℝ) - V u ω
    have hNo : {u | u ≤ t ∧ f u w ≤ 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro u ⟨hu, hf⟩
      have hBR : B < (R n:ℝ) := hk.trans_le (by
        dsimp only [R]
        exact_mod_cast hkn.trans (Nat.le_add_left n ⌈A⌉₊))
      have hv : V u w ≤ B := hB (mem_image_of_mem (fun s => V s w) ⟨zero_le,hu⟩)
      exact not_le_of_gt (sub_pos.mpr (hv.trans_lt hBR)) hf
    have hExit : boundedClosedExitTime f t w = t := by simp [boundedClosedExitTime, hNo]
    change V (min t (boundedClosedExitTime f t w)) w = V t w
    rw [hExit, min_self]
  have hLim : (fun w => liminf (fun n => ENNReal.ofReal (Z n w)) atTop) =ᵐ[P]
      fun w => ENNReal.ofReal (V t w) := by
    filter_upwards [hExhaust] with w hw
    exact ((tendsto_const_nhds (x := ENNReal.ofReal (V t w))).congr'
      (hw.fun_comp ENNReal.ofReal).symm).liminf_eq
  have hFatou : (∫⁻ w, ENNReal.ofReal (V t w) ∂P) ≤ ENNReal.ofReal C := by
    rw [← lintegral_congr_ae hLim]
    apply (lintegral_liminf_le' fun n => (hZ n).1.aemeasurable.ennreal_ofReal).trans
    apply liminf_le_of_frequently_le'
    apply Frequently.of_forall
    intro n
    have hZn : ∀ᵐ w ∂P, 0 ≤ Z n w := Eventually.of_forall fun _ => unscaledParticleSquareDistance_nonneg _ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ n).1 hZn]
    exact ENNReal.ofReal_le_ofReal (hZ n).2
  have hVi : Integrable (V t) P := by
    have hVm : StronglyMeasurable[D.filtration t] (V t) :=
      continuous_unscaledParticleSquareDistance.comp_stronglyMeasurable ((hXa t).prodMk (hYa t))
    refine ⟨(hVm.mono (D.filtration.le t)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hnneg t _)]
    exact hFatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hVi, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA₀ (Real.exp_nonneg _))).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hVi (Eventually.of_forall (hnneg t))]
  exact hFatou

theorem StrictParticleSolution.ae_driftIntegrable {D : SourceBrownianBasis N Ω P}
    {η : ℝ} {x : strictPositiveFiniteChamber N} (S : StrictParticleSolution D η x) :
    AEUnscaledParticleDriftIntegrable (P := P) η S.X := by
  filter_upwards [S.continuous, S.strict] with w hwc hws i s t
  have hc (j : Fin N) : Continuous (fun r : ℝ => S.X r.toNNReal w j) :=
    ((continuous_apply j).comp hwc).comp continuous_real_toNNReal
  apply Continuous.intervalIntegrable
  unfold unscaledInteractingDrift
  apply ((hc i).const_mul (-(η/2))).add continuous_const |>.add
  apply continuous_finsetSum
  intro j _
  by_cases hj : j = i
  · simpa only [interaction, ite_eq_left hj] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  · simp only [interaction, ite_eq_right hj]
    exact ((hc i).mul (hc j)).div ((hc i).sub (hc j)) fun r =>
      sub_ne_zero.mpr fun h => hj ((hws r.toNNReal).1.injective h).symm

theorem StrictParticleSolution.ae_equation_from_initial {D : SourceBrownianBasis N Ω P}
    {η : ℝ} {x : strictPositiveFiniteChamber N} (S : StrictParticleSolution D η x) :
    AEUnscaledParticleEquation D η S.X S.adapted S.continuous := by
  filter_upwards [S.initial,S.equation] with w h0 hE u i
  rw [h0]
  exact hE u i

/-- The compact-window maximal bound for the available strict solutions. -/
theorem StrictParticleSolution.squareDistance_maximal_bound {D : SourceBrownianBasis N Ω P}
    {η : ℝ} {x y : strictPositiveFiniteChamber N}
    (X : StrictParticleSolution D η x) (Y : StrictParticleSolution D η y)
    (R T : ℝ≥0) (hR : unscaledParticleSquareDistance x.val y.val ≤ (R:ℝ)) :
    (R : ℝ≥0∞) * P {w | ∃ u ≤ T, (R:ℝ) ≤ unscaledParticleSquareDistance (X.X u w) (Y.X u w)} ≤
      ENNReal.ofReal (unscaledParticleSquareDistance x.val y.val * Real.exp (max 0 ((N:ℝ)-η) * (T:ℝ))) := by
  apply particleSquareDistance_maximal_bound D X.X Y.X X.adapted Y.adapted X.continuous Y.continuous
    η X.ae_driftIntegrable Y.ae_driftIntegrable X.ae_equation_from_initial Y.ae_equation_from_initial
    _ _ (unscaledParticleSquareDistance_nonneg _ _) _ R T hR
  · filter_upwards [X.strict, Y.strict] with w hX hY u _
    exact ⟨(hX u).1, (hY u).1⟩
  · filter_upwards [X.initial,Y.initial] with w hX hY
    rw [hX, hY]

/-- Strict starts on one Brownian basis that converge to a closed start
give paths that are uniformly Cauchy in probability on each compact time window. -/
theorem StrictParticleSolution.squareDistance_cauchyInProbability {D : SourceBrownianBasis N Ω P}
    {η : ℝ} (x : WFin N) (xn : ℕ → strictPositiveFiniteChamber N)
    (hxn : Tendsto (fun n => (xn n).val) atTop (𝓝 x.val))
    (X : ∀ n, StrictParticleSolution D η (xn n)) {R : ℝ≥0} (hR : 0 < R) (T : ℝ≥0) :
    Tendsto (fun nm : ℕ × ℕ =>
      P {w | ∃ u ≤ T, (R:ℝ) ≤ unscaledParticleSquareDistance ((X nm.1).X u w) ((X nm.2).X u w)})
      ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) := by
  let l := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)
  let A (nm : ℕ × ℕ) := unscaledParticleSquareDistance (xn nm.1).val (xn nm.2).val
  let C := Real.exp (max 0 ((N:ℝ)-η) * (T:ℝ))
  have ha : Tendsto A l (𝓝 0) := by
    have hPair := (hxn.comp (tendsto_fst (f := atTop) (g := atTop))).prodMk_nhds
      (hxn.comp (tendsto_snd (f := atTop) (g := atTop)))
    have h0 : unscaledParticleSquareDistance x.val x.val = 0 :=
      (unscaledParticleSquareDistance_eq_zero_iff _ _).mpr rfl
    simpa only [A, Function.comp_def, h0] using
      (continuous_unscaledParticleSquareDistance.tendsto (x.val,x.val)).comp hPair
  have hR₀ : (R:ℝ≥0∞) ≠ 0 := by exact_mod_cast hR.ne'
  have hg₀ : Tendsto (fun nm => ENNReal.ofReal (A nm * C)) l (𝓝 0) := by
    simpa only [zero_mul, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto (0*C)).comp (ha.mul_const C)
  have hg : Tendsto (fun nm => ENNReal.ofReal (A nm * C) / (R:ℝ≥0∞)) l (𝓝 0) := by
    simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const hg₀ (Or.inr hR₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg (Eventually.of_forall fun _ => zero_le) ?_
  have hSmall : ∀ᶠ nm in l, A nm < (R:ℝ) := ha.eventually (Iio_mem_nhds (by exact_mod_cast hR))
  filter_upwards [hSmall] with nm hn
  apply (ENNReal.le_div_iff_mul_le (Or.inl hR₀) (Or.inl ENNReal.coe_ne_top)).mpr
  rw [mul_comm]
  exact (X nm.1).squareDistance_maximal_bound (X nm.2) R T hn.le

end ISDE.Finite
