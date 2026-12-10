module

public import HuaPickrell.FiniteFeller
public import HuaPickrell.PathComparison
public import HuaPickrell.FinitePaths
import LaguerreEvolution.Internal.BrownianIncrements
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Time-zero and compact-return estimates for the finite Feller proof. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology ZeroAtInfty

namespace HuaPickrell

universe u

private theorem integral_eq_kernelAction_of_transition
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : BrownianBasis n Ω μ} {P : MarkovSemigroup (Chamber n)}
    {X : Time → Ω → Chamber n} {x : Chamber n} (hLaw : HasTransitionLaw D P X)
    (hXa : StronglyAdapted D.filtration X) (hX0 : X 0 =ᵐ[μ] fun _ => x)
    (f : C₀(Chamber n, ℝ)) (t : Time) :
    (∫ ω, f (X t ω) ∂μ) = kernelAction (P.kernel t) f x := by
  have hm : Measurable (X t) := ((hXa t).mono (D.filtration.le t)).measurable
  rw [kernelAction, ← measure_map_eq_kernel_of_initial hLaw hX0 t]
  exact (integral_map (μ := μ) hm.aemeasurable (f := ⇑f)
    f.continuous.aestronglyMeasurable).symm

set_option backward.isDefEq.respectTransparency false in
/-- Joint time-zero continuity of the finite kernel action, using a common Brownian basis.
The fixed positive-time continuity in the paper is treated by the determinant argument. -/
theorem continuousAt_zero_kernelAction_of_realizesHPSDE {n : ℕ} {s : ℂ}
    {P : MarkovSemigroup (Chamber n)} (hP : RealizesHPSDE.{u} s n P)
    (f : C₀(Chamber n, ℝ)) (x : Chamber n) :
    ContinuousAt (fun z : Time × Chamber n => kernelAction (P.kernel z.1) f z.2) (0, x) := by
  classical
  apply tendsto_iff_seq_tendsto.mpr
  intro a ha
  obtain ⟨Ω, m, μ, hμ, ⟨D⟩⟩ := exists_brownianBasis.{u} n
  let _ : MeasurableSpace Ω := m
  let _ : IsProbabilityMeasure μ := hμ
  obtain ⟨X, hX, _⟩ := hP Ω μ D x
  choose Y hY hLaws using fun k => hP Ω μ D (a k).2
  obtain ⟨C, _, hcmp⟩ := isHPSolution_synchronous.{u} s n
  have hTime : Tendsto (fun k => (a k).1) atTop (𝓝 (0 : Time)) := continuous_fst.continuousAt.tendsto.comp ha
  have hStart : Tendsto (fun k => (a k).2) atTop (𝓝 x) := continuous_snd.continuousAt.tendsto.comp ha
  let E (k : ℕ) := (∑ i, ((arsinhChamber (a k).2).val i - (arsinhChamber x).val i) ^ 2) *
    Real.exp (C * ((a k).1 : ℝ))
  have hE : Tendsto E atTop (𝓝 0) := by
    have hcont : Continuous (fun z : Chamber n => ∑ i,
        ((arsinhChamber z).val i - (arsinhChamber x).val i) ^ 2) :=
      continuous_finsetSum _ fun i _ =>
        ((((continuous_apply i).comp continuous_subtype_val).comp
          (continuous_arsinhChamber n)).sub continuous_const).pow 2
    have he := hcont.continuousAt.tendsto.comp hStart
    have ht := Real.continuous_exp.continuousAt.tendsto.comp
      ((NNReal.continuous_coe.continuousAt.tendsto.comp hTime).const_mul C)
    simpa only [E, Function.comp_apply, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
      zero_mul] using he.mul ht
  have hYlimit : ∀ᵐ ω ∂μ, Tendsto (fun k => Y k (a k).1 ω) atTop (𝓝 x) := by
    filter_upwards [hX.1.1.initial, hX.1.1.continuous,
      ae_all_iff.mpr (fun k => hcmp D (hY k).1 hX.1)] with ω h0 hc hcmpω
    have hBase : Tendsto (fun k => arsinhChamber (X (a k).1 ω)) atTop
        (𝓝 (arsinhChamber x)) := by
      have hh : Tendsto (fun k => arsinhChamber (X (a k).1 ω)) atTop
          (𝓝 (arsinhChamber (X 0 ω))) :=
        ((continuous_arsinhChamber n).comp hc).continuousAt.tendsto.comp hTime
      rwa [h0] at hh
    have hTrans : Tendsto (fun k => arsinhChamber (Y k (a k).1 ω)) atTop
        (𝓝 (arsinhChamber x)) := by
      apply tendsto_subtype_rng.mpr
      apply tendsto_pi_nhds.mpr
      intro i
      let F := fun k => (arsinhChamber (Y k (a k).1 ω)).val i -
        (arsinhChamber (X (a k).1 ω)).val i
      have hF : Tendsto F atTop (𝓝 0) := by
        have hle (k : ℕ) : ‖F k‖ ≤ Real.sqrt (E k) := by
          have hs := Finset.single_le_sum (s := Finset.univ) (fun j _ =>
            sq_nonneg ((arsinhChamber (Y k (a k).1 ω)).val j -
              (arsinhChamber (X (a k).1 ω)).val j)) (Finset.mem_univ i)
          have hb : F k ^ 2 ≤ E k := hs.trans (hcmpω k (a k).1)
          have hnonneg := (sq_nonneg (F k)).trans hb
          apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
          rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hnonneg]
          exact hb
        apply squeeze_zero_norm hle
        have hsqrt : Tendsto (fun k => Real.sqrt (E k)) atTop (𝓝 (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hE
        rwa [Real.sqrt_zero] at hsqrt
      have hBase' := (((continuous_apply i).comp continuous_subtype_val).continuousAt.tendsto.comp hBase)
      simpa only [F, Function.comp_apply, sub_add_cancel, zero_add] using hF.add hBase'
    have hh : Tendsto (fun k => sinhChamber (arsinhChamber (Y k (a k).1 ω))) atTop
        (𝓝 (sinhChamber (arsinhChamber x))) :=
      (continuous_sinhChamber n).continuousAt.tendsto.comp hTrans
    simpa only [sinhChamber_arsinhChamber] using hh
  have hInt (k : ℕ) : (∫ ω, f (Y k (a k).1 ω) ∂μ) =
      kernelAction (P.kernel (a k).1) f (a k).2 :=
    integral_eq_kernelAction_of_transition (hLaws k) (hY k).1.1.adapted (hY k).1.1.initial f _
  have hLim : Tendsto (fun k => ∫ ω, f (Y k (a k).1 ω) ∂μ) atTop (𝓝 (∫ _ : Ω, f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f.toBCF‖)
    · intro k
      exact (f.continuous.measurable.comp
        (((hY k).1.1.adapted (a k).1).mono (D.filtration.le (a k).1)).measurable).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      exact Eventually.of_forall fun ω => f.toBCF.norm_coe_le_norm _
    · exact hYlimit.mono fun _ h => f.continuous.continuousAt.tendsto.comp h
  rw [integral_const, probReal_univ, one_smul] at hLim
  have hAtZero : kernelAction (P.kernel 0) f x = f x := by
    rw [P.zero, kernelAction, Kernel.id_apply]
    exact integral_dirac (⇑f) x
  change Tendsto (fun k => kernelAction (P.kernel (a k).1) f (a k).2) atTop
    (𝓝 (kernelAction (P.kernel 0) f x))
  rw [hAtZero]
  exact hLim.congr fun k => hInt k

private theorem extreme_additiveDrift_bounds (s : ℂ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Chamber (m + 1),
      additiveParticleDrift s 0 y ≤ C ∧ -C ≤ additiveParticleDrift s (Fin.last m) y := by
  obtain ⟨L, hL⟩ := exists_bound_lampertiRemainder s (m + 1) 0
  obtain ⟨U, hU⟩ := exists_bound_lampertiRemainder s (m + 1) (Fin.last m)
  refine ⟨|L| + |U|, by positivity, fun y => ?_⟩
  have hlo : reciprocalDrift 0 y.val ≤ 0 :=
    Finset.sum_nonpos fun j _ => div_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sub_nonpos.mpr (y.property (Fin.zero_le j)))
  have hhi : 0 ≤ reciprocalDrift (Fin.last m) y.val :=
    Finset.sum_nonneg fun j _ => div_nonneg (by norm_num)
      (sub_nonneg.mpr (y.property (Fin.le_last j)))
  have hlow := (le_abs_self (lampertiRemainder s (m + 1) 0 y.val)).trans (hL y.val)
  have hhigh := (neg_abs_le (lampertiRemainder s (m + 1) (Fin.last m) y.val))
  have hU' := hU y.val
  simp only [additiveParticleDrift]
  constructor
  · linarith [abs_nonneg U, le_abs_self L]
  · linarith [abs_nonneg L, le_abs_self U]

theorem compact_norm_sublevel_chamber (n : ℕ) (R : ℝ) :
    IsCompact {y : Chamber n | ‖y.val‖ ≤ R} := by
  have hClosed : IsClosed {y : Fin n → ℝ | Monotone y} := isClosed_monotone
  have hS : {y : Chamber n | ‖y.val‖ ≤ R} =
      (Subtype.val : Chamber n → Fin n → ℝ) ⁻¹' Metric.closedBall 0 R := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right]
  rw [hS]
  have hRange : range (Subtype.val : Chamber n → Fin n → ℝ) = {y | Monotone y} := by
    ext y
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  have hemb : Topology.IsInducing (Subtype.val : Chamber n → Fin n → ℝ) :=
    Topology.IsEmbedding.subtypeVal.isInducing
  exact hemb.isCompact_preimage (hRange.symm ▸ hClosed) (isCompact_closedBall _ _)

private theorem brownian_square_tail_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (D : BrownianBasis n Ω μ) (i : Fin n)
    (t : Time) {A : ℝ} (hA : 0 < A) :
    μ.real {ω | A ^ 2 ≤ (D.B i t ω - D.B i 0 ω) ^ 2} ≤ (t : ℝ) / A ^ 2 := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ω => (D.B i t ω - D.B i 0 ω) ^ 2)
    (Eventually.of_forall fun _ => sq_nonneg _)
    (LaguerreGeneral.Internal.brownian_increment_memLp_two (D.brownian i).toIsPreBrownianReal 0 t).integrable_sq (A ^ 2)
  rw [LaguerreGeneral.Internal.brownian_increment_integral_sq (D.brownian i).toIsPreBrownianReal 0 t bot_le,
    NNReal.coe_zero, sub_zero] at h
  exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using h)

set_option backward.isDefEq.respectTransparency false in
/-- Uniform bounded-time compact escape follows from the one-sided reciprocal drifts
of the extreme transformed coordinates and the variance of the Brownian increments. -/
theorem uniform_compact_escape_of_realizesHPSDE {n : ℕ} (hn : 0 < n) {s : ℂ}
    {P : MarkovSemigroup (Chamber n)} (hP : RealizesHPSDE.{u} s n P)
    (T : Time) (K : Set (Chamber n)) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Set (Chamber n), IsCompact L ∧
      ∀ t : Time, t ≤ T → ∀ x ∉ L, (P.kernel t x).real K < ε := by
  classical
  obtain _ | m := n
  · omega
  obtain ⟨C, hC, hDrift⟩ := extreme_additiveDrift_bounds s m
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn
    (continuous_subtype_val.comp (continuous_arsinhChamber (m + 1))).continuousOn
  let R := max R₀ 0
  have hR : ∀ y ∈ K, ‖(arsinhChamber y).val‖ ≤ R :=
    fun y hy => (hR₀ y hy).trans (le_max_left _ _)
  let A := Real.sqrt (((T : ℝ) + 1) / ε)
  have hA : 0 < A := Real.sqrt_pos.mpr (div_pos (by positivity) hε)
  have hA2 : A ^ 2 = ((T : ℝ) + 1) / ε := Real.sq_sqrt (by positivity)
  let M := R + C * (T : ℝ) + Real.sqrt 2 * A
  have hM : 0 ≤ M := by dsimp only [M, R]; positivity
  let L : Set (Chamber (m + 1)) := sinhChamber '' {y : Chamber (m + 1) | ‖y.val‖ ≤ M}
  refine ⟨L, (compact_norm_sublevel_chamber _ _).image (continuous_sinhChamber _), ?_⟩
  intro t ht x hx
  let lo : Fin (m + 1) := 0
  let hi : Fin (m + 1) := Fin.last m
  have hExtreme : (arsinhChamber x).val lo < -M ∨ M < (arsinhChamber x).val hi := by
    by_contra! h
    apply hx
    refine ⟨arsinhChamber x, ?_, sinhChamber_arsinhChamber x⟩
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨h.1.trans ((arsinhChamber x).property (Fin.zero_le i)),
      ((arsinhChamber x).property (Fin.le_last i)).trans h.2⟩
  obtain ⟨Ω, ms, μ, hμ, ⟨D⟩⟩ := exists_brownianBasis.{u} (m + 1)
  let _ : MeasurableSpace Ω := ms
  let _ : IsProbabilityMeasure μ := hμ
  obtain ⟨X, hX, hLaw⟩ := hP Ω μ D x
  have hMapp : (P.kernel t x).real K = μ.real (X t ⁻¹' K) := by
    rw [measureReal_def, measureReal_def, ← measure_map_eq_kernel_of_initial hLaw hX.1.1.initial t,
      Measure.map_apply ((hX.1.1.adapted t).mono (D.filtration.le t)).measurable hK.measurableSet]
  have hSqrt : 0 < Real.sqrt 2 := by positivity
  have hCT : C * (t : ℝ) ≤ C * (T : ℝ) := mul_le_mul_of_nonneg_left ht hC
  have hEvent : ∃ i : Fin (m + 1),
      (X t ⁻¹' K) ≤ᵐ[μ] {ω | A ^ 2 ≤ (D.B i t ω - D.B i 0 ω) ^ 2} := by
    rcases hExtreme with hlo | hhi
    · refine ⟨lo, ?_⟩
      filter_upwards [arsinh_equation_of_isHPSolution D hX.1] with ω hω
      intro hmem
      have hy := hR (X t ω) hmem
      have hy' : -R ≤ (arsinhChamber (X t ω)).val lo :=
        (abs_le.mp ((norm_le_pi_norm (arsinhChamber (X t ω)).val lo).trans hy)).1
      have hIc := intervalIntegral.integral_mono_on t.coe_nonneg (hω t lo).1
        (intervalIntegrable_const (c := C)) (fun _ _ => (hDrift _).1)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hIc
      rw [intervalIntegral.integral_of_le t.coe_nonneg] at hIc
      have he := (hω t lo).2
      have hmul : Real.sqrt 2 * A ≤ Real.sqrt 2 * (D.B lo t ω - D.B lo 0 ω) := by
        dsimp only [M] at hlo
        linarith only [hlo, he, hy', hIc, hCT]
      have hb := (mul_le_mul_iff_right₀ hSqrt).mp hmul
      exact (sq_le_sq₀ hA.le (hA.le.trans hb)).mpr hb
    · refine ⟨hi, ?_⟩
      filter_upwards [arsinh_equation_of_isHPSolution D hX.1] with ω hω
      intro hmem
      have hy := hR (X t ω) hmem
      have hy' : (arsinhChamber (X t ω)).val hi ≤ R :=
        (abs_le.mp ((norm_le_pi_norm (arsinhChamber (X t ω)).val hi).trans hy)).2
      have hIc := intervalIntegral.integral_mono_on t.coe_nonneg
        (intervalIntegrable_const (c := -C)) (hω t hi).1 (fun _ _ => (hDrift _).2)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg,
        intervalIntegral.integral_of_le t.coe_nonneg] at hIc
      have he := (hω t hi).2
      have hmul : Real.sqrt 2 * A ≤ Real.sqrt 2 * -(D.B hi t ω - D.B hi 0 ω) := by
        dsimp only [M] at hhi
        rw [mul_neg]
        linarith only [hhi, he, hy', hIc, hCT]
      have hb := (mul_le_mul_iff_right₀ hSqrt).mp hmul
      simpa only [neg_sq] using (sq_le_sq₀ hA.le (hA.le.trans hb)).mpr hb
  obtain ⟨i, hiEvent⟩ := hEvent
  rw [hMapp]
  calc
    _ ≤ μ.real {ω | A ^ 2 ≤ (D.B i t ω - D.B i 0 ω) ^ 2} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hiEvent)
    _ ≤ (t : ℝ) / A ^ 2 := brownian_square_tail_le D i t hA
    _ ≤ (T : ℝ) / A ^ 2 := div_le_div_of_nonneg_right ht (sq_nonneg _)
    _ < ε := by
      apply (div_lt_iff₀ (by positivity : 0 < A ^ 2)).mpr
      rw [hA2]
      calc
        _ < (T : ℝ) + 1 := lt_add_one _
        _ = ε * (((T : ℝ) + 1) / ε) := by field_simp [hε.ne']

/-- In the source's determinant proof of Lemma 4.3, the positive-time
closed-start action continuity is the remaining analytic premise. -/
theorem isFeller_of_realizes_and_fixedTime_continuity {n : ℕ} (hn : 0 < n) {s : ℂ}
    {P : MarkovSemigroup (Chamber n)} (hP : RealizesHPSDE.{u} s n P)
    (hContinuous : ∀ t : Time, 0 < t → ∀ f : C₀(Chamber n, ℝ),
      Continuous (kernelAction (P.kernel t) f)) : IsFeller P := by
  refine isFeller_of_joint_zero_continuity_and_uniform_escape P ?_ (fun f x =>
    continuousAt_zero_kernelAction_of_realizesHPSDE hP f x) ?_
  · intro t
    by_cases ht : t = 0
    · subst t
      rw [P.zero]
      intro f
      exact ⟨f, fun x => (integral_dirac (⇑f) x).symm⟩
    let _ := P.isMarkov t
    apply mapsC0_of_continuity_and_compact_escape _ (hContinuous t (pos_of_ne_zero ht))
    intro K hK
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨L, hL, hTail⟩ := uniform_compact_escape_of_realizesHPSDE hn hP t K hK hε
    have he : ∀ᶠ x in cocompact (Chamber n), x ∉ L := mem_cocompact.mpr ⟨L, hL, subset_rfl⟩
    filter_upwards [he] with x hx
    rw [dist_zero_right, Real.norm_of_nonneg measureReal_nonneg]
    exact hTail t le_rfl x hx
  · intro K hK ε hε
    obtain ⟨L, hL, hTail⟩ :=
      uniform_compact_escape_of_realizesHPSDE hn hP 1 K hK hε
    refine ⟨L, hL, ?_⟩
    filter_upwards [Iio_mem_nhds (show (0 : Time) < 1 by norm_num)] with t ht
    exact hTail t ht.le

end HuaPickrell
