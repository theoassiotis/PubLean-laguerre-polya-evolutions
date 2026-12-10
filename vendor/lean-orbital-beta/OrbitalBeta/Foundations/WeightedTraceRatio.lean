module

public import OrbitalBeta.Foundations.WeightedTraceLimit
public import OrbitalBeta.Foundations.IndependentSeriesL2

/-! Normalization of the fixed Gamma noise, and the one-step trace limit. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal NNReal

namespace OrbitalBeta.Foundations
open Draft

set_option backward.isDefEq.respectTransparency false

theorem tendstoInDistribution_div_of_tendstoInMeasure_one
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X Y : ℕ → S → ℝ} {Z : T → ℝ}
    (hXZ : TendstoInDistribution X atTop Z (fun _ => P) Q)
    (hY : TendstoInMeasure P Y atTop (fun _ => (1 : ℝ)))
    (hYm : ∀ n, AEMeasurable (Y n) P) :
    TendstoInDistribution (fun n s => X n s / Y n s) atTop Z (fun _ => P) Q := by
  let H : ℝ × ℝ → ℝ := fun p => p.1 / max p.2 (1/2)
  have hH : Continuous H := continuous_fst.div (continuous_snd.max continuous_const)
    (fun p => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right p.2 (1/2))))
  have hc := TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const hH hXZ hY hYm
  have hc' : TendstoInDistribution (fun n s => X n s / max (Y n s) (1/2)) atTop Z (fun _ => P) Q := by
    simpa only [H, max_eq_left (by norm_num : (1/2 : ℝ) ≤ 1), div_one] using hc
  apply tendstoInDistribution_of_tendstoInMeasure_sub (fun n s => X n s / Y n s) Z hc'
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hbad := (tendstoInMeasure_iff_norm.mp hY) (1/2) (by norm_num)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad (fun _ => zero_le)
    intro n
    apply measure_mono
    intro s hs
    by_contra hn
    change ¬ ((1/2 : ℝ) ≤ ‖Y n s - 1‖) at hn
    have hnear : |Y n s - 1| < 1/2 := by simpa only [Real.norm_eq_abs, not_le] using hn
    have hhalf : (1/2 : ℝ) ≤ Y n s := by have h := (abs_lt.mp hnear).1; linarith
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hs
    rw [max_eq_left hhalf, sub_self, norm_zero] at hs
    exact (not_le_of_gt hε) hs
  · intro n
    exact (hXZ.forall_aemeasurable n).div (hYm n)

theorem gammaTraceNoise_map_fin (t : PositiveTheta) (N : ℕ) :
    (gammaTraceNoise t).map (fun g : ℕ → ℝ => fun j : Fin N => g j.val) =
      Measure.pi (fun _ : Fin N => gammaMeasure t.val 1) := by
  have hi := iIndepFun.precomp (g := fun j : Fin N => j.val) Fin.val_injective (gammaTraceNoise_iIndepFun t)
  have h := hi.map_fun_eq_pi_map (fun j : Fin N =>
    (show Measurable (fun g : ℕ → ℝ => g j.val) from measurable_pi_apply j.val).aemeasurable)
  simpa only [gammaTraceNoise_map_eval] using h

theorem gammaTraceNoise_map_sum (t : PositiveTheta) {N : ℕ} (hN : 0 < N) :
    (gammaTraceNoise t).map (fun g : ℕ → ℝ => ∑ j : Fin N, g j.val) =
      gammaMeasure ((N : ℝ) * t.val) 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [show (fun g : ℕ → ℝ => ∑ j : Fin N, g j.val) =
    (fun z : Fin N → ℝ => ∑ j, z j) ∘ (fun g : ℕ → ℝ => fun j : Fin N => g j.val) from rfl,
    ← Measure.map_map (Finset.measurable_fun_sum _ (fun j _ => measurable_pi_apply j))
      (measurable_pi_iff.mpr (fun j => measurable_pi_apply j.val)), gammaTraceNoise_map_fin]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    gammaMeasure_map_sum_pi (fun _ : Fin N => t.val) (fun _ => t.property) zero_lt_one

def gammaAverage (t : PositiveTheta) (N : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ j : Fin N, g j.val) / ((N : ℝ) * t.val)

theorem measurable_gammaAverage (t : PositiveTheta) (N : ℕ) : Measurable (gammaAverage t N) :=
  (Finset.measurable_fun_sum _ (fun j _ => measurable_pi_apply (j : Fin N).val)).div_const _

theorem gammaAverage_law (t : PositiveTheta) {N : ℕ} (hN : 0 < N) :
    (gammaTraceNoise t).map (gammaAverage t N) =
      gammaMeasure ((N : ℝ) * t.val) ((N : ℝ) * t.val) := by
  let q : PositiveTheta := ⟨(N : ℝ) * t.val, mul_pos (by exact_mod_cast hN) t.property⟩
  rw [show gammaAverage t N = (fun y : ℝ => y / q.val) ∘
    (fun g : ℕ → ℝ => ∑ j : Fin N, g j.val) from rfl,
    ← Measure.map_map (μ := gammaTraceNoise t) (g := fun y : ℝ => y / q.val)
      (f := fun g : ℕ → ℝ => ∑ j : Fin N, g j.val) (measurable_id.div_const q.val)
      (Finset.measurable_fun_sum _ (fun j _ => measurable_pi_apply (j : Fin N).val)), gammaTraceNoise_map_sum t hN]
  exact gammaMeasure_rateOne_div q

theorem memLp_two_gammaAverage_sub_one (t : PositiveTheta) {N : ℕ} (hN : 0 < N) :
    MemLp (fun g => gammaAverage t N g - 1) 2 (gammaTraceNoise t) := by
  have hp : 0 < (N : ℝ) * t.val := mul_pos (by exact_mod_cast hN) t.property
  have h : MemLp (fun y : ℝ => y-1) 2 ((gammaTraceNoise t).map (gammaAverage t N)) := by
    rw [gammaAverage_law t hN]
    exact memLp_two_sub_one_gammaMeasure hp hp
  exact h.comp_of_map (measurable_gammaAverage t N).aemeasurable

theorem integral_gammaAverage_sub_one_sq (t : PositiveTheta) {N : ℕ} (hN : 0 < N) :
    (∫ g, (gammaAverage t N g - 1)^2 ∂gammaTraceNoise t) = 1 / ((N : ℝ) * t.val) := by
  rw [← integral_map (μ := gammaTraceNoise t) (φ := gammaAverage t N)
    (f := fun y : ℝ => (y-1)^2) (measurable_gammaAverage t N).aemeasurable
    ((measurable_id.sub_const 1).pow_const 2).aestronglyMeasurable, gammaAverage_law t hN]
  exact integral_sub_one_sq_normalized_gammaMeasure (mul_pos (by exact_mod_cast hN) t.property)

theorem eLpNorm_gammaAverage_sub_one (t : PositiveTheta) {N : ℕ} (hN : 0 < N) :
    eLpNorm (fun g => gammaAverage t N g - 1) 2 (gammaTraceNoise t) =
      ENNReal.ofReal (Real.sqrt (1 / ((N : ℝ) * t.val))) := by
  have hLp := memLp_two_gammaAverage_sub_one t hN
  rw [← Lp.enorm_toLp hLp, ← ofReal_norm]
  congr 1
  calc
    ‖hLp.toLp _‖ = Real.sqrt (‖hLp.toLp _‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (∫ g, (gammaAverage t N g - 1)^2 ∂gammaTraceNoise t) := by rw [norm_toLp_two_sq]
    _ = _ := by rw [integral_gammaAverage_sub_one_sq t hN]

theorem tendstoInMeasure_gammaAverage (t : PositiveTheta) :
    TendstoInMeasure (gammaTraceNoise t) (fun n => gammaAverage t (n+1)) atTop (fun _ => (1 : ℝ)) := by
  have hinv : Tendsto (fun n : ℕ => 1 / (((n+1 : ℕ) : ℝ) * t.val)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const t.val
    convert h using 1 <;> simp only [Nat.cast_add, Nat.cast_one, div_mul_eq_div_div, zero_div]
  have h := ENNReal.tendsto_ofReal hinv.sqrt
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  change Tendsto (fun n => eLpNorm (fun g => gammaAverage t (n+1) g - 1) 2 (gammaTraceNoise t)) atTop (𝓝 0)
  simpa only [eLpNorm_gammaAverage_sub_one t (Nat.succ_pos _), Real.sqrt_zero,
    ENNReal.ofReal_zero] using h

def normalizedGammaTrace (t : PositiveTheta) {N : ℕ} (b : Row N) (g : ℕ → ℝ) : ℝ :=
  unnormalizedGammaTrace t b g / gammaAverage t N g

theorem measurable_normalizedGammaTrace (t : PositiveTheta) {N : ℕ} (b : Row N) :
    Measurable (normalizedGammaTrace t b) :=
  (measurable_unnormalizedGammaTrace t b).div (measurable_gammaAverage t N)

theorem normalizedGammaTrace_eq_weightedTrace (t : PositiveTheta) {N : ℕ}
    (hN : 0 < N) (b : Row N) (g : ℕ → ℝ) :
    normalizedGammaTrace t b g = weightedTrace b.val (normalizedWeights (fun j : Fin N => g j.val)) := by
  have hNc : (N : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hN)
  have ht : t.val ≠ 0 := ne_of_gt t.property
  have hn : unnormalizedGammaTrace t b g =
      (∑ j : Fin N, g j.val * b.val j) / ((N : ℝ) * t.val) := by
    unfold unnormalizedGammaTrace
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [normalizedGammaTrace, hn, gammaAverage]
  by_cases hs : (∑ j : Fin N, g j.val) = 0
  · simp [hs, weightedTrace, normalizedWeights]
  · unfold weightedTrace normalizedWeights
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    field_simp

theorem normalizedGammaTrace_law (t : PositiveTheta) {N : ℕ}
    (hN : 0 < N) (b : Row N) :
    (gammaTraceNoise t).map (normalizedGammaTrace t b) =
      (dirichletWeights N t).map (weightedTrace b.val) := by
  have hw : Measurable (weightedTrace b.val) :=
    Finset.measurable_fun_sum _ (fun j _ => (measurable_pi_apply j).mul_const _)
  have he : normalizedGammaTrace t b =
      (weightedTrace b.val) ∘ normalizedWeights ∘ (fun g : ℕ → ℝ => fun j : Fin N => g j.val) :=
    funext (normalizedGammaTrace_eq_weightedTrace t hN b)
  rw [he]
  change (gammaTraceNoise t).map ((weightedTrace b.val ∘ normalizedWeights) ∘ (fun g : ℕ → ℝ => fun j : Fin N => g j.val)) = _
  rw [← Measure.map_map (hw.comp (measurable_normalizedWeights N))
    (measurable_pi_iff.mpr (fun j => measurable_pi_apply j.val)), gammaTraceNoise_map_fin,
    dirichletWeights_eq_map_normalizedWeights, Measure.map_map hw (measurable_normalizedWeights N)]

theorem tendstoInDistribution_unnormalizedGammaTrace {a : Array} {ω : Omega}
    (t : PositiveTheta) (h : OVLimit a ω) :
    TendstoInDistribution (fun n => unnormalizedGammaTrace t (a n)) atTop
      (seriesValue ω) (fun _ => gammaTraceNoise t) (seriesInputLaw t ω) where
  forall_aemeasurable n := (measurable_unnormalizedGammaTrace t (a n)).aemeasurable
  aemeasurable_limit := (measurable_seriesValue ω).aemeasurable
  tendsto := tendsto_unnormalizedGammaTraceLaw t h

theorem tendstoInDistribution_normalizedGammaTrace {a : Array} {ω : Omega}
    (t : PositiveTheta) (h : OVLimit a ω) :
    TendstoInDistribution (fun n => normalizedGammaTrace t (a n)) atTop
      (seriesValue ω) (fun _ => gammaTraceNoise t) (seriesInputLaw t ω) :=
  tendstoInDistribution_div_of_tendstoInMeasure_one
    (tendstoInDistribution_unnormalizedGammaTrace t h) (tendstoInMeasure_gammaAverage t)
    (fun n => (measurable_gammaAverage t (n+1)).aemeasurable)

theorem tendsto_weightedTraceLaw_of_ovLimit {a : Array} {ω : Omega}
    (t : PositiveTheta) (h : OVLimit a ω) :
    Tendsto (fun n => ((dirichletWeights (n+1) t).map (weightedTrace (a n).val)).toProbabilityMeasure)
      atTop (𝓝 (finiteDiagonalLaw t ω).toProbabilityMeasure) := by
  have hlim := (tendstoInDistribution_normalizedGammaTrace t h).tendsto
  simpa only [normalizedGammaTrace_law t (Nat.succ_pos _), finiteDiagonalLaw,
    Measure.toProbabilityMeasure] using hlim

theorem tendsto_lostTraceLaw_of_ovLimit {a : Array} {ω : Omega}
    (t : PositiveTheta) (h : OVLimit a ω) :
    Tendsto (fun n => ((OrbitalBeta.dixonAnderson (.finite t) n (a (n+1))).map
      (fun b => rowSum (a (n+1)) - rowSum b)).toProbabilityMeasure)
      atTop (𝓝 (finiteDiagonalLaw t ω).toProbabilityMeasure) := by
  have hlim := (tendsto_weightedTraceLaw_of_ovLimit t h).comp (tendsto_add_atTop_nat 1)
  apply hlim.congr'
  filter_upwards [] with n
  apply (Measure.toProbabilityMeasure_inj _ _).mpr
  rw [dixonAnderson_map_trace]
  rfl

end OrbitalBeta.Foundations
