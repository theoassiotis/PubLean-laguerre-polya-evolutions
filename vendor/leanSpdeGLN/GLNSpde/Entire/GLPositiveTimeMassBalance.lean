import GLNSpde.Entire.RiderValkoISDEPathSpace
import ISDE.Characteristic.SmoothedMassBalance
import ISDE.Characteristic.SmoothedMassBorelCantelli
import ISDE.Characteristic.SmoothedMassResidual

/-! The zero-immigration smoothed mass balance for the GL path limit.
The observable and compact-time convergence are those of the pinned ISDE
formalisation. The finite GL drift removes its constant immigration term. -/

noncomputable section
open Filter MeasureTheory Set ISDE
open scoped Interval NNReal Topology

namespace GLNSpde

/-- The residual with precisely the constant immigration term removed. -/
def glSmoothedMassResidual (θ ε : ℝ) (t : ISDE.Time) (p : ISDE.Path OmegaPlus) : ℝ :=
  smoothedMassResidual (-θ) ε t p + (t : ℝ) / 2

theorem glSmoothedMassResidual_eq (θ ε : ℝ) (t : ISDE.Time) (p : ISDE.Path OmegaPlus) :
    glSmoothedMassResidual θ ε t p =
      smoothedMassDefect ε (p t) - smoothedMassDefect ε (p 0) -
        (θ / 2) * massTimeIntegral (fun s => smoothedTraceTail ε (p s)) t +
        massTimeIntegral (fun s => smoothedTraceTail ε (p s) ^ 2) t / (2 * ε) := by
  unfold glSmoothedMassResidual smoothedMassResidual
  ring

theorem continuous_glSmoothedMassResidual (θ : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ISDE.Time) :
    Continuous (glSmoothedMassResidual θ ε t) :=
  (continuous_smoothedMassResidual (-θ) hε t).add continuous_const

theorem isOpen_glSmoothedMassResidual_crossing (θ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (T : ISDE.Time) (δ : ℝ) :
    IsOpen {p | ∃ t ≤ T, δ < ‖glSmoothedMassResidual θ ε t p‖} := by
  have he : {p | ∃ t ≤ T, δ < ‖glSmoothedMassResidual θ ε t p‖} =
      ⋃ t : Iic T, {p | δ < ‖glSmoothedMassResidual θ ε t.val p‖} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Set.mem_Iic]
    constructor <;> rintro ⟨t, ht, hp⟩ <;> exact ⟨t, ht, hp⟩
  rw [he]
  exact isOpen_iUnion fun t => isOpen_lt continuous_const
    (continuous_glSmoothedMassResidual θ hε t).norm

/-- Zero immigration in the deterministic balance for the pinned excess
mass argument. The limiting nonnegative primitive is zero a.e. and the
monotonicity of the limiting balance upgrades this to all positive times. -/
private theorem massIsExact_positive_of_zeroImmigrationBalance (η : ℝ) (p : Path OmegaPlus)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (defect tail noise : ℕ → Time → ℝ)
    (hTail : ∀ n, Continuous (tail n))
    (hTail_nonneg : ∀ n t, 0 ≤ tail n t)
    (hTail_le : ∀ n t, tail n t ≤ (gamma (p t) : ℝ))
    (hDefect_lim : ∀ t, Tendsto (fun n => defect n t) atTop (𝓝 (excessParticleMass (p t))))
    (hTail_lim : ∀ t, Tendsto (fun n => tail n t) atTop (𝓝 (excessParticleMass (p t))))
    (hNoise_lim : ∀ t, Tendsto (fun n => noise n t) atTop (𝓝 0))
    (hBalance : ∀ n t, defect n t = defect n 0 + noise n t -
      (η / 2) * massTimeIntegral (tail n) t -
      massTimeIntegral (fun s => tail n s ^ 2) t / (2 * ε n)) :
    ∀ t > 0, MassIsExact (p t) := by
  let surp (t : Time) := excessParticleMass (p t)
  let G (r : ℝ) := (gamma (p r.toNNReal) : ℝ)
  have hGc : Continuous G :=
    (NNReal.continuous_coe.comp continuous_gamma).comp (p.continuous.comp continuous_real_toNNReal)
  have hTailr (n : ℕ) : Continuous (fun r : ℝ => tail n r.toNNReal) :=
    (hTail n).comp continuous_real_toNNReal
  have hI (t : Time) :
      Tendsto (fun n => massTimeIntegral (tail n) t) atTop (𝓝 (massTimeIntegral surp t)) := by
    unfold massTimeIntegral
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence G
    · exact Eventually.of_forall fun n => (hTailr n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun r _ => by
        rw [Real.norm_of_nonneg (hTail_nonneg n r.toNNReal)]
        exact hTail_le n r.toNNReal
    · exact hGc.intervalIntegrable _ _
    · exact Eventually.of_forall fun r _ => hTail_lim r.toNNReal
  have hIsq (t : Time) : Tendsto (fun n => massTimeIntegral (fun s => tail n s ^ 2) t) atTop
      (𝓝 (massTimeIntegral (fun s => surp s ^ 2) t)) := by
    unfold massTimeIntegral
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun r => G r ^ 2)
    · exact Eventually.of_forall fun n => ((hTailr n).pow 2).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun r _ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hTail_nonneg n r.toNNReal) (hTail_le n r.toNNReal) _
    · exact (hGc.pow 2).intervalIntegrable _ _
    · exact Eventually.of_forall fun r _ => (hTail_lim r.toNNReal).pow 2
  have hLeb (t : Time) : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (t : ℝ)), surp r.toNNReal = 0 := by
    let L (n : ℕ) := defect n 0 + noise n t -
      (η / 2) * massTimeIntegral (tail n) t - defect n t
    have hL : Tendsto L atTop (𝓝 (surp 0 + 0 -
        (η / 2) * massTimeIntegral surp t - surp t)) :=
      (((hDefect_lim 0).add (hNoise_lim t)).sub ((hI t).const_mul _)).sub (hDefect_lim t)
    have hs (n : ℕ) : massTimeIntegral (fun s => tail n s ^ 2) t = (2 * ε n) * L n := by
      have hdiv : massTimeIntegral (fun s => tail n s ^ 2) t / (2 * ε n) = L n := by
        dsimp only [L]
        linarith only [hBalance n t]
      have hd : (2 : ℝ) * ε n ≠ 0 := by positivity [hε n]
      rw [mul_comm, ← div_eq_iff hd]
      exact hdiv
    have hLs := ((hεlim.const_mul (2 : ℝ)).mul hL).congr fun n => (hs n).symm
    simp only [mul_zero, zero_mul] at hLs
    have hz := tendsto_nhds_unique (hIsq t) hLs
    have hIntegrable :
        IntervalIntegrable (fun r : ℝ => surp r.toNNReal ^ 2) volume 0 (t : ℝ) := by
      have hs : Measurable (fun r : ℝ => surp r.toNNReal) :=
        measurable_excessParticleMass.comp (p.continuous.comp continuous_real_toNNReal).measurable
      apply ((hGc.pow 2).intervalIntegrable _ _).mono_fun' (hs.pow_const 2).aestronglyMeasurable
      exact Eventually.of_forall fun r => by
        change ‖surp r.toNNReal ^ 2‖ ≤ G r ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (excessParticleMass_nonneg _) (excessParticleMass_le_gamma _) _
    exact ((intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae t.coe_nonneg
      (Eventually.of_forall fun r => sq_nonneg (surp r.toNNReal)) hIntegrable).mp hz).mono
      (fun _ h => by simpa using h)
  have hI0 (t : Time) : massTimeIntegral surp t = 0 := by
    rw [massTimeIntegral, intervalIntegral.integral_of_le t.coe_nonneg]
    simpa only [integral_zero] using integral_congr_ae (hLeb t)
  have hMon (n : ℕ) : Monotone (fun t => massTimeIntegral (fun s => tail n s ^ 2) t / (2 * ε n)) := by
    intro s t hst
    apply div_le_div_of_nonneg_right _ (by positivity [hε n])
    change (∫ r in (0 : ℝ)..(s : ℝ), tail n r.toNNReal ^ 2) ≤
      ∫ r in (0 : ℝ)..(t : ℝ), tail n r.toNNReal ^ 2
    rw [intervalIntegral.integral_of_le s.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    exact setIntegral_mono_set ((hTailr n).pow 2 |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hr => ⟨hr.1,
        hr.2.trans (NNReal.coe_le_coe.mpr hst)⟩)
  have hMon' : Monotone (fun t : Time => -surp t) := by
    intro s t hst
    have hh (u : Time) : Tendsto (fun n => -defect n u -
        (η / 2) * massTimeIntegral (tail n) u + noise n u) atTop (𝓝 (-surp u)) := by
      simpa only [hI0 u, mul_zero, sub_zero, add_zero] using
        (((hDefect_lim u).neg.sub ((hI u).const_mul (η / 2))).add (hNoise_lim u))
    apply le_of_tendsto_of_tendsto (hh s) (hh t)
    apply Eventually.of_forall
    intro n
    linarith only [hBalance n s, hBalance n t, hMon n hst]
  have he := eq_at_positive_of_ae_eq_of_continuous_add_monotone
    (fun _ : Time => 0) (fun t : Time => -surp t) (fun _ => 0)
    continuous_const hMon' continuous_const
    (fun t => by linarith only [excessParticleMass_nonneg (p t)])
    (fun t => (hLeb t).mono fun r hr => by linarith only [hr])
  intro t ht
  have hh : surp t = 0 := by
    have := he t ht
    change 0 + -surp t = 0 at this
    linarith only [this]
  exact (sub_eq_zero.mp hh).symm

/-- On each GL path the vanishing smoothed noise forces exact mass
simultaneously at every positive time. -/
theorem massIsExact_positive_of_glSmoothedMassResidual_tendsto_zero (θ : ℝ)
    (p : ISDE.Path OmegaPlus)
    (hSmall : ∀ t : ISDE.Time, Tendsto
      (fun n => glSmoothedMassResidual θ (smoothedMassScale n) t p) atTop (𝓝 0)) :
    ∀ t > 0, MassIsExact (p t) := by
  have hε : Tendsto smoothedMassScale atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_smoothedMassScale,
      Eventually.of_forall smoothedMassScale_pos⟩
  apply massIsExact_positive_of_zeroImmigrationBalance (-θ) p smoothedMassScale
    smoothedMassScale_pos tendsto_smoothedMassScale
    (fun n t => smoothedMassDefect (smoothedMassScale n) (p t))
    (fun n t => smoothedTraceTail (smoothedMassScale n) (p t))
    (fun n t => glSmoothedMassResidual θ (smoothedMassScale n) t p)
    (fun n => (continuous_smoothedTraceTail (smoothedMassScale_pos n)).comp p.continuous)
    (fun n t => smoothedTraceTail_nonneg (smoothedMassScale_pos n) (p t))
    (fun n t => smoothedTraceTail_le_gamma (smoothedMassScale_pos n) (p t))
    (fun t => (tendsto_smoothedMassDefect_zero (p t)).comp hε)
    (fun t => (tendsto_smoothedTraceTail_zero (p t)).comp hε)
    hSmall
  intro n t
  rw [glSmoothedMassResidual_eq]
  ring

/-- A rank-uniform crossing estimate for the GL residual is sufficient
for exact mass at all positive times on one full-measure event. -/
theorem ae_exactMass_positive_of_glSmoothedMassResidual_bound
    (θ : ℝ) (μ : Measure (ISDE.Path OmegaPlus)) [IsProbabilityMeasure μ] {b : ℝ} (hb : 0 ≤ b)
    (C : ISDE.Time → ℝ)
    (hBound : ∀ (ε : ℝ), 0 < ε → ∀ (T : ISDE.Time) (δ : ℝ), 0 < δ →
      ∀ R : ℝ, b < R →
      μ.real {p | ∃ t ≤ T, δ < ‖glSmoothedMassResidual θ ε t p‖} ≤
        8 * ε * R * (T : ℝ) / δ ^ 2 + C T / R) :
    ∀ᵐ p ∂μ, ∀ t > 0, MassIsExact (p t) :=
  (ae_tendsto_smoothedMassError μ hb C (glSmoothedMassResidual θ) hBound).mono
    (fun p => massIsExact_positive_of_glSmoothedMassResidual_tendsto_zero θ p)

end GLNSpde
