import GLNSpde.Entire.HuaPickrellReciprocalGraph
import GLNSpde.Entire.HuaPickrellFiniteRegularDrift
import GLNSpde.Entire.GLResidual
import ISDE.Probability.GoodHittingLevels

/-! Continuous localization of the finite-rank approach to the marked
Hua–Pickrell particle equation. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
open LaguerreGeneral.Internal

namespace GLNSpde
open Draft

/-- The marked reciprocal particle read from the signed enhancement. -/
def hpMarkedValue (i : ZeroIndex) (f : LP (1/2)) : ℝ :=
  signedParticle (signedCanonicalHomeomorph.symm f) i

theorem continuous_hpMarkedValue (i : ZeroIndex) : Continuous (hpMarkedValue i) :=
  (continuous_apply i).comp (continuous_signedParticle.comp signedCanonicalHomeomorph.symm.continuous)

private def hpMarkedJetPoint (i : ZeroIndex) (f : LP (1/2)) : Entire × ℂ :=
  (f.val, (hpMarkedValue i f : ℂ)⁻¹)

private theorem continuousOn_hpMarkedJetPoint (i : ZeroIndex) :
    ContinuousOn (hpMarkedJetPoint i) {f | hpMarkedValue i f ≠ 0} :=
  continuous_subtype_val.continuousOn.prodMk
    (((Complex.continuous_ofReal.comp (continuous_hpMarkedValue i)).continuousOn).inv₀
      (fun _ h => Complex.ofReal_ne_zero.mpr h))

private def hpJetRelativeMargin (p : Entire × ℂ) : ℝ :=
  min 1 (‖deriv p.1.val p.2‖ / (1 + ‖deriv₂ p.1.val p.2‖))

private theorem continuous_hpJetRelativeMargin : Continuous hpJetRelativeMargin := by
  have h₁ : Continuous (fun p : Entire × ℂ => deriv p.1.val p.2) :=
    continuous_entire_eval.comp ((continuous_entireDeriv.comp continuous_fst).prodMk continuous_snd)
  have h₂ : Continuous (fun p : Entire × ℂ => deriv₂ p.1.val p.2) :=
    continuous_entire_eval.comp
      (((continuous_entireDeriv.comp continuous_entireDeriv).comp continuous_fst).prodMk continuous_snd)
  exact continuous_const.min (h₁.norm.div (h₂.norm.const_add 1) (fun _ => by positivity))

/-- A bounded positive margin for a nonzero simple marked root. The
small-particle factor makes it continuous even when the mark is zero. -/
def hpMarkedMargin (i : ZeroIndex) (f : LP (1/2)) : ℝ :=
  min 1 |hpMarkedValue i f| * hpJetRelativeMargin (hpMarkedJetPoint i f)

private theorem hpJetRelativeMargin_nonneg (p : Entire × ℂ) : 0 ≤ hpJetRelativeMargin p := by
  unfold hpJetRelativeMargin
  positivity

theorem hpMarkedMargin_nonneg (i : ZeroIndex) (f : LP (1/2)) : 0 ≤ hpMarkedMargin i f := by
  unfold hpMarkedMargin
  exact mul_nonneg (le_min zero_le_one (abs_nonneg _)) (hpJetRelativeMargin_nonneg _)

theorem hpMarkedMargin_le_abs (i : ZeroIndex) (f : LP (1/2)) : hpMarkedMargin i f ≤ |hpMarkedValue i f| := by
  unfold hpMarkedMargin
  calc
    _ ≤ min 1 |hpMarkedValue i f| * 1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (le_min zero_le_one (abs_nonneg _))
    _ ≤ _ := by simpa only [mul_one] using min_le_right (1 : ℝ) |hpMarkedValue i f|

theorem continuous_hpMarkedMargin (i : ZeroIndex) : Continuous (hpMarkedMargin i) := by
  rw [continuous_iff_continuousAt]
  intro f
  by_cases h : hpMarkedValue i f = 0
  · have h0 : hpMarkedMargin i f = 0 := by
      unfold hpMarkedMargin
      simp only [h, abs_zero, min_eq_right zero_le_one, zero_mul]
    change Tendsto (hpMarkedMargin i) (𝓝 f) (𝓝 (hpMarkedMargin i f))
    rw [h0]
    apply squeeze_zero (hpMarkedMargin_nonneg i) (hpMarkedMargin_le_abs i)
    have hAbs : Tendsto (fun g => |hpMarkedValue i g|) (𝓝 f) (𝓝 |hpMarkedValue i f|) :=
      (continuous_hpMarkedValue i).abs.continuousAt
    simpa only [h, abs_zero] using hAbs
  · have hO : IsOpen {g | hpMarkedValue i g ≠ 0} :=
      isOpen_ne_fun (continuous_hpMarkedValue i) continuous_const
    have hJet := (continuousOn_hpMarkedJetPoint i f h).continuousAt (hO.mem_nhds h)
    exact (continuous_const.min (continuous_hpMarkedValue i).abs).continuousAt.mul
      (continuous_hpJetRelativeMargin.continuousAt.comp hJet)

theorem hpMarkedMargin_pos (i : ZeroIndex) (f : LP (1/2))
    (hy : hpMarkedValue i f ≠ 0) (hs : deriv f.val.val ((hpMarkedValue i f : ℂ)⁻¹) ≠ 0) :
    0 < hpMarkedMargin i f := by
  unfold hpMarkedMargin hpJetRelativeMargin hpMarkedJetPoint
  exact mul_pos (lt_min zero_lt_one (abs_pos.mpr hy))
    (lt_min zero_lt_one (div_pos (norm_pos_iff.mpr hs) (by positivity)))

/-- A positive margin bounds the marked particle away from zero and
uniformly bounds the regular logarithmic derivative. -/
theorem hpMarkedMargin_bounds (i : ZeroIndex) (f : LP (1/2)) {d : ℝ}
    (hd : 0 < d) (h : d ≤ hpMarkedMargin i f) :
    d ≤ |hpMarkedValue i f| ∧
      ‖logDeriv (dslope f.val.val ((hpMarkedValue i f : ℂ)⁻¹)) ((hpMarkedValue i f : ℂ)⁻¹)‖ ≤ 1 / (2*d) := by
  let u := (hpMarkedValue i f : ℂ)⁻¹
  let a := ‖deriv f.val.val u‖
  let b := ‖deriv₂ f.val.val u‖
  refine ⟨h.trans (hpMarkedMargin_le_abs i f), ?_⟩
  have hRatio : d ≤ a / (1+b) := by
    apply h.trans
    have hLe : hpMarkedMargin i f ≤ hpJetRelativeMargin (hpMarkedJetPoint i f) := by
      unfold hpMarkedMargin
      calc
        _ ≤ 1 * hpJetRelativeMargin (hpMarkedJetPoint i f) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (hpJetRelativeMargin_nonneg _)
        _ = _ := one_mul _
    exact hLe.trans (min_le_right _ _)
  have hB : 0 < 1+b := by dsimp [b]; positivity
  have hA : 0 < a := (mul_pos hd hB).trans_le ((le_div_iff₀ hB).mp hRatio)
  rw [regularLogDerivative_eq_jetRatio, norm_div, norm_mul]
  have hTwo : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [hTwo]
  change b / (2*a) ≤ 1 / (2*d)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hCross := (le_div_iff₀ hB).mp hRatio
  nlinarith only [hCross, hd]

/-- The localization controls both marked jets and the entire scaled
finite row through its explicit square mass. -/
def hpMarkedPairMargin (i j : ZeroIndex) (f : LP (1/2)) : ℝ :=
  min ((1 + (signedCanonicalHomeomorph.symm f).val.2.2.2)⁻¹)
    (min (hpMarkedMargin i f) (hpMarkedMargin j f))

theorem continuous_hpMarkedPairMargin (i j : ZeroIndex) : Continuous (hpMarkedPairMargin i j) := by
  have hδ : Continuous (fun f : LP (1/2) => (signedCanonicalHomeomorph.symm f).val.2.2.2) :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).comp
      signedCanonicalHomeomorph.symm.continuous
  have hz (f : LP (1/2)) : 1 + (signedCanonicalHomeomorph.symm f).val.2.2.2 ≠ 0 := by
    let v := signedCanonicalHomeomorph.symm f
    have hs : 0 ≤ sumSquares v.val := tsum_nonneg fun k => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h : 0 ≤ v.val.2.2.2 := hs.trans v.property.2.2.2
    change 1 + v.val.2.2.2 ≠ 0
    linarith
  exact ((hδ.const_add 1).inv₀ hz).min ((continuous_hpMarkedMargin i).min (continuous_hpMarkedMargin j))

theorem hpMarkedPairMargin_pos_of_labels {f : LP (1/2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.val roots) (i j : ZeroIndex) : 0 < hpMarkedPairMargin i j f := by
  let v := signedCanonicalHomeomorph.symm f
  have hδ : 0 ≤ v.val.2.2.2 :=
    (tsum_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)).trans v.property.2.2.2
  have hD (k : ZeroIndex) : 0 < hpMarkedMargin k f := by
    have hR : roots k ≠ 0 := by
      cases k with
      | inl k => exact (h.2.1 k).ne
      | inr k => exact (h.2.2.2.1 k).ne'
    have hVal : hpMarkedValue k f = (roots k)⁻¹ := signedParticle_eq_inv_labelsSignedZeros h k
    have hNZ : hpMarkedValue k f ≠ 0 := by rw [hVal]; exact inv_ne_zero hR
    apply hpMarkedMargin_pos k f hNZ
    simpa only [hVal, Complex.ofReal_inv, inv_inv] using h.2.2.2.2.2 k
  exact lt_min (inv_pos.mpr (by positivity : 0 < 1 + v.val.2.2.2)) (lt_min (hD i) (hD j))

/-- The pair-localization reads a continuous margin path in the same
compact-open topology. -/
def hpMarkedPairMarginPath (i j : ZeroIndex) (p : Path (LP (1/2))) : Path ℝ :=
  (⟨hpMarkedPairMargin i j, continuous_hpMarkedPairMargin i j⟩ : C(LP (1/2), ℝ)).comp p

theorem continuous_hpMarkedPairMarginPath (i j : ZeroIndex) :
    Continuous (hpMarkedPairMarginPath i j) := ContinuousMap.continuous_postcomp _

theorem stronglyAdapted_hpMarkedPairMarginPath (i j : ZeroIndex) :
    StronglyAdapted pathFiltration (fun t p => hpMarkedPairMarginPath i j p t) := fun t =>
  ((continuous_hpMarkedPairMargin i j).measurable.comp (pathFiltration_measurable_eval t t le_rfl)).stronglyMeasurable

/-- Every time up to and including the capped exit is on the bounded
chart if the starting point is on that chart. -/
theorem hpMarkedPairMargin_ge_through (i j : ZeroIndex) (p : Path (LP (1/2))) (T : Time)
    {d : ℝ} (h0 : d ≤ hpMarkedPairMargin i j (p 0)) {t : Time}
    (ht : t ≤ ISDE.cappedDownwardHitTime T d (hpMarkedPairMarginPath i j p)) :
    d ≤ hpMarkedPairMargin i j (p t) := by
  let S := hpMarkedPairMarginPath i j
  rw [← ISDE.boundedClosedExitTime_eq_cappedDownwardHitTime S T d p] at ht
  exact sub_nonneg.mp (boundedClosedExitTime_nonneg_through (fun r p => S p r - d) T p
    ((S p).continuous.sub continuous_const) (sub_nonneg.mpr h0) t ht)

theorem hpMarkedPairMargin_bounds (i j : ZeroIndex) (f : LP (1/2)) {d : ℝ}
    (hd : 0 < d) (h : d ≤ hpMarkedPairMargin i j f) :
    (signedCanonicalHomeomorph.symm f).val.2.2.2 ≤ d⁻¹ ∧
      d ≤ hpMarkedMargin i f ∧ d ≤ hpMarkedMargin j f := by
  change d ≤ min ((1 + (signedCanonicalHomeomorph.symm f).val.2.2.2)⁻¹)
      (min (hpMarkedMargin i f) (hpMarkedMargin j f)) at h
  rw [le_min_iff, le_min_iff] at h
  refine ⟨?_, h.2⟩
  let δ := (signedCanonicalHomeomorph.symm f).val.2.2.2
  have hp : 0 < 1 + δ := by
    have hi : 0 < (1 + δ)⁻¹ := hd.trans_le h.1
    exact inv_pos.mp hi
  have hCross : d * (1 + δ) ≤ 1 := (le_div_iff₀ hp).mp (by simpa only [one_div] using h.1)
  change δ ≤ d⁻¹
  rw [← one_div, le_div_iff₀ hd]
  nlinarith only [hCross, hd]

end GLNSpde
