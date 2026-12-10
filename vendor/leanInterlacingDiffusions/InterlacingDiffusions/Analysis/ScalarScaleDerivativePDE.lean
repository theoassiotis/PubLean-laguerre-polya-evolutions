module

public import InterlacingDiffusions.Analysis.C12IntegralOn
public import InterlacingDiffusions.Analysis.C12RowDeterminant
public import InterlacingDiffusions.Analysis.ScalarResolventPrimitive
import Mathlib.Tactic

/-! The dual backward equation for the scale derivative in the C block.
Time integration and compact differentiation prove the mixed derivative
identity without differentiating the original continuous drift. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology Interval

namespace InterlacingDiffusions.Analysis

private theorem hasDerivAt_intervalIntegral_parameter_of_le
    {I : Set ℝ} (hI : IsOpen I) {u v x : ℝ} (huv : u ≤ v) (hx : x ∈ I)
    {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (uncurry f) (Icc u v ×ˢ I))
    (hg : ContinuousOn (uncurry g) (Icc u v ×ˢ I))
    (hd : ∀ r ∈ Icc u v, ∀ y ∈ I, HasDerivAt (f r) (g r y) y) :
    HasDerivAt (fun y => ∫ r in u..v, f r y) (∫ r in u..v, g r x) x := by
  let K := Icc u v
  let μ : Measure ℝ := volume.restrict (Ioc u v)
  let ν : Measure K := μ.comap Subtype.val
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let : IsFiniteMeasure ν := isFiniteMeasure_compactSubtype μ isCompact_Icc
  have hf' : ContinuousOn (fun z : ℝ × K => f z.2 z.1) (I ×ˢ univ) :=
    hf.comp (continuous_subtype_val.comp continuous_snd |>.prodMk continuous_fst).continuousOn
      (fun z hz => ⟨z.2.property, hz.1⟩)
  have hg' : ContinuousOn (fun z : ℝ × K => g z.2 z.1) (I ×ˢ univ) :=
    hg.comp (continuous_subtype_val.comp continuous_snd |>.prodMk continuous_fst).continuousOn
      (fun z hz => ⟨z.2.property, hz.1⟩)
  have heq (j : ℝ → ℝ) : (∫ r : K, j r ∂ν) = ∫ r in u..v, j r := by
    rw [intervalIntegral.integral_of_le huv]
    rw [show (∫ r : K, j r ∂ν) = ∫ r in K, j r ∂μ from
      integral_subtype_comap measurableSet_Icc j]
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_right.mpr Ioc_subset_Icc_self]
  have h := CompactParametricIntegral.hasDerivAt_integral (f := fun y r => f r y)
    (df := fun y r => g r y) ν hI hf' hg'
    (fun y hy r => hd r r.property y hy) hx
  rw [heq (fun r => g r x)] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => (heq (fun r => f r y)).symm)

private theorem hasDerivAt_intervalIntegral_parameter
    {I : Set ℝ} (hI : IsOpen I) {u v x : ℝ} (hx : x ∈ I)
    {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (uncurry f) (uIcc u v ×ˢ I))
    (hg : ContinuousOn (uncurry g) (uIcc u v ×ˢ I))
    (hd : ∀ r ∈ uIcc u v, ∀ y ∈ I, HasDerivAt (f r) (g r y) y) :
    HasDerivAt (fun y => ∫ r in u..v, f r y) (∫ r in u..v, g r x) x := by
  rcases le_total u v with huv | hvu
  · rw [uIcc_of_le huv] at hf hg hd
    exact hasDerivAt_intervalIntegral_parameter_of_le hI huv hx hf hg hd
  · rw [uIcc_comm, uIcc_of_le hvu] at hf hg hd
    have h := (hasDerivAt_intervalIntegral_parameter_of_le hI hvu hx hf hg hd).neg
    rw [← intervalIntegral.integral_symm] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => intervalIntegral.integral_symm v u)

/-- A derivative in space of a time derivative gives the reverse mixed
derivative when the displayed derivatives of the time derivative are jointly
continuous on the time-space domain. This is an integrated FTC argument. -/
theorem hasDerivAt_time_of_space_derivative
    {S I : Set ℝ} (hS : IsOpen S) (hSC : OrdConnected S) (hI : IsOpen I)
    {p pt px ptx : ℝ → ℝ → ℝ}
    (ht : ∀ t ∈ S, ∀ x ∈ I, HasDerivAt (fun r => p r x) (pt t x) t)
    (hx : ∀ t ∈ S, ∀ x ∈ I, HasDerivAt (p t) (px t x) x)
    (htx : ∀ t ∈ S, ∀ x ∈ I, HasDerivAt (pt t) (ptx t x) x)
    (hpt : ContinuousOn (uncurry pt) (S ×ˢ I))
    (hptx : ContinuousOn (uncurry ptx) (S ×ˢ I))
    {t x : ℝ} (htS : t ∈ S) (hxI : x ∈ I) :
    HasDerivAt (fun r => px r x) (ptx t x) t := by
  have heq (r : ℝ) (hr : r ∈ S) (y : ℝ) (hy : y ∈ I) :
      (∫ s in t..r, pt s y) = p r y - p t y := by
    have hsub := hSC.uIcc_subset htS hr
    have hcont : ContinuousOn (fun s => pt s y) (uIcc t r) :=
      hpt.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hsub hs, hy⟩)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => ht s (hsub hs) y hy) hcont.intervalIntegrable
  have hdiff (r : ℝ) (hr : r ∈ S) : (∫ s in t..r, ptx s x) = px r x - px t x := by
    have hsub := hSC.uIcc_subset htS hr
    have hd := hasDerivAt_intervalIntegral_parameter hI hxI
      (hpt.mono (prod_mono hsub Subset.rfl)) (hptx.mono (prod_mono hsub Subset.rfl))
      (fun s hs => htx s (hsub hs))
    have hdelta := (hx r hr x hxI).sub (hx t htS x hxI)
    have hlocal : (fun y => p r y - p t y) =ᶠ[𝓝 x] (fun y => ∫ s in t..r, pt s y) := by
      filter_upwards [hI.mem_nhds hxI] with y hy using (heq r hr y hy).symm
    exact (hd.congr_of_eventuallyEq hlocal).deriv.symm.trans hdelta.deriv
  have hcont : ContinuousOn (fun r => ptx r x) S :=
    hptx.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr, hxI⟩)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (a := t) (b := t) IntervalIntegrable.refl
    (hcont.stronglyMeasurableAtFilter hS t htS) (hcont.continuousAt (hS.mem_nhds htS))
  apply (hd.add_const (px t x)).congr_of_eventuallyEq
  filter_upwards [hS.mem_nhds htS] with r hr
  rw [hdiff r hr]
  ring


end InterlacingDiffusions.Analysis

namespace InterlacingDiffusions

/-- The actual C entry before insertion into the determinant. -/
def scalarBlockCEntry (a b : ℝ → ℝ) (c k : ℝ) (p : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -(scalarScaleDensity a b c k x)⁻¹ * deriv (p t) x

namespace ScalarDiffusionRegularOn

open Analysis

variable {a b : ℝ → ℝ} {S I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

/-- The first C-entry spatial derivative follows already from the primal
backward equation and the differentiated scale density. -/
theorem hasDerivAt_space_scalarBlockCEntry
    (hS : IsOpen S) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    {p : ℝ → ℝ → ℝ} (J : C12JetsOn (S ×ˢ I) p)
    {t x : ℝ} (ht : t ∈ S) (hx : x ∈ I)
    (hPDE : J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1) :
    HasDerivAt (scalarBlockCEntry a b c k p t)
      (-J.time t x / (a x * scalarScaleDensity a b c k x)) x := by
  let m := scalarScaleDensity a b c k
  have hm : m x ≠ 0 := (scalarScaleDensity_pos a b c hk x).ne'
  have ha := (R.positive x hx).ne'
  have h₁ := J.scalar_hasDerivAt_space (show (t,x) ∈ S ×ˢ I from ⟨ht,hx⟩)
  have h₂ := J.scalar_hasDerivAt_second (hS.prod R.isOpen)
    (show (t,x) ∈ S ×ˢ I from ⟨ht,hx⟩)
  have hd := (h₂.div (R.hasDerivAt_scaleDensity hc hx k) hm).neg
  have heq : scalarBlockCEntry a b c k p t = (fun y => -(deriv (p t) y / m y)) := by
    funext y
    simp only [scalarBlockCEntry, m, div_eq_mul_inv, neg_mul]
    ring
  rw [heq]
  apply hd.congr_deriv
  change -(((J.hessian t x 1 1) * m x - deriv (p t) x * (-(b x / a x) * m x)) / m x ^ 2) =
    -J.time t x / (a x * m x)
  rw [h₁.deriv, hPDE]
  field_simp [hm,ha]
  ring

/-- The true C entry solves the dual backward equation. The needed analytic
inputs are the primal backwards equation and the two continuous spatial jets
of the scale derivative. In particular the drift is only continuous. -/
theorem hasDerivAt_time_scalarBlockCEntry
    (hS : IsOpen S) (hSC : OrdConnected S) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    {p qx qxx : ℝ → ℝ → ℝ} (J : C12JetsOn (S ×ˢ I) p)
    (hPDE : ∀ t ∈ S, ∀ x ∈ I,
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1)
    (hqx : ∀ t ∈ S, ∀ x ∈ I, HasDerivAt (scalarBlockCEntry a b c k p t) (qx t x) x)
    (hqxx : ∀ t ∈ S, ∀ x ∈ I, HasDerivAt (qx t) (qxx t x) x)
    (hcx : ContinuousOn (uncurry qx) (S ×ˢ I))
    (hcxx : ContinuousOn (uncurry qxx) (S ×ˢ I))
    {t x : ℝ} (ht : t ∈ S) (hx : x ∈ I) :
    HasDerivAt (fun r => scalarBlockCEntry a b c k p r x)
      (a x * qxx t x + (deriv a x - b x) * qx t x) t := by
  let m := scalarScaleDensity a b c k
  let q := scalarBlockCEntry a b c k p
  let v := fun x => a x * m x
  let d := fun t x => a x * qxx t x + (deriv a x - b x) * qx t x
  have hm (y : ℝ) : m y ≠ 0 := (scalarScaleDensity_pos a b c hk y).ne'
  have hrel (r y : ℝ) : deriv (p r) y = -m y * q r y := by
    change deriv (p r) y = -m y * (-(m y)⁻¹ * deriv (p r) y)
    field_simp [hm y]
  have hD := hS.prod R.isOpen
  have ha (y : ℝ) (hy : y ∈ I) : HasDerivAt a (deriv a y) y :=
    ((R.diffusion.differentiableOn_one y hy).differentiableAt (R.isOpen.mem_nhds hy)).hasDerivAt
  have hv (y : ℝ) (hy : y ∈ I) : HasDerivAt v ((deriv a y - b y) * m y) y := by
    convert (ha y hy).mul (R.hasDerivAt_scaleDensity hc hy k) using 1
    change (deriv a y - b y) * m y = deriv a y * m y + a y * (-(b y / a y) * m y)
    field_simp [(R.positive y hy).ne']
    ring
  have hflux (r : ℝ) (hr : r ∈ S) (y : ℝ) (hy : y ∈ I) :
      J.time r y = -v y * qx r y := by
    have hpx := J.scalar_hasDerivAt_space (show (r,y) ∈ S ×ˢ I from ⟨hr,hy⟩)
    have hpxx := J.scalar_hasDerivAt_second hD (show (r,y) ∈ S ×ˢ I from ⟨hr,hy⟩)
    have hd := ((R.hasDerivAt_scaleDensity hc hy k).neg.mul (hqx r hr y hy)).congr_of_eventuallyEq
      (Eventually.of_forall (hrel r))
    have e := hpxx.deriv.symm.trans hd.deriv
    have e₁ := hpx.deriv.symm.trans (hrel r y)
    rw [hPDE r hr y hy, e, e₁]
    change a y * (-(-(b y / a y) * m y) * q r y + -m y * qx r y) +
      b y * (-m y * q r y) = -(a y * m y) * qx r y
    field_simp [(R.positive y hy).ne']
    ring
  have hDiffTime (r : ℝ) (hr : r ∈ S) (y : ℝ) (hy : y ∈ I) :
      HasDerivAt (J.time r) (-m y * d r y) y := by
    have H := (hv y hy).neg.mul (hqxx r hr y hy)
    have hEq : (J.time r) =ᶠ[𝓝 y] (fun z => -v z * qx r z) := by
      filter_upwards [R.isOpen.mem_nhds hy] with z hz using hflux r hr z hz
    convert H.congr_of_eventuallyEq hEq using 1
    dsimp [d,v]
    ring
  have aCont : ContinuousOn (fun z : ℝ × ℝ => a z.2) (S ×ˢ I) :=
    R.diffusion.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have bCont : ContinuousOn (fun z : ℝ × ℝ => b z.2) (S ×ˢ I) :=
    R.drift.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have daCont : ContinuousOn (deriv a) I :=
    R.diffusion.continuousOn_deriv_of_isOpen R.isOpen le_rfl
  have dCont : ContinuousOn (uncurry d) (S ×ˢ I) :=
    (aCont.mul hcxx).add ((daCont.comp continuous_snd.continuousOn (fun _ hz => hz.2) |>.sub bCont).mul hcx)
  have mCont : ContinuousOn (fun z : ℝ × ℝ => m z.2) (S ×ˢ I) :=
    (R.scaleDensity_continuousOn hc k).comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hd := hasDerivAt_time_of_space_derivative hS hSC R.isOpen
    (fun r hr y hy => J.hasDerivAt_time r y ⟨hr,hy⟩)
    (fun r hr y hy => (J.scalar_hasDerivAt_space (show (r,y) ∈ S ×ˢ I from ⟨hr,hy⟩)).congr_deriv
      ((J.scalar_hasDerivAt_space (show (r,y) ∈ S ×ˢ I from ⟨hr,hy⟩)).deriv.symm))
    hDiffTime J.continuous_time (mCont.neg.mul dCont) ht hx
  have heq : -(m x)⁻¹ * (-m x * d t x) = d t x := by field_simp [hm x]
  exact (hd.const_mul (-(m x)⁻¹)).congr_deriv heq

/-- Actual separate C¹,² jets for the C entry, with its dual generator
identity. A jointly continuous spatial derivative of the primal time jet
suffices for the extra regularity. No smoothness of b beyond (R) is used. -/
theorem exists_scalarBlockCEntry_jets
    (hS : IsOpen S) (hSC : OrdConnected S) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    {p ptx : ℝ → ℝ → ℝ} (J : C12JetsOn (S ×ˢ I) p)
    (hPDE : ∀ t ∈ S, ∀ x ∈ I,
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1)
    (hptx : ∀ t ∈ S, ∀ x ∈ I, HasDerivAt (J.time t) (ptx t x) x)
    (hcont : ContinuousOn (uncurry ptx) (S ×ˢ I)) :
    ∃ Q : C12JetsOn (S ×ˢ I) (scalarBlockCEntry a b c k p),
      ∀ t ∈ S, ∀ x ∈ I,
        Q.time t x = a x * Q.hessian t x 1 1 + (deriv a x - b x) * Q.space t x 1 := by
  let m := scalarScaleDensity a b c k
  let v : ℝ → ℝ := fun x => a x * m x
  let δ : ℝ → ℝ := fun x => deriv a x - b x
  let vx : ℝ → ℝ := fun x => δ x * m x
  let qx : ℝ → ℝ → ℝ := fun t x => -J.time t x / v x
  let qxx : ℝ → ℝ → ℝ := fun t x => (-ptx t x * v x - -J.time t x * vx x) / v x ^ 2
  let qt : ℝ → ℝ → ℝ := fun t x => a x * qxx t x + δ x * qx t x
  have hv0 (x : ℝ) (hx : x ∈ I) : v x ≠ 0 :=
    mul_ne_zero (R.positive x hx).ne' (scalarScaleDensity_pos a b c hk x).ne'
  have hv (x : ℝ) (hx : x ∈ I) : HasDerivAt v (vx x) x := by
    have ha := ((R.diffusion.differentiableOn_one x hx).differentiableAt (R.isOpen.mem_nhds hx)).hasDerivAt
    convert ha.mul (R.hasDerivAt_scaleDensity hc hx k) using 1
    change (deriv a x - b x) * m x = deriv a x * m x + a x * (-(b x / a x) * m x)
    field_simp [(R.positive x hx).ne']
    ring
  have hqx (t : ℝ) (ht : t ∈ S) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (scalarBlockCEntry a b c k p t) (qx t x) x :=
    R.hasDerivAt_space_scalarBlockCEntry hS hc hk J ht hx (hPDE t ht x hx)
  have hqxx (t : ℝ) (ht : t ∈ S) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (qx t) (qxx t x) x :=
    (hptx t ht x hx).neg.div (hv x hx) (hv0 x hx)
  have hm0 (x : ℝ) : m x ≠ 0 := (scalarScaleDensity_pos a b c hk x).ne'
  have hm : ContinuousOn (fun z : ℝ × ℝ => m z.2) (S ×ˢ I) :=
    (R.scaleDensity_continuousOn hc k).comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have ha : ContinuousOn (fun z : ℝ × ℝ => a z.2) (S ×ˢ I) :=
    R.diffusion.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hδ : ContinuousOn (fun z : ℝ × ℝ => δ z.2) (S ×ˢ I) :=
    R.dual.drift.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hvC : ContinuousOn (fun z : ℝ × ℝ => v z.2) (S ×ˢ I) := ha.mul hm
  have hqC : ContinuousOn (uncurry (scalarBlockCEntry a b c k p)) (S ×ˢ I) := by
    have h := ((hm.inv₀ (fun z _ => hm0 z.2)).neg.mul
      (J.continuous_space.clm_apply (continuousOn_const (c := (1 : ℝ)))))
    apply h.congr
    intro z hz
    exact congrArg (fun r => -(m z.2)⁻¹ * r) (J.scalar_hasDerivAt_space hz).deriv
  have hqxC : ContinuousOn (uncurry qx) (S ×ˢ I) :=
    J.continuous_time.neg.div hvC (fun z hz => hv0 z.2 hz.2)
  have hqxxC : ContinuousOn (uncurry qxx) (S ×ˢ I) :=
    ((hcont.neg.mul hvC).sub (J.continuous_time.neg.mul (hδ.mul hm))).div
      (hvC.pow 2) (fun z hz => pow_ne_zero _ (hv0 z.2 hz.2))
  have hqtC : ContinuousOn (uncurry qt) (S ×ˢ I) := (ha.mul hqxxC).add (hδ.mul hqxC)
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let LL : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toSpanSingletonCLE
  let Q : C12JetsOn (S ×ˢ I) (scalarBlockCEntry a b c k p) :=
    { time := qt
      space := fun t x => L (qx t x)
      hessian := fun t x => LL (L (qxx t x))
      continuous_value := hqC
      continuous_time := hqtC
      continuous_space := L.continuous.comp_continuousOn hqxC
      continuous_hessian := LL.continuous.comp_continuousOn (L.continuous.comp_continuousOn hqxxC)
      hasDerivAt_time := fun t x hx => R.hasDerivAt_time_scalarBlockCEntry hS hSC hc hk J hPDE
        hqx hqxx hqxC hqxxC hx.1 hx.2
      hasFDerivAt_space := fun t x hx => (hqx t hx.1 x hx.2).hasFDerivAt
      hasFDerivAt_hessian := fun t x hx =>
        ((L.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x (hqxx t hx.1 x hx.2)).hasFDerivAt }
  refine ⟨Q, ?_⟩
  intro t _ x _
  change qt t x = a x * (LL (L (qxx t x))) 1 1 + δ x * (L (qx t x)) 1
  simp [qt,L,LL]

/-- On the interior the speed factor in the literal C block is the actual
dual speed density in the compatible normalization. -/
theorem scalarBlockCEntry_eq_dual_speed {c k t x : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hx : x ∈ I) (p : ℝ → ℝ → ℝ) :
    scalarBlockCEntry a b c k p t x =
      -(scalarSpeedDensity a (fun y => deriv a y - b y) c (1 / (a c * k)) x)⁻¹ *
        deriv (p t) x := by
  rw [R.dual_speedDensity hc hx hk]
  rfl

end ScalarDiffusionRegularOn
end InterlacingDiffusions
