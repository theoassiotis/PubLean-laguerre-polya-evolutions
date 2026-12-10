import ISDE.Intertwiners.MeasureTests
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Order.GroupWithZero.OrderIso

/-! The signed Riesz representation needed in Lemma 2.4 of
arXiv:2408.00717v2. Decompose the restricted bounded functional into
positive functionals and use Mathlib's positive Riesz representation. -/

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ZeroAtInfty Pointwise Topology ENNReal

namespace ISDE

variable {S : Type*} [TopologicalSpace S]

local instance : PosSMulMono ℝ C_c(S, ℝ) where
  smul_le_smul_of_nonneg_left := by
    intro r hr f g h
    exact CompactlySupportedContinuousMap.le_def.mpr fun x =>
      mul_le_mul_of_nonneg_left (CompactlySupportedContinuousMap.le_def.mp h x) hr

private def compactSupportToC0Linear : C_c(S, ℝ) →ₗ[ℝ] C₀(S, ℝ) where
  toFun f := compactSupportToC0 f.toContinuousMap f.hasCompactSupport
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private noncomputable def upperValues (Λ : C_c(S, ℝ) →ₗ[ℝ] ℝ) (f : C_c(S, ℝ)) : Set ℝ :=
  Λ '' Icc 0 f

private noncomputable def envelope (Λ : C_c(S, ℝ) →ₗ[ℝ] ℝ) (f : C_c(S, ℝ)) : ℝ :=
  sSup (upperValues Λ f)

private theorem upperValues_nonempty (Λ : C_c(S, ℝ) →ₗ[ℝ] ℝ) {f : C_c(S, ℝ)} (hf : 0 ≤ f) :
    (upperValues Λ f).Nonempty :=
  ⟨Λ 0, ⟨0, ⟨le_rfl, hf⟩, rfl⟩⟩

private theorem upperValues_bound (Λ : C_c(S, ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hΛ : ∀ f, ‖Λ f‖ ≤ C * ‖f.toBoundedContinuousFunction‖) {f : C_c(S, ℝ)} {r : ℝ}
    (hr : r ∈ upperValues Λ f) : r ≤ C * ‖f.toBoundedContinuousFunction‖ := by
  obtain ⟨g, hg, rfl⟩ := hr
  have hgf : ‖g.toBoundedContinuousFunction‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro x
    have h₀ := CompactlySupportedContinuousMap.le_def.mp hg.1 x
    have h₁ := CompactlySupportedContinuousMap.le_def.mp hg.2 x
    change 0 ≤ g x at h₀
    change g x ≤ f x at h₁
    change ‖g x‖ ≤ _
    rw [Real.norm_of_nonneg h₀]
    exact h₁.trans ((le_abs_self _).trans (f.toBoundedContinuousFunction.norm_coe_le_norm x))
  exact (le_abs_self _).trans ((hΛ g).trans (mul_le_mul_of_nonneg_left hgf hC))

private theorem upperValues_bdd (Λ : C_c(S, ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hΛ : ∀ f, ‖Λ f‖ ≤ C * ‖f.toBoundedContinuousFunction‖) (f : C_c(S, ℝ)) :
    BddAbove (upperValues Λ f) :=
  ⟨_, fun _ => upperValues_bound Λ hC hΛ⟩

private theorem upperValues_add (Λ : C_c(S, ℝ) →ₗ[ℝ] ℝ) {f g : C_c(S, ℝ)}
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    upperValues Λ (f + g) = upperValues Λ f + upperValues Λ g := by
  ext r
  constructor
  · rintro ⟨h, hh, rfl⟩
    let h₁ := h ⊓ f
    let h₂ := h - h₁
    have hh₁ : h₁ ∈ Icc 0 f := ⟨le_inf hh.1 hf, inf_le_right⟩
    have hh₂ : h₂ ∈ Icc 0 g := by
      constructor
      · exact sub_nonneg.mpr inf_le_left
      · apply CompactlySupportedContinuousMap.le_def.mpr
        intro x
        have h₀ := CompactlySupportedContinuousMap.le_def.mp hg x
        have hhg := CompactlySupportedContinuousMap.le_def.mp hh.2 x
        change 0 ≤ g x at h₀
        change h x ≤ f x + g x at hhg
        change h x - min (h x) (f x) ≤ g x
        by_cases hx : h x ≤ f x
        · rw [min_eq_left hx, sub_self]
          exact h₀
        · rw [min_eq_right (le_of_not_ge hx)]
          linarith
    refine Set.mem_add.mpr ⟨Λ h₁, ⟨h₁, hh₁, rfl⟩, Λ h₂, ⟨h₂, hh₂, rfl⟩, ?_⟩
    rw [← map_add]
    congr 1
    dsimp [h₂]
    abel
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a + b, ⟨add_nonneg ha.1 hb.1, add_le_add ha.2 hb.2⟩, map_add Λ a b⟩

private theorem envelope_add (Λ : C_c(S, ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hΛ : ∀ f, ‖Λ f‖ ≤ C * ‖f.toBoundedContinuousFunction‖) {f g : C_c(S, ℝ)} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    envelope Λ (f + g) = envelope Λ f + envelope Λ g := by
  unfold envelope
  rw [upperValues_add Λ hf hg, csSup_add (upperValues_nonempty Λ hf)
    (upperValues_bdd Λ hC hΛ _) (upperValues_nonempty Λ hg) (upperValues_bdd Λ hC hΛ _)]

private theorem envelope_zero (Λ : C_c(S, ℝ) →ₗ[ℝ] ℝ) : envelope Λ 0 = 0 := by
  simp [envelope, upperValues]

private theorem envelope_smul (Λ : C_c(S, ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hΛ : ∀ f, ‖Λ f‖ ≤ C * ‖f.toBoundedContinuousFunction‖) {f : C_c(S, ℝ)} (hf : 0 ≤ f)
    {r : ℝ} (hr : 0 ≤ r) : envelope Λ (r • f) = r * envelope Λ f := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [zero_smul, zero_mul, envelope_zero]
  have he : upperValues Λ (r • f) = (fun x => r * x) '' upperValues Λ f := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨Λ (r⁻¹ • g), ⟨r⁻¹ • g, ⟨smul_nonneg (inv_pos.mpr hr).le hg.1, ?_⟩, rfl⟩, ?_⟩
      · have h := smul_le_smul_of_nonneg_left hg.2 (inv_pos.mpr hr).le
        rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h
      · simp only [map_smul, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨r • g, ⟨smul_nonneg hr.le hg.1, smul_le_smul_of_nonneg_left hg.2 hr.le⟩, ?_⟩
      exact map_smul Λ r g
  unfold envelope
  rw [he]
  exact ((OrderIso.mulLeft₀ r hr).map_csSup' (upperValues_nonempty Λ hf)
    (upperValues_bdd Λ hC hΛ f)).symm

private noncomputable def linearEnvelope (Λ : C_c(S, ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hΛ : ∀ f, ‖Λ f‖ ≤ C * ‖f.toBoundedContinuousFunction‖) : C_c(S, ℝ) →ₗ[ℝ] ℝ where
  toFun f := envelope Λ (f ⊔ 0) - envelope Λ ((-f) ⊔ 0)
  map_add' f g := by
    have hs : ((f + g) ⊔ 0) + ((-f) ⊔ 0) + ((-g) ⊔ 0) =
        ((-(f + g)) ⊔ 0) + (f ⊔ 0) + (g ⊔ 0) := by
      ext x
      simp only [CompactlySupportedContinuousMap.sup_apply, CompactlySupportedContinuousMap.add_apply,
        CompactlySupportedContinuousMap.neg_apply, CompactlySupportedContinuousMap.zero_apply]
      have h (a : ℝ) : max a 0 - max (-a) 0 = a := by
        by_cases ha : 0 ≤ a
        · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), sub_zero]
        · rw [max_eq_right (le_of_not_ge ha), max_eq_left (neg_nonneg.mpr (le_of_not_ge ha))]
          ring
      linarith [h (f x), h (g x), h (f x + g x)]
    have h := congrArg (envelope Λ) hs
    simp only [envelope_add Λ hC hΛ (add_nonneg le_sup_right le_sup_right) le_sup_right,
      envelope_add Λ hC hΛ le_sup_right le_sup_right] at h
    change _ - _ = (_ - _) + (_ - _)
    linarith
  map_smul' r f := by
    have hh (a : ℝ) (ha : 0 ≤ a) (u : C_c(S, ℝ)) :
        envelope Λ ((a • u) ⊔ 0) = a * envelope Λ (u ⊔ 0) := by
      have he : (a • u) ⊔ 0 = a • (u ⊔ 0) := by
        ext x
        simp only [CompactlySupportedContinuousMap.sup_apply, CompactlySupportedContinuousMap.smul_apply,
          CompactlySupportedContinuousMap.zero_apply, smul_eq_mul]
        simpa only [mul_zero] using (mul_max_of_nonneg (u x) 0 ha).symm
      rw [he, envelope_smul Λ hC hΛ le_sup_right ha]
    change envelope Λ ((r • f) ⊔ 0) - envelope Λ ((-(r • f)) ⊔ 0) = r * _
    by_cases hr : 0 ≤ r
    · rw [smul_neg r f |>.symm, hh r hr f, hh r hr (-f)]
      ring
    · have ha : 0 ≤ -r := neg_nonneg.mpr (le_of_not_ge hr)
      have h₁ : envelope Λ ((r • f) ⊔ 0) = -r * envelope Λ ((-f) ⊔ 0) :=
        (congrArg (fun v => envelope Λ (v ⊔ 0)) (show r • f = (-r) • (-f) by
          ext x
          change r * f x = -r * -f x
          ring)).trans (hh (-r) ha (-f))
      have h₂ : envelope Λ ((-(r • f)) ⊔ 0) = -r * envelope Λ (f ⊔ 0) :=
        (congrArg (fun v => envelope Λ (v ⊔ 0)) (neg_smul r f).symm).trans (hh (-r) ha f)
      rw [h₁, h₂]
      ring

private theorem linearEnvelope_of_nonneg (Λ : C_c(S, ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hΛ : ∀ f, ‖Λ f‖ ≤ C * ‖f.toBoundedContinuousFunction‖) {f : C_c(S, ℝ)} (hf : 0 ≤ f) :
    linearEnvelope Λ hC hΛ f = envelope Λ f := by
  change envelope Λ (f ⊔ 0) - envelope Λ ((-f) ⊔ 0) = _
  rw [sup_eq_left.mpr hf, sup_eq_right.mpr (neg_nonpos.mpr hf), envelope_zero, sub_zero]

private theorem finite_riesz_of_bound [MeasurableSpace S] [BorelSpace S] [T2Space S]
    [LocallyCompactSpace S] [SigmaCompactSpace S] (P : C_c(S, ℝ) →ₚ[ℝ] ℝ) {C : ℝ}
    (h : ∀ f, 0 ≤ f → ‖f.toBoundedContinuousFunction‖ ≤ 1 → P f ≤ C) :
    IsFiniteMeasure (RealRMK.rieszMeasure P) := by
  let μ := RealRMK.rieszMeasure P
  refine ⟨(show μ univ ≤ ENNReal.ofReal C from ?_).trans_lt ENNReal.ofReal_lt_top⟩
  rw [← iUnion_compactCovering S, Monotone.measure_iUnion]
  · apply iSup_le
    intro n
    let K := compactCovering S n
    have hK : IsCompact K := isCompact_compactCovering S n
    obtain ⟨f, hf, _, hfC, hpos⟩ := exists_continuous_one_zero_of_isCompact
      hK isClosed_empty (disjoint_empty K)
    let g : C_c(S, ℝ) := ⟨f, hfC⟩
    have h₀ : 0 ≤ g := CompactlySupportedContinuousMap.le_def.mpr fun x => (hpos x).1
    have h₁ : ‖g.toBoundedContinuousFunction‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x => by
        change ‖f x‖ ≤ 1
        rw [Real.norm_of_nonneg (hpos x).1]
        exact (hpos x).2
    have hg (x : S) (hx : x ∈ K) : g x = 1 := hf hx
    exact (RealRMK.rieszMeasure_le_of_eq_one P (f := g) (fun x => (hpos x).1) hK hg).trans
      (ENNReal.ofReal_le_ofReal (h g h₀ h₁))
  · exact monotone_accumulate

private theorem denseRange_compactSupportToC0Linear [LocallyCompactSpace S] [T2Space S] :
    DenseRange (compactSupportToC0Linear (S := S)) := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hf : ∀ᶠ x in cocompact S, ‖f x‖ < ε / 2 := by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp (zero_at_infty f) _ (half_pos hε))
  obtain ⟨K, hK, hsmall⟩ := mem_cocompact.mp hf
  obtain ⟨φ, hφK, _, hφC, hφ⟩ := exists_continuous_one_zero_of_isCompact
    hK isClosed_empty (disjoint_empty K)
  let g : C_c(S, ℝ) := ⟨φ * f.toContinuousMap, hφC.mul_right⟩
  refine ⟨compactSupportToC0Linear g, mem_range_self g, ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  change ‖(f - compactSupportToC0Linear g).toBCF‖ ≤ ε / 2
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro x
  change ‖f x - φ x * f x‖ ≤ ε / 2
  by_cases hx : x ∈ K
  · have hφone : φ x = (1 : ℝ) := hφK hx
    rw [hφone, one_mul, sub_self, norm_zero]
    exact (half_pos hε).le
  · rw [← one_sub_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hφ x).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hφ x).1])).trans (hsmall hx).le

/-- A bounded real functional on `C₀` is represented by a difference of
two finite regular positive measures. -/
theorem exists_finite_regular_integral_sub [MeasurableSpace S] [BorelSpace S] [T2Space S]
    [LocallyCompactSpace S] [SigmaCompactSpace S] (Ψ : C₀(S, ℝ) →L[ℝ] ℝ) :
    ∃ μ ν : Measure S, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ μ.Regular ∧ ν.Regular ∧
      ∀ f : C₀(S, ℝ), Ψ f = (∫ x, f x ∂μ) - (∫ x, f x ∂ν) := by
  let Λ := Ψ.toLinearMap.comp (compactSupportToC0Linear (S := S))
  have hΛ (f : C_c(S, ℝ)) : ‖Λ f‖ ≤ ‖Ψ‖ * ‖f.toBoundedContinuousFunction‖ := Ψ.le_opNorm (compactSupportToC0Linear f)
  let U := linearEnvelope Λ (norm_nonneg Ψ) hΛ
  have hU (f : C_c(S, ℝ)) (hf : 0 ≤ f) : U f = envelope Λ f :=
    linearEnvelope_of_nonneg Λ (norm_nonneg Ψ) hΛ hf
  have hpos (f : C_c(S, ℝ)) (hf : 0 ≤ f) : 0 ≤ U f := by
    rw [hU _ hf]
    have h := le_csSup (upperValues_bdd Λ (norm_nonneg Ψ) hΛ f)
      (show Λ 0 ∈ upperValues Λ f from ⟨0, ⟨le_rfl, hf⟩, rfl⟩)
    simpa only [map_zero, envelope] using h
  have hdom (f : C_c(S, ℝ)) (hf : 0 ≤ f) : Λ f ≤ U f := by
    rw [hU _ hf]
    exact le_csSup (upperValues_bdd Λ (norm_nonneg Ψ) hΛ f) ⟨f, ⟨hf, le_rfl⟩, rfl⟩
  have hb (f : C_c(S, ℝ)) (hf : 0 ≤ f) : U f ≤ ‖Ψ‖ * ‖f.toBoundedContinuousFunction‖ := by
    rw [hU _ hf]
    exact csSup_le (upperValues_nonempty Λ hf) fun _ hx => upperValues_bound Λ (norm_nonneg Ψ) hΛ hx
  let P : C_c(S, ℝ) →ₚ[ℝ] ℝ :=
    { __ := U
      monotone' := fun f g hfg => by
        have h := hpos (g - f) (sub_nonneg.mpr hfg)
        rwa [map_sub, sub_nonneg] at h }
  let Q : C_c(S, ℝ) →ₚ[ℝ] ℝ :=
    { __ := U - Λ
      monotone' := fun f g hfg => by
        have h : 0 ≤ (U - Λ) (g - f) := sub_nonneg.mpr (hdom (g - f) (sub_nonneg.mpr hfg))
        rwa [map_sub, sub_nonneg] at h }
  let μ := RealRMK.rieszMeasure P
  let ν := RealRMK.rieszMeasure Q
  letI : IsFiniteMeasure μ := finite_riesz_of_bound P fun f hf hn =>
    (hb f hf).trans (mul_le_of_le_one_right (norm_nonneg Ψ) hn)
  letI : IsFiniteMeasure ν := finite_riesz_of_bound (C := 2 * ‖Ψ‖) Q fun f hf hn => by
    change U f - Λ f ≤ _
    have hp := (hb f hf).trans (mul_le_of_le_one_right (norm_nonneg Ψ) hn)
    have hq := (hΛ f).trans (mul_le_of_le_one_right (norm_nonneg Ψ) hn)
    rw [Real.norm_eq_abs] at hq
    linarith [neg_le_abs (Λ f)]
  refine ⟨μ, ν, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have h' (f : C_c(S, ℝ)) :
      Ψ (compactSupportToC0Linear f) = (∫ x, f x ∂μ) - (∫ x, f x ∂ν) := by
    rw [RealRMK.integral_rieszMeasure P, RealRMK.integral_rieszMeasure Q]
    change Λ f = U f - (U f - Λ f)
    ring
  exact isClosed_property denseRange_compactSupportToC0Linear
    (isClosed_eq Ψ.continuous ((integralC0 μ).continuous.sub (integralC0 ν).continuous)) h'

end ISDE
