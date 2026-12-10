module

public import LaguerreEvolution.Internal.CompactVectorBounds
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth bounded-derivative tests for reciprocal logarithmic observations.
The cutoff agrees with the exact quotient on a neighborhood of every
stopped state, including the endpoints of the localization inequalities. -/

@[expose] public section

noncomputable section

open Filter Set Metric
open scoped ContDiff NNReal Topology

namespace GLNSpde
open LaguerreGeneral.Internal

/-- Extend a real C² test from an open finite-dimensional chart near a
compact subset. The construction uses the same compact-neighborhood cutoff
as the pinned `ISDE.Finite.exists_contDiff_cutoff_on_matrixSimple`. -/
theorem exists_contDiff_compactSupport_extension_on_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (g : E → ℝ) {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hg : ∀ x ∈ U, ContDiffAt ℝ 2 g x) :
    ∃ f : E → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] g := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn :
    ContinuousOn (id : E → E) K)
  let V := U ∩ Metric.ball (0 : E) (R+1)
  have hV : IsOpen V := hU.inter Metric.isOpen_ball
  have hKV : K ⊆ V := by
    intro x hx
    refine ⟨hKU hx, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (hR x hx).trans_lt (lt_add_one R)
  obtain ⟨W, hWo, hKW, hWV⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hKV)
  obtain ⟨S, hSo, hKS, hSW⟩ := hK.exists_isOpen_closure_subset (hWo.mem_nhdsSet.mpr hKW)
  obtain ⟨χ, hχ, _, hSupp, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 2) hWo (isClosed_closure (s := S)) hSW
  let f : E → ℝ := χ * g
  have hTop : tsupport χ = closure W := by
    change closure (Function.support χ) = closure W
    rw [hSupp]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ closure W
    · exact hχ.contDiffAt.mul (hg x (hWV hx).1)
    · have hZero : χ =ᶠ[𝓝 x] (fun _ => 0) :=
        notMem_tsupport_iff_eventuallyEq.mp (hTop ▸ hx)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact hZero.mono fun y hy => by simp only [f, Pi.mul_apply, hy, zero_mul]
  · apply (isCompact_closedBall (0 : E) (R+1)).of_isClosed_subset isClosed_closure
    intro x hx
    exact Metric.ball_subset_closedBall (hWV (hTop ▸ tsupport_mul_subset_left hx)).2
  · intro x hx
    filter_upwards [hSo.mem_nhds (hKS hx)] with y hy
    simp only [f, Pi.mul_apply, (hOne y).mp (subset_closure hy), one_mul]

/-- The vector derivatives of a compactly supported C² scalar test are
bounded globally, with bounds independent of the coordinates. -/
theorem exists_global_vectorDerivative_bounds_of_compactSupport
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) :
    ∃ C₁ C₂ : ℝ≥0, (∀ i x, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ)) ∧
      (∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ)) := by
  obtain ⟨C₁, C₂, h₁, h₂⟩ := compact_vector_derivative_bounds f hf (tsupport f) hK
  refine ⟨C₁, C₂, ?_, ?_⟩
  · intro i x
    by_cases hx : x ∈ tsupport f
    · exact h₁ x hx i
    · simp only [vectorPartial, fderiv_of_notMem_tsupport ℝ hx,
        zero_apply, norm_zero, NNReal.coe_nonneg]
  · intro i j x
    by_cases hx : x ∈ tsupport f
    · exact h₂ x hx i j
    · have hx' : x ∉ tsupport (fderiv ℝ f) := fun h => hx (tsupport_fderiv_subset ℝ h)
      simp only [vectorSecondPartial, fderiv_of_notMem_tsupport ℝ hx',
        zero_apply, norm_zero, NNReal.coe_nonneg]

/-- Germ agreement determines both literal coordinate derivatives used by
finite-vector Itô. -/
theorem vectorPartials_eq_of_eventuallyEq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → ℝ} {x : ι → ℝ} (h : f =ᶠ[𝓝 x] g) :
    (∀ i, vectorPartial f i x = vectorPartial g i x) ∧
      (∀ i j, vectorSecondPartial f i j x = vectorSecondPartial g i j x) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · unfold vectorPartial
    rw [h.fderiv_eq (𝕜 := ℝ)]
  · unfold vectorSecondPartial
    rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

/-- The real or imaginary part (or any real-linear observation) of the
complex quotient is C² at every nonsingular point. -/
theorem contDiffAt_complexQuotientObservation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] ℂ) (L : ℂ →L[ℝ] ℝ) {x : E} (hB : B x ≠ 0) :
    ContDiffAt ℝ 2 (fun y => L (A y / B y)) x := by
  have hA : ContDiffAt ℝ 2 A x := A.contDiff.contDiffAt
  have hInv : ContDiffAt ℝ 2 (fun y => (B y)⁻¹) x := B.contDiff.contDiffAt.fun_inv hB
  exact L.contDiff.contDiffAt.comp x (by simpa only [div_eq_mul_inv] using hA.mul hInv)

/-- A single globally bounded C² test with bounded derivatives realizes
the physical quotient on the whole safe chart. -/
theorem exists_stoppedComplexQuotientCutoff_with_valueBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : (ι → ℝ) →L[ℝ] ℂ) (L : ℂ →L[ℝ] ℝ) (R δ : ℝ) (hδ : 0 < δ) :
    ∃ (f : (ι → ℝ) → ℝ) (C₀ C₁ C₂ : ℝ≥0), ContDiff ℝ 2 f ∧
      (∀ x, ‖f x‖ ≤ (C₀ : ℝ)) ∧
      (∀ i x, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ)) ∧
      (∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ)) ∧
      (∀ x, ‖x‖ ≤ R → δ ≤ ‖B x‖ → f =ᶠ[𝓝 x] (fun y => L (A y / B y))) := by
  let K : Set (ι → ℝ) := Metric.closedBall 0 R ∩ {x | δ ≤ ‖B x‖}
  let U : Set (ι → ℝ) := {x | B x ≠ 0}
  have hK : IsCompact K := (isCompact_closedBall (0 : ι → ℝ) R).inter_right
    (isClosed_le continuous_const B.continuous.norm)
  have hU : IsOpen U := isOpen_ne_fun B.continuous continuous_const
  have hKU : K ⊆ U := fun x hx => norm_pos_iff.mp (hδ.trans_le hx.2)
  obtain ⟨f, hf, hfc, hEq⟩ := exists_contDiff_compactSupport_extension_on_compact
    (fun y => L (A y / B y)) hU hK hKU (fun _ hx => contDiffAt_complexQuotientObservation A B L hx)
  obtain ⟨C₀, hC₀⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨C₁, C₂, hC₁, hC₂⟩ := exists_global_vectorDerivative_bounds_of_compactSupport f hf hfc
  refine ⟨f, C₀.toNNReal, C₁, C₂, hf, fun x => (hC₀ x).trans (Real.le_coe_toNNReal C₀),
    hC₁, hC₂, fun x hx hB => hEq x ⟨?_, hB⟩⟩
  simpa only [mem_closedBall, dist_zero_right] using hx

/-- A single globally C² bounded-derivative test realizes the physical
quotient and its derivatives at every state with bounded vector norm
and denominator bounded away from zero. -/
theorem exists_stoppedComplexQuotientCutoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : (ι → ℝ) →L[ℝ] ℂ) (L : ℂ →L[ℝ] ℝ) (R δ : ℝ) (hδ : 0 < δ) :
    ∃ (f : (ι → ℝ) → ℝ) (C₁ C₂ : ℝ≥0), ContDiff ℝ 2 f ∧
      (∀ i x, ‖vectorPartial f i x‖ ≤ (C₁ : ℝ)) ∧
      (∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (C₂ : ℝ)) ∧
      (∀ x, ‖x‖ ≤ R → δ ≤ ‖B x‖ → f =ᶠ[𝓝 x] (fun y => L (A y / B y))) := by
  obtain ⟨f, _, C₁, C₂, hf, _, hC₁, hC₂, hEq⟩ :=
    exists_stoppedComplexQuotientCutoff_with_valueBound A B L R δ hδ
  exact ⟨f, C₁, C₂, hf, hC₁, hC₂, hEq⟩

end GLNSpde
