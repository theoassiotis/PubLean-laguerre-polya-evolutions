import GLNSpde.Stochastic.StoppedComplexQuotientCutoff
import GLNSpde.Stochastic.ContinuousMartingaleCoordinateIto

/-! Reciprocal Itô tests for a bounded finite set of nonzero coordinates
with diagonal square covariation. -/

noncomputable section

open Filter Metric MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace GLNSpde

local notation "Time" => ℝ≥0

private theorem reciprocal_secondDeriv {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv (fun u : ℝ => u⁻¹)) x = 2 * (x⁻¹)^3 := by
  rw [deriv_inv']
  have hEq : (fun u : ℝ => -(u^2)⁻¹) = fun u => -(u⁻¹)^2 := by
    funext u
    rw [inv_pow]
  rw [hEq]
  have h : HasDerivAt (fun u : ℝ => -(u⁻¹)^2)
      (-(2 * (x⁻¹)^(2-1) * (-(x^2)⁻¹))) x :=
    ((hasDerivAt_inv hx).pow 2).neg
  rw [h.deriv, inv_pow]
  ring

private theorem exists_reciprocalCutoff (δ R : ℝ) (hδ : 0 < δ) :
    ∃ (f : ℝ → ℝ) (C₁ C₂ : ℝ≥0), ContDiff ℝ 2 f ∧
      (∀ x, ‖deriv f x‖ ≤ (C₁ : ℝ)) ∧
      (∀ x, ‖deriv (deriv f) x‖ ≤ (C₂ : ℝ)) ∧
      ∀ x, δ ≤ ‖x‖ → ‖x‖ ≤ R →
        f x = x⁻¹ ∧ deriv f x = -(x^2)⁻¹ ∧ deriv (deriv f) x = 2 * (x⁻¹)^3 := by
  let K : Set ℝ := closedBall 0 R ∩ {x | δ ≤ ‖x‖}
  let U : Set ℝ := {x | x ≠ 0}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hU : IsOpen U := isOpen_ne
  have hKU : K ⊆ U := fun x hx => norm_pos_iff.mp (hδ.trans_le hx.2)
  obtain ⟨f, hf, hfc, he⟩ := exists_contDiff_compactSupport_extension_on_compact
    (fun x : ℝ => x⁻¹) hU hK hKU (fun x hx => contDiffAt_id.fun_inv hx)
  have h₁c : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have h₁ : ContDiff ℝ 1 (deriv f) := by
    apply ContDiff.deriv'
    norm_num
    exact hf
  have h₂c : Continuous (deriv (deriv f)) := h₁.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := hfc.deriv.exists_bound_of_continuous h₁c
  obtain ⟨D, hD⟩ := hfc.deriv.deriv.exists_bound_of_continuous h₂c
  refine ⟨f, ⟨max C 0, le_max_right _ _⟩, ⟨max D 0, le_max_right _ _⟩, hf,
    fun x => (hC x).trans (le_max_left _ _), fun x => (hD x).trans (le_max_left _ _), ?_⟩
  intro x hx hR
  have hMem : x ∈ K := ⟨by simpa only [mem_closedBall, dist_zero_right] using hR,hx⟩
  have hh := he x hMem
  exact ⟨hh.self_of_nhds, hh.deriv_eq.trans deriv_inv,
    hh.deriv.deriv_eq.trans (reciprocal_secondDeriv (hKU hMem))⟩

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time (inferInstance : MeasurableSpace Ω)}
  {U : Time → Ω → ι → ℝ}

set_option maxHeartbeats 1600000 in
/-- On a bounded nonzero range apply the reciprocal Itô formula using
one compactly supported smooth extension. A common time multiplier
vanishes off the active stopped window. The exact transformed drift
is determined by the reciprocal jets and diagonal square rate. -/
theorem exists_coordinateReciprocalItoTests_of_diagonalSquareRate (c : ℝ≥0)
    (D : BoundedContinuousSemimartingale F P U)
    (hUa : StronglyAdapted F U) (hUc : ∀ p, Continuous (fun t => U t p))
    (hDa : ∀ k, StronglyAdapted F (fun t p => ∫ q in (0 : ℝ)..(t : ℝ), D.drift k q p))
    (χ : ℝ → Ω → ℝ) (d e : ι → ℝ → Ω → ℝ) (δ R : ℝ) (hδ : 0 < δ)
    (hRange : ∀ᵐ ω ∂P, ∀ t k, δ ≤ ‖U t ω k‖ ∧ ‖U t ω k‖ ≤ R)
    (hD : ∀ᵐ ω ∂P, ∀ q : ℝ, 0 ≤ q → ∀ k, D.drift k q ω = χ q ω * d k q ω)
    (hC : ∀ᵐ ω ∂P, ∀ q : ℝ, 0 ≤ q → ∀ i j,
      D.covariance i j q ω = χ q ω * (if i = j then (c : ℝ) * (U q.toNNReal ω i)^2 else 0))
    (hDrift : ∀ᵐ ω ∂P, ∀ q : ℝ, 0 ≤ q → χ q ω ≠ 0 → ∀ k,
      -((U q.toNNReal ω k)^2)⁻¹ * d k q ω + (c : ℝ) * (U q.toNNReal ω k)⁻¹ = e k q ω) :
    ∃ J : ι → Time → Ω → ℝ, ∃ A : ι → ι → Time → Ω → ℝ,
      (∀ k, Martingale (J k) F P) ∧
      (∀ i j, Martingale (fun t ω => J i t ω * J j t ω - A i j t ω) F P) ∧
      ∀ᵐ ω ∂P, (∀ k t, J k t ω = (U t ω k)⁻¹ - (U 0 ω k)⁻¹ -
        ∫ q in (0 : ℝ)..(t : ℝ), χ q ω * e k q ω) ∧
      ∀ i j t, A i j t ω = ∫ q in (0 : ℝ)..(t : ℝ),
        χ q ω * (if i = j then (c : ℝ) * ((U q.toNNReal ω i)⁻¹)^2 else 0) := by
  obtain ⟨f,C₁,C₂,hf,hf₁,hf₂,hfEq⟩ := exists_reciprocalCutoff δ R hδ
  refine ⟨fun k => coordinateItoResidual D k f, fun i j => coordinateItoMixedBracket D i j f f,
    fun k => martingale_coordinateItoResidual D hUa hUc hDa k f hf C₁ C₂ hf₁ hf₂,
    fun i j => martingale_coordinateItoResidual_product_compensated D hUa hUc hDa i j f f hf hf
      C₁ C₂ C₁ C₂ hf₁ hf₂ hf₁ hf₂, ?_⟩
  filter_upwards [hRange,hD,hC,hDrift] with ω hRan hDω hCω hDriftω
  have hfU (t : Time) (k : ι) := hfEq (U t ω k) (hRan t k).1 (hRan t k).2
  have hn (t : Time) (k : ι) : U t ω k ≠ 0 :=
    norm_pos_iff.mp (hδ.trans_le (hRan t k).1)
  have hDeriv (q : ℝ) (hq : 0 ≤ q) (k : ι) :
      deriv f (U q.toNNReal ω k) * D.drift k q ω +
        (1/2 : ℝ) * deriv (deriv f) (U q.toNNReal ω k) * D.covariance k k q ω =
        χ q ω * e k q ω := by
    have hfq := hfU q.toNNReal k
    rw [hfq.2.1, hfq.2.2, hDω q hq k, hCω q hq k k]
    simp only [ite_true]
    by_cases hq₀ : χ q ω = 0
    · simp [hq₀]
    · rw [← hDriftω q hq hq₀ k]
      field_simp [hn q.toNNReal k]
  have hBracket (q : ℝ) (hq : 0 ≤ q) (i j : ι) :
      (deriv f (U q.toNNReal ω i) * deriv f (U q.toNNReal ω j)) * D.covariance i j q ω =
        χ q ω * (if i = j then (c : ℝ) * ((U q.toNNReal ω i)⁻¹)^2 else 0) := by
    rw [(hfU q.toNNReal i).2.1,(hfU q.toNNReal j).2.1,hCω q hq i j]
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      field_simp [hn q.toNNReal i]
    · simp [hij]
  refine ⟨?_,?_⟩
  · intro k t
    rw [coordinateItoResidual, (hfU t k).1, (hfU 0 k).1]
    congr 1
    let a (q : ℝ) := deriv f (U q.toNNReal ω k) * D.drift k q ω
    let b (q : ℝ) := deriv (deriv f) (U q.toNNReal ω k) * D.covariance k k q ω
    have hU : Continuous (fun q : ℝ => U q.toNNReal ω k) :=
      (continuous_apply k).comp ((hUc ω).comp continuous_real_toNNReal)
    have hf' : ContDiff ℝ 1 (deriv f) := by
      apply ContDiff.deriv'
      norm_num
      exact hf
    have ha : IntervalIntegrable a volume 0 (t : ℝ) :=
      (D.drift_integrable k ω t).continuousOn_mul
        ((hf.continuous_deriv (by norm_num)).comp hU).continuousOn
    have hb : IntervalIntegrable b volume 0 (t : ℝ) :=
      (D.covariance_integrable k k ω t).continuousOn_mul
        ((hf'.continuous_deriv le_rfl).comp hU).continuousOn
    change (∫ q in (0 : ℝ)..(t : ℝ), a q) + (1/2 : ℝ) * (∫ q in (0 : ℝ)..(t : ℝ), b q) = _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ha (hb.const_mul _)]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le t.coe_nonneg] at hq
    dsimp only [a,b]
    have h := hDeriv q hq.1 k
    linarith only [h]
  · intro i j t
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le t.coe_nonneg] at hq
    exact hBracket q hq.1 i j

end GLNSpde
