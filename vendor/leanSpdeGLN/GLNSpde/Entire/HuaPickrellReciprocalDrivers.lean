import GLNSpde.Draft.Conditional
import ISDE.Probability.StoppedReciprocalDriverPaths

/-! The signed inverse-integrand adapter for Proposition 1.8. A fixed
sign on each reciprocal-zero branch brings the diffusion coefficient
into the positive interval used by the pinned ISDE construction. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Interval NNReal Topology
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde

/-- The native and receiving sums use literally the same dyadic left
endpoints, including the division by (2^n) in the physical clock. -/
theorem draft_itoSum_eq_isde {Ω : Type} (H B : Draft.Process Ω ℝ)
    (t : Draft.Time) (n : ℕ) (w : Ω) :
    Draft.itoSum H B t n w = ISDE.itoSum (fun r => H r w) (fun r => B r w) t n := rfl

/-- The fixed orientation of the two reciprocal-zero sequences. -/
def hpReciprocalSign (i : Draft.ZeroIndex) : ℝ := i.elim (fun _ => -1) (fun _ => 1)

theorem hpReciprocalSign_abs (i : Draft.ZeroIndex) : |hpReciprocalSign i| = 1 := by
  cases i <;> norm_num [hpReciprocalSign]

/-- Assumption 1.7 supplies the deterministic sign of the actual
reciprocal root on each of the two branches. -/
theorem hpReciprocalSign_mul_inv_eq_abs {c : ℝ} {p : Draft.Path (Draft.LP c)}
    {roots : Draft.Time → Draft.ZeroIndex → ℝ} (h : Draft.obeysAssumption17 p roots)
    (t : Draft.Time) (i : Draft.ZeroIndex) :
    hpReciprocalSign i * (roots t i)⁻¹ = |(roots t i)⁻¹| := by
  cases i with
  | inl i =>
    have hi : (roots t (.inl i))⁻¹ < 0 := inv_lt_zero'.mpr ((h.1 t).2.1 i)
    simp [hpReciprocalSign, abs_of_neg hi]
  | inr i =>
    have hi := inv_pos.mpr ((h.1 t).2.2.2.1 i)
    simp [hpReciprocalSign, abs_of_pos hi]

/-- Two norms and the convergence-in-measure threshold are unchanged
under multiplication by a deterministic scalar of absolute value one. -/
private theorem tendstoInMeasure_mul_signed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℕ → Ω → ℝ} {M : Ω → ℝ} {a : ℝ} (ha : |a| = 1)
    (h : TendstoInMeasure P J atTop M) :
    TendstoInMeasure P (fun n w => a * J n w) atTop (fun w => a * M w) := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  simpa only [← mul_sub, norm_mul, Real.norm_eq_abs a, ha, one_mul] using h ε hε

private theorem stoppedDiagonalCovariance_signed {Ω I : Type*} [DecidableEq I]
    (s : I → ℝ) (σ : I → Draft.Time → Ω → ℝ) (τ : Ω → Draft.Time)
    (i j : I) (t : Draft.Time) (w : Ω) :
    ISDE.stoppedDiagonalCovariance (fun i r w => s i * σ i r w) τ i j t w =
      (s i * s j) * ISDE.stoppedDiagonalCovariance σ τ i j t w := by
  by_cases hij : i = j
  · simp only [ISDE.stoppedDiagonalCovariance, ite_eq_left hij]
    have he (r : ℝ) : (s i * σ i r.toNNReal w) * (s j * σ j r.toNNReal w) =
        (s i * s j) * (σ i r.toNNReal w * σ j r.toNNReal w) := by ring
    simp_rw [he, intervalIntegral.integral_const_mul]
  · simp [ISDE.stoppedDiagonalCovariance, hij]

/-- A bounded continuous stopped martingale with signed diagonal
diffusion admits the pinned stopped reciprocal-driver construction.
The same driver recovers the original signed martingale, with both
dyadic sums in the original sign convention. -/
theorem exists_signedStoppedReciprocalDriverPaths
    {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F₀ : Filtration Draft.Time (inferInstance : MeasurableSpace Ω))
    (M σ : I → Draft.Time → Ω → ℝ) (s : I → ℝ) (hs : ∀ i, |s i| = 1)
    (τ : Ω → Draft.Time)
    (hτ : IsStoppingTime (relativeFiltration P F₀) (fun w => (τ w : WithTop Draft.Time)))
    (C ε T : Draft.Time) (hε : 0 < ε) (hτT : ∀ w, τ w ≤ T)
    (hM : ∀ i, Martingale (M i) (relativeFiltration P F₀) P)
    (hM₂ : ∀ i t, MemLp (M i t) 2 P)
    (hM₀ : ∀ i, M i 0 =ᵐ[P] 0)
    (hMstop : ∀ i, ∀ᵐ w ∂P, ∀ t, M i (min t (τ w)) w = M i t w)
    (hMc : ∀ i, ∀ᵐ w ∂P, Continuous (fun t => M i t w))
    (hσ : ∀ i, StronglyAdapted (relativeFiltration P F₀) (σ i))
    (hσc : ∀ i, ∀ᵐ w ∂P, Continuous (fun t => σ i t w))
    (hσb : ∀ i, ∀ᵐ w ∂P, ∀ t, (ε : ℝ) ≤ s i * σ i t w ∧ ‖σ i t w‖ ≤ (C : ℝ))
    (hComp : ∀ i j, Martingale (fun t w => M i t w * M j t w -
      ISDE.stoppedDiagonalCovariance σ τ i j t w) (relativeFiltration P F₀) P) :
    Nonempty (ISDE.StoppedReciprocalDriverPaths P (relativeFiltration P F₀) M σ τ) := by
  let N (i : I) (t : Draft.Time) (w : Ω) := s i * M i t w
  let ρ (i : I) (t : Draft.Time) (w : Ω) := s i * σ i t w
  have hs₀ (i : I) : s i ≠ 0 := by
    intro h
    simpa only [h, abs_zero, zero_ne_one] using hs i
  have hs₂ (i : I) : s i * s i = 1 := by
    rw [← abs_mul_abs_self, hs, one_mul]
  have hN (i : I) : Martingale (N i) (relativeFiltration P F₀) P := by
    rw [show N i = s i • M i from rfl]
    exact (hM i).smul (s i)
  have hN₂ (i : I) (t : Draft.Time) : MemLp (N i t) 2 P := by
    rw [show N i t = s i • M i t from rfl]
    exact (hM₂ i t).const_smul (s i)
  have hN₀ (i : I) : N i 0 =ᵐ[P] 0 := (hM₀ i).mono fun w hw => by
    change s i * M i 0 w = 0
    rw [show M i 0 w = 0 from hw, mul_zero]
  have hNstop (i : I) : ∀ᵐ w ∂P, ∀ t, N i (min t (τ w)) w = N i t w :=
    (hMstop i).mono fun _ hw t => congrArg (s i * ·) (hw t)
  have hNc (i : I) : ∀ᵐ w ∂P, Continuous (fun t => N i t w) :=
    (hMc i).mono fun _ hw => hw.const_mul (s i)
  have hρ (i : I) : StronglyAdapted (relativeFiltration P F₀) (ρ i) :=
    fun t => (hσ i t).const_mul (s i)
  have hρc (i : I) : ∀ᵐ w ∂P, Continuous (fun t => ρ i t w) :=
    (hσc i).mono fun _ hw => hw.const_mul (s i)
  have hρb (i : I) : ∀ᵐ w ∂P, ∀ t, (ε : ℝ) ≤ ρ i t w ∧ ‖ρ i t w‖ ≤ (C : ℝ) := by
    filter_upwards [hσb i] with w hw t
    refine ⟨(hw t).1, ?_⟩
    simpa only [ρ, norm_mul, Real.norm_eq_abs (s i), hs, one_mul] using (hw t).2
  have hCompρ (i j : I) : Martingale (fun t w => N i t w * N j t w -
      ISDE.stoppedDiagonalCovariance ρ τ i j t w) (relativeFiltration P F₀) P := by
    have he : (fun t w => N i t w * N j t w - ISDE.stoppedDiagonalCovariance ρ τ i j t w) =
        (s i * s j) • (fun t w => M i t w * M j t w -
          ISDE.stoppedDiagonalCovariance σ τ i j t w) := by
      funext t w
      change (s i * M i t w) * (s j * M j t w) -
        ISDE.stoppedDiagonalCovariance (fun i r w => s i * σ i r w) τ i j t w =
        (s i * s j) * (M i t w * M j t w - ISDE.stoppedDiagonalCovariance σ τ i j t w)
      rw [stoppedDiagonalCovariance_signed]
      ring
    rw [he]
    exact (hComp i j).smul (s i * s j)
  obtain ⟨D⟩ := ISDE.exists_stoppedReciprocalDriverPaths P F₀ N ρ τ hτ C ε T hε hτT
    hN hN₂ hN₀ hNstop hNc hρ hρc hρb hCompρ
  refine ⟨⟨D.B, D.measurable_paths, D.martingale, D.zero, D.stopped, ?_, ?_, D.martingale_products⟩⟩
  · intro i t
    apply TendstoInMeasure.congr _ EventuallyEq.rfl (D.reciprocal i t)
    intro n
    apply ae_of_all
    intro w
    unfold ISDE.itoSum
    apply Finset.sum_congr rfl
    intro j _
    let r₀ := Draft.grid t n j
    let r₁ := Draft.grid t n (j + 1)
    change (s i * σ i r₀ w)⁻¹ * (s i * M i r₁ w - s i * M i r₀ w) =
      (σ i r₀ w)⁻¹ * (M i r₁ w - M i r₀ w)
    rw [mul_inv_rev, ← mul_sub]
    calc
      _ = (σ i r₀ w)⁻¹ * ((s i)⁻¹ * s i) * (M i r₁ w - M i r₀ w) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (hs₀ i), mul_one]
  · intro i t
    have h := tendstoInMeasure_mul_signed (hs i) (D.recover i t)
    refine TendstoInMeasure.congr (fun n => ae_of_all _ fun w => ?_)
      (ae_of_all _ fun w => ?_) h
    · change s i * ISDE.itoSum (fun r => s i * σ i r w) (D.B i w) t n =
        ISDE.itoSum (fun r => σ i r w) (D.B i w) t n
      unfold ISDE.itoSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, ← mul_assoc, hs₂ i, one_mul]
    · change s i * (s i * M i t w) = M i t w
      rw [← mul_assoc, hs₂ i, one_mul]

/-- A signed reciprocal-zero observation window with its diagonal
compensator supplies the stopped drivers for the precise coefficient
(sqrt{2},y_i) in Proposition 1.8. -/
theorem exists_hpStoppedReciprocalDriverPaths
    {Ω : Type*} [MeasurableSpace Ω] {I : Type*} [DecidableEq I]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F₀ : Filtration Draft.Time (inferInstance : MeasurableSpace Ω))
    (index : I → Draft.ZeroIndex) (M y : I → Draft.Time → Ω → ℝ)
    (τ : Ω → Draft.Time)
    (hτ : IsStoppingTime (relativeFiltration P F₀) (fun w => (τ w : WithTop Draft.Time)))
    (C ε T : Draft.Time) (hε : 0 < ε) (hτT : ∀ w, τ w ≤ T)
    (hM : ∀ i, Martingale (M i) (relativeFiltration P F₀) P)
    (hM₂ : ∀ i t, MemLp (M i t) 2 P)
    (hM₀ : ∀ i, M i 0 =ᵐ[P] 0)
    (hMstop : ∀ i, ∀ᵐ w ∂P, ∀ t, M i (min t (τ w)) w = M i t w)
    (hMc : ∀ i, ∀ᵐ w ∂P, Continuous (fun t => M i t w))
    (hy : ∀ i, StronglyAdapted (relativeFiltration P F₀) (y i))
    (hyc : ∀ i, ∀ᵐ w ∂P, Continuous (fun t => y i t w))
    (hyb : ∀ i, ∀ᵐ w ∂P, ∀ t,
      (ε : ℝ) ≤ hpReciprocalSign (index i) * (Real.sqrt 2 * y i t w) ∧
      ‖Real.sqrt 2 * y i t w‖ ≤ (C : ℝ))
    (hComp : ∀ i j, Martingale (fun t w => M i t w * M j t w -
      ISDE.stoppedDiagonalCovariance (fun i r w => Real.sqrt 2 * y i r w) τ i j t w)
      (relativeFiltration P F₀) P) :
    Nonempty (ISDE.StoppedReciprocalDriverPaths P (relativeFiltration P F₀)
      M (fun i t w => Real.sqrt 2 * y i t w) τ) :=
  exists_signedStoppedReciprocalDriverPaths P F₀ M (fun i t w => Real.sqrt 2 * y i t w)
    (fun i => hpReciprocalSign (index i)) (fun i => hpReciprocalSign_abs (index i))
    τ hτ C ε T hε hτT hM hM₂ hM₀ hMstop hMc
    (fun i t => (hy i t).const_mul _) (fun i => (hyc i).mono fun _ hw => hw.const_mul _)
    hyb hComp

/-- The checked forward recovery is precisely the receiving Itô sum
for the signed coefficient and its stopped driver. -/
theorem stoppedReciprocalDriverPaths_draft_forward
    {Ω : Type} {I : Type*} [MeasurableSpace Ω] [DecidableEq I] {P : Measure Ω}
    {F : Filtration Draft.Time (inferInstance : MeasurableSpace Ω)}
    {M σ : I → Draft.Time → Ω → ℝ} {τ : Ω → Draft.Time}
    (D : ISDE.StoppedReciprocalDriverPaths P F M σ τ) (i : I) (t : Draft.Time) :
    TendstoInMeasure P (fun n => Draft.itoSum (σ i) (fun r w => D.B i w r) t n) atTop (M i t) :=
  D.recover i t

/-- The inverse-integrand limit in the receiving dyadic notation
provides compatibility of different stopped windows. -/
theorem stoppedReciprocalDriverPaths_draft_reciprocal
    {Ω : Type} {I : Type*} [MeasurableSpace Ω] [DecidableEq I] {P : Measure Ω}
    {F : Filtration Draft.Time (inferInstance : MeasurableSpace Ω)}
    {M σ : I → Draft.Time → Ω → ℝ} {τ : Ω → Draft.Time}
    (D : ISDE.StoppedReciprocalDriverPaths P F M σ τ) (i : I) (t : Draft.Time) :
    TendstoInMeasure P (fun n => Draft.itoSum (fun r w => (σ i r w)⁻¹) (M i) t n) atTop
      (fun w => D.B i w t) :=
  D.reciprocal i t

end GLNSpde
