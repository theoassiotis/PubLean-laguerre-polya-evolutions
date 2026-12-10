import GLNSpde.Entire.HuaPickrellZeroModel
import GLNSpde.Entire.HuaPickrellMovingContourClocksTelescope
import GLNSpde.Stochastic.ContinuousMartingaleCoordinateReciprocal

/-! Recover the reciprocal local martingale tests from continuous zero
models, with a common compact chart for a finite family of marks. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GLNSpde
open Draft

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time (inferInstance : MeasurableSpace Ω)}

/-- Continuous nonzero coordinates with square-diagonal rate `c` pass
their local tests to the reciprocals. The common stopping clocks exhaust
all times where the finite family stays away from zero. -/
theorem local_reciprocalTests_of_continuousZeroModels
    (c : ℝ≥0) (X : Process Ω (ι → ℝ)) (d e : ι → Process Ω ℝ)
    (hXa : StronglyAdapted F X) (hXc : ∀ p, Continuous (fun t => X t p))
    (hda : ∀ i, StronglyAdapted F (d i)) (hdc : ∀ i p, Continuous (fun t => d i t p))
    (hNonzero : ∀ᵐ p ∂P, ∀ t i, X t p i ≠ 0)
    (hDrift : ∀ᵐ p ∂P, ∀ t i,
      -((X t p i)^2)⁻¹ * d i t p + (c : ℝ) * (X t p i)⁻¹ = e i t p)
    (hM : ∀ i, isLocalMartingale P F (hpZeroContinuousNoise X d i))
    (hC : ∀ i j, isLocalMartingale P F (fun t p =>
      hpZeroContinuousNoise X d i t p * hpZeroContinuousNoise X d j t p -
        diagonalSquareBracket c X i j t p))
    (Y : ι → Ω → Path ℝ) (B : ι → ι → Process Ω ℝ)
    (hYa : ∀ i, StronglyAdapted F (fun t p => Y i p t))
    (hBa : ∀ i j, StronglyAdapted F (B i j)) (hBc : ∀ i j p, Continuous (fun t => B i j t p))
    (hY : ∀ᵐ p ∂P, ∀ i t, Y i p t = (X t p i)⁻¹ - (X 0 p i)⁻¹ -
      timeIntegral (fun r => e i r p) t)
    (hB : ∀ᵐ p ∂P, ∀ i j t, B i j t p = timeIntegral
      (fun r => if i = j then (c : ℝ) * ((X r p i)⁻¹)^2 else 0) t) :
    (∀ i, isLocalMartingale P F (fun t p => Y i p t)) ∧
    ∀ i j, isLocalMartingale P F (fun t p => Y i p t * Y j p t - B i j t p) := by
  let R := hpZeroModelSize
  let δ (n : ℕ) := ((R n : ℝ)⁻¹)
  let τ (n : ℕ) := hpZeroModelClock X d (δ n) (R n) n
  let U (n : ℕ) := hpZeroModelObservation X d (δ n) (R n) n
  have hτ (n : ℕ) : IsStoppingTime F (fun p => (τ n p : WithTop Time)) :=
    isStoppingTime_hpZeroModelClock hXa hXc hda hdc _ _ _
  have hInf : ∀ᵐ p ∂P, Tendsto (fun n => τ n p) atTop atTop :=
    hNonzero.mono fun p hp => tendsto_hpZeroModelClock_atTop hXc hdc p hp
  have hInvert (n : ℕ) : ∃ (J : ι → Process Ω ℝ) (A : ι → ι → Process Ω ℝ),
      (∀ i, Martingale (J i) F P) ∧
      (∀ i j, Martingale (fun t p => J i t p * J j t p - A i j t p) F P) ∧
      ∀ᵐ p ∂P, (∀ i t, J i t p = Y i p (min t (τ n p))) ∧
        ∀ i j t, A i j t p = B i j (min t (τ n p)) p := by
    obtain ⟨D, hUa, hUc, hDa, hRange, hD, hCov⟩ :=
      exists_boundedZeroModel_of_diagonalSquareRate c hXa hXc hda hdc hM hC (δ n)
        (inv_le_one_of_one_le₀ (hpZeroModelSize_one_le n)) (R n) (hpZeroModelSize_one_le n) n
    let χ := hpZeroModelMask (τ n)
    have hUeq (p : Ω) (r : ℝ) (hχ : χ r p ≠ 0) : U n r.toNNReal p = X r.toNNReal p :=
      hpZeroModelObservation_eq_of_mask_ne_zero X d (δ n) (R n) n p r hχ
    have hDrift' : ∀ᵐ p ∂P, ∀ r : ℝ, 0 ≤ r → χ r p ≠ 0 → ∀ i,
        -((U n r.toNNReal p i)^2)⁻¹ * d i r.toNNReal p +
          (c : ℝ) * (U n r.toNNReal p i)⁻¹ = e i r.toNNReal p := by
      filter_upwards [hDrift] with p hp r _ hr i
      rw [hUeq p r hr]
      exact hp _ i
    obtain ⟨J,A,hJ,hA,hExact⟩ := exists_coordinateReciprocalItoTests_of_diagonalSquareRate c
      D hUa hUc hDa χ (fun i r p => d i r.toNNReal p) (fun i r p => e i r.toNNReal p)
      (δ n) (R n) (hpZeroModelSize_inv_pos n) (ae_of_all _ hRange)
      (ae_of_all _ fun p r _ i => hD p r i)
      (ae_of_all _ fun p r _ i j => hCov p r i j) hDrift'
    refine ⟨J, A, hJ, hA, ?_⟩
    filter_upwards [hExact, hY, hB] with p he hy hb
    constructor
    · intro i t
      rw [he.1 i t, hy i (min t (τ n p))]
      change (U n t p i)⁻¹ - (U n 0 p i)⁻¹ -
        (∫ q in (0 : ℝ)..(t : ℝ), hpZeroModelMask (τ n) q p * e i q.toNNReal p) = _
      rw [hpZeroModelMask_integral]
      by_cases h0 : τ n p = 0
      · have hU0 : U n t p = U n 0 p := by
          have h : hpZeroModelClock X d (δ n) (R n) n p = 0 := h0
          simp [U, hpZeroModelObservation, h]
        simp [hU0, h0, timeIntegral]
      · have hV (a : Time) : U n a p = X (min a (τ n p)) p :=
          hpZeroModelObservation_eq_on_start (X := X) (d := d) (δ n) (R n) n p a h0
        rw [hV t, hV 0, min_eq_left (show (0 : Time) ≤ τ n p from zero_le)]
        rfl
    · intro i j t
      rw [he.2 i j t, hb i j (min t (τ n p))]
      change (∫ q in (0 : ℝ)..(t : ℝ), χ q p *
        (if i = j then (c : ℝ) * ((U n q.toNNReal p i)⁻¹)^2 else 0)) = _
      have hc (q : ℝ) : χ q p * (if i = j then (c : ℝ) * ((U n q.toNNReal p i)⁻¹)^2 else 0) =
          hpZeroModelMask (τ n) q p * (if i = j then (c : ℝ) * ((X q.toNNReal p i)⁻¹)^2 else 0) := by
        change χ q p * _ = χ q p * _
        by_cases h : χ q p = 0
        · simp [h]
        · rw [hUeq p q h]
      simp_rw [hc]
      exact hpZeroModelMask_integral (τ n) _ t p
  choose J A hJ hA hExact using hInvert
  constructor
  · intro i
    apply isLocalMartingale_of_continuous_stopped_exhaustion (fun t p => Y i p t)
      (fun p => (Y i p).continuous) τ hτ hInf
    intro n
    apply (hJ n i).congr ((hYa i).stoppedProcess (fun p => (Y i p).continuous) (hτ n))
    intro t
    filter_upwards [hExact n] with p hp
    rw [ISDE.stoppedProcess_coeTime_apply]
    exact hp.1 i t
  · intro i j
    let Z (t : Time) (p : Ω) := Y i p t * Y j p t - B i j t p
    have hZc (p : Ω) : Continuous (fun t => Z t p) :=
      (((Y i p).continuous).mul (Y j p).continuous).sub (hBc i j p)
    have hZ : StronglyAdapted F Z := ((hYa i).mul (hYa j)).sub (hBa i j)
    apply isLocalMartingale_of_continuous_stopped_exhaustion Z hZc τ hτ hInf
    intro n
    apply (hA n i j).congr (hZ.stoppedProcess hZc (hτ n))
    intro t
    filter_upwards [hExact n] with p hp
    rw [ISDE.stoppedProcess_coeTime_apply]
    simp only [Z, hp.1 i t, hp.1 j t, hp.2 i j t]

end GLNSpde
