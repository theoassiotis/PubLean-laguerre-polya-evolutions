import ISDE.Probability.ContinuousMartingaleInverseRecovery
import ISDE.Probability.GluedStoppedDrivers

/-! A continuous-path realization of the reciprocal-integrand construction
in a relative null augmentation. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open MatrixBougerol.RelativeNullAugmentation

variable {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]

/-- A normalized stopped noise with the exact reciprocal and forward
dyadic integral identities. -/
structure StoppedReciprocalDriverPaths (P : Measure Ω)
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (M σ : I → Time → Ω → ℝ) (τ : Ω → Time) where
  B : I → Ω → Path ℝ
  measurable_paths : ∀ i, Measurable (B i)
  martingale : ∀ i, Martingale (fun t w => B i w t) ℱ P
  zero : ∀ i, (fun w => B i w 0) =ᵐ[P] 0
  stopped : ∀ i, ∀ᵐ w ∂P, ∀ t, B i w (min t (τ w)) = B i w t
  reciprocal : ∀ i t, TendstoInMeasure P
    (fun n w => itoSum (fun r => (σ i r w)⁻¹) (fun r => M i r w) t n) atTop (fun w => B i w t)
  recover : ∀ i t, TendstoInMeasure P
    (fun n w => itoSum (fun r => σ i r w) (B i w) t n) atTop (M i t)
  martingale_products : ∀ i j, Martingale
    (fun t w => B i w t * B j w t - stoppedIdentityCovariance τ i j t w) ℱ P

theorem exists_stoppedReciprocalDriverPaths
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ₀ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (M σ : I → Time → Ω → ℝ) (τ : Ω → Time)
    (hτ : IsStoppingTime (relativeFiltration P ℱ₀) (fun w => (τ w : WithTop Time)))
    (C ε T : Time) (hε : 0 < ε) (hτT : ∀ w, τ w ≤ T)
    (hM : ∀ i, Martingale (M i) (relativeFiltration P ℱ₀) P)
    (hM₂ : ∀ i t, MemLp (M i t) 2 P)
    (hM₀ : ∀ i, M i 0 =ᵐ[P] 0) (hMstop : ∀ i, ∀ᵐ w ∂P, ∀ t, M i (min t (τ w)) w = M i t w)
    (hMc : ∀ i, ∀ᵐ w ∂P, Continuous (fun t => M i t w))
    (hσ : ∀ i, StronglyAdapted (relativeFiltration P ℱ₀) (σ i))
    (hσc : ∀ i, ∀ᵐ w ∂P, Continuous (fun t => σ i t w))
    (hσb : ∀ i, ∀ᵐ w ∂P, ∀ t, (ε : ℝ) ≤ σ i t w ∧ ‖σ i t w‖ ≤ (C : ℝ))
    (hComp : ∀ i j, Martingale (fun t w => M i t w * M j t w - stoppedDiagonalCovariance σ τ i j t w)
      (relativeFiltration P ℱ₀) P) :
    Nonempty (StoppedReciprocalDriverPaths P (relativeFiltration P ℱ₀) M σ τ) := by
  let ℱ := relativeFiltration P ℱ₀
  obtain ⟨A,hA,hProd⟩ := exists_stoppedInverseMartingaleDrivers_exact_itoSums ℱ M σ τ
    hτ C ε T hε hτT hM hM₂ hM₀ hMstop hMc hσ hσc hσb hComp
  choose B hB hEq using fun i => Finite.exists_continuousPath_version (P := P) 0 (A i)
    (fun t => (((hA i).1.stronglyAdapted t).mono (ℱ.le t)).measurable) (hA i).2.1
  have hBa (i : I) : StronglyAdapted ℱ (fun t p => B i p t) := by
    have h := stronglyAdapted_of_measurable_modifications P ℱ (fun t p => B i p t)
      (fun t => (ContinuousMap.measurable_eval t).comp (hB i))
      (fun t => ⟨A i t, (hA i).1.stronglyAdapted t, (hEq i).mono fun _ hp => hp t⟩)
    simpa only [ℱ, relativeFiltration_idempotent] using h
  refine ⟨⟨B,hB,fun i => (hA i).1.congr (hBa i) (fun t => (hEq i).mono fun _ hp => (hp t).symm),
    ?_,?_,?_,?_,?_⟩⟩
  · intro i
    filter_upwards [hEq i,(hA i).2.2.1] with p he hz
    exact (he 0).trans hz
  · intro i
    filter_upwards [hEq i,(hA i).2.2.2.1] with p he hs t
    rw [he,he,hs]
  · intro i t
    exact TendstoInMeasure.congr (fun _ => EventuallyEq.rfl)
      ((hEq i).mono fun _ hp => (hp t).symm) ((hA i).2.2.2.2 t).2.1
  · intro i t
    apply TendstoInMeasure.congr _ EventuallyEq.rfl ((hA i).2.2.2.2 t).2.2
    intro n
    filter_upwards [hEq i] with p hp
    rw [show (fun r => A i r p) = (B i p : Time → ℝ) from funext fun r => (hp r).symm]
  · intro i j
    exact (hProd i j).congr (((hBa i).mul (hBa j)).sub
      (stronglyAdapted_stoppedIdentityCovariance ℱ τ hτ i j))
      (fun t => by filter_upwards [hEq i,hEq j] with p hi hj; rw [hi t,hj t])

end ISDE
