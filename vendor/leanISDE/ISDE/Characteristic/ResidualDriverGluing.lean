import ISDE.Characteristic.WeakSolutionFromResidualDrivers
import ISDE.Probability.StoppedReciprocalDriverPaths
import ISDE.Probability.ContinuousMartingaleLocalizationLimit
import ISDE.Probability.LevyStoppedBracketLimit

/-! Glue normalized inverse-integral windows on the same enhanced path
law, allowing a localization to be zero on part of the initial law. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open MatrixBougerol.RelativeNullAugmentation

private theorem ae_reciprocalDrivers_agree
    {μ : Measure (Path OmegaPlus)} {J : ℕ → Path OmegaPlus → Path ℝ}
    {k l : ℕ} (τ τ' : Path OmegaPlus → Time)
    (σ : Fin (k+1) → Time → Path OmegaPlus → ℝ)
    (σ' : Fin (l+1) → Time → Path OmegaPlus → ℝ)
    (U : StoppedReciprocalDriverPaths μ (augmentedPathFiltration μ)
      (fun i t p => J i.val p (min t (τ p))) σ τ)
    (V : StoppedReciprocalDriverPaths μ (augmentedPathFiltration μ)
      (fun j t p => J j.val p (min t (τ' p))) σ' τ')
    (i : Fin (k+1)) (j : Fin (l+1)) (hij : i.val = j.val)
    (hσ : ∀ᵐ p ∂μ, 0 < τ p → ∀ t ≤ τ p, σ i t p = (particles (p t)).val i.val)
    (hσ' : ∀ᵐ p ∂μ, 0 < τ' p → ∀ t ≤ τ' p, σ' j t p = (particles (p t)).val j.val) :
    ∀ᵐ p ∂μ, ∀ t ≤ min (τ p) (τ' p), U.B i p t = V.B j p t := by
  apply ae_eq_on_stopped_prefix_of_fixed_time (fun t p => U.B i p t) (fun t p => V.B j p t)
    (fun p => min (τ p) (τ' p)) (Eventually.of_forall fun p => (U.B i p).continuous)
    (Eventually.of_forall fun p => (V.B j p).continuous)
  intro t
  rcases eq_zero_or_pos t with rfl | ht
  · filter_upwards [U.zero i,V.zero j] with p hp hq _
    exact hp.trans hq.symm
  · apply ae_eq_on_of_tendstoInMeasure _ _ _ _ {p | t ≤ min (τ p) (τ' p)}
      (U.reciprocal i t) (V.reciprocal j t)
    intro d
    filter_upwards [hσ,hσ'] with p hp hq hpt
    have h₁ : t ≤ τ p := hpt.trans (min_le_left _ _)
    have h₂ : t ≤ τ' p := hpt.trans (min_le_right _ _)
    apply itoSum_eq_on_prefix
    · intro r hr
      change (σ i r p)⁻¹ = (σ' j r p)⁻¹
      rw [hp (ht.trans_le h₁) r (hr.2.trans h₁), hq (ht.trans_le h₂) r (hr.2.trans h₂), hij]
    · intro r hr
      change J i.val p (min r (τ p)) = J j.val p (min r (τ' p))
      rw [min_eq_left (hr.2.trans h₁),min_eq_left (hr.2.trans h₂),hij]

/-- The exact stochastic reconstruction depends only on normalized
windows with the actual particle coefficient before each positive clock. -/
theorem hasResidualBrownianRepresentation_of_inverseWindows
    {η : ℝ} (μ : ProbabilityMeasure (Path OmegaPlus))
    (J : ℕ → Path OmegaPlus → Path ℝ)
    (hJe : ∀ᵐ p ∂μ.toMeasure, ∀ i t, J i p t = enhancedParticleResidual η i t p)
    (τ : ℕ → ℕ → Path OmegaPlus → Time)
    (hτ : ∀ k m, IsStoppingTime (augmentedPathFiltration μ.toMeasure)
      (fun p => (τ k m p : WithTop Time)))
    (hMono : ∀ k p, Monotone (fun m => τ k m p))
    (hEx : ∀ k, ∀ᵐ p ∂μ.toMeasure, Tendsto (fun m => τ k m p) atTop atTop)
    (σ : (k m : ℕ) → Fin (k+1) → Time → Path OmegaPlus → ℝ)
    (hσ : ∀ᵐ p ∂μ.toMeasure, ∀ k m (i : Fin (k+1)),
      0 < τ k m p → ∀ t ≤ τ k m p, σ k m i t p = (particles (p t)).val i.val)
    (D : ∀ k m, StoppedReciprocalDriverPaths μ.toMeasure (augmentedPathFiltration μ.toMeasure)
      (fun i t p => J i.val p (min t (τ k m p))) (σ k m) (τ k m)) :
    HasResidualBrownianRepresentation η μ := by
  let P := μ.toMeasure
  let ℱ := augmentedPathFiltration P
  let B (k m : ℕ) := (D k m).B
  have hBa (k m : ℕ) (i : Fin (k+1)) :
      StronglyAdapted ℱ (fun t p => B k m i p t) := ((D k m).martingale i).stronglyAdapted
  have hOne (k m l n : ℕ) (i : Fin (k+1)) (j : Fin (l+1)) :
      ∀ᵐ p ∂P, i.val = j.val → ∀ t ≤ min (τ k m p) (τ l n p),
        B k m i p t = B l n j p t := by
    by_cases he : i.val = j.val
    · exact (ae_reciprocalDrivers_agree (τ k m) (τ l n) (σ k m) (σ l n) (D k m)
        (D l n) i j he (hσ.mono fun _ hp => hp k m i) (hσ.mono fun _ hp => hp l n j)).mono
          fun _ hp _ => hp
    · exact Eventually.of_forall fun _ h => (he h).elim
  have hCompat : ∀ᵐ p ∂P, ∀ k m l n (i : Fin (k+1)) (j : Fin (l+1)),
      i.val = j.val → ∀ t ≤ min (τ k m p) (τ l n p), B k m i p t = B l n j p t := by
    exact ae_all_iff.mpr fun k => ae_all_iff.mpr fun m => ae_all_iff.mpr fun l =>
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hOne k m l n i j
  obtain ⟨W,_,hWa,hAgree⟩ := exists_gluedStoppedPathFamily ℱ P B τ hBa hEx hCompat
  have hW (i : ℕ) : StronglyAdapted ℱ (fun t p => W i p t) := by
    simpa only [ℱ, relativeFiltration_idempotent] using hWa i
  have hConst : ∀ᵐ p ∂P, ∀ k m (i : Fin (k+1)) t,
      τ k m p ≤ t → B k m i p t = B k m i p (τ k m p) := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun m => ae_all_iff.mpr fun i => ?_
    exact ((D k m).stopped i).mono fun p hp t ht => by
      have he := hp t
      change B k m i p (min t (τ k m p)) = B k m i p t at he
      rw [min_eq_right ht] at he
      exact he.symm
  have hStopped : ∀ᵐ p ∂P, ∀ k m (i : Fin (k+1)) t,
      W i.val p (min t (τ k m p)) = B k m i p t :=
    (ae_stoppedProcess_gluedPath_eq P B τ W hAgree hConst).mono fun p hp k m i t => by
      simpa only [stoppedProcess_coeTime_apply] using hp k m i t
  have hW₀ : ∀ᵐ p ∂P, ∀ i, W i p 0 = 0 := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [hAgree,(D i 0).zero (Fin.last i)] with p hp h0
    exact (hp i 0 (Fin.last i) 0 bot_le).trans h0
  let U (k m : ℕ) (i : Fin (k+1)) (t : Time) (p : Path OmegaPlus) :=
    W i.val p (min t (τ k m p))
  have hUa (k m : ℕ) (i : Fin (k+1)) : StronglyAdapted ℱ (U k m i) := by
    have h := (hW i.val).stoppedProcess (fun p => (W i.val p).continuous) (hτ k m)
    have he : stoppedProcess (fun t p => W i.val p t) (fun p => (τ k m p : WithTop Time)) =
        U k m i := by
      funext t p
      exact stoppedProcess_coeTime_apply _ _ t p
    exact he ▸ h
  have hUM (k m : ℕ) (i : Fin (k+1)) : Martingale (U k m i) ℱ P :=
    ((D k m).martingale i).congr (hUa k m i)
      (fun t => hStopped.mono fun p hp => (hp k m i t).symm)
  have hUV (k m : ℕ) (i j : Fin (k+1)) :
      Martingale (fun t p => U k m i t p * U k m j t p -
        stoppedIdentityCovariance (τ k m) i j t p) ℱ P := by
    apply ((D k m).martingale_products i j).congr
      (((hUa k m i).mul (hUa k m j)).sub
        (stronglyAdapted_stoppedIdentityCovariance ℱ (τ k m) (hτ k m) i j))
    intro t
    filter_upwards [hStopped] with p hp
    change _ = U k m i t p * U k m j t p - _
    rw [show U k m i t p = B k m i p t from hp k m i t,
      show U k m j t p = B k m j p t from hp k m j t]
  have hBrown := brownianDrivers_of_stopped_deterministicBrackets ℱ W hW hW₀ (by
    intro i j
    let k := max i j
    let fi : Fin (k+1) := ⟨i, Nat.lt_succ_of_le (le_max_left _ _)⟩
    let fj : Fin (k+1) := ⟨j, Nat.lt_succ_of_le (le_max_right _ _)⟩
    refine ⟨τ k,hτ k,hMono k,hEx k,fun m => hUM k m fi,fun m => hUM k m fj,?_,?_,?_⟩
    · intro m
      simpa only [U, fi, stoppedIdentityCovariance, ite_true, pow_two, NNReal.coe_min] using hUV k m fi fi
    · intro m
      simpa only [U, fj, stoppedIdentityCovariance, ite_true, pow_two, NNReal.coe_min] using hUV k m fj fj
    · intro m
      have he : fi = fj ↔ i = j := ⟨congrArg Fin.val,fun h => Fin.ext h⟩
      simpa only [U, stoppedIdentityCovariance, he, fi, fj, NNReal.coe_min] using hUV k m fi fj)
  refine ⟨W,hBrown,?_⟩
  intro i t
  let k := i
  let fi : Fin (k+1) := Fin.last i
  let E (m : ℕ) : Set (Path OmegaPlus) := {p | t ≤ τ k m p}
  have hEmeas (m : ℕ) : MeasurableSet (E m) := by
    have he : E m = {p | (t : WithTop Time) ≤ (τ k m p : WithTop Time)} := by
      ext p
      change t ≤ τ k m p ↔ (t : WithTop Time) ≤ (τ k m p : WithTop Time)
      rw [WithTop.coe_le_coe]
    rw [he]
    exact ℱ.le t _ ((hτ k m).measurableSet_ge t)
  have hE : Monotone E := fun _ _ h p hp => hp.trans (hMono k p h)
  have hFull : ∀ᵐ p ∂P, ∃ m, p ∈ E m :=
    (hEx k).mono fun _ he => ((tendsto_atTop.mp he) t).exists
  let I (m n : ℕ) (p : Path OmegaPlus) := itoSum (fun r => σ k m fi r p) (B k m fi p) t n
  let f (m : ℕ) (p : Path OmegaPlus) := J i p (min t (τ k m p))
  apply tendstoInMeasure_of_localized_event_exhaustion _ _ E hEmeas hE hFull I f
    (fun m => (D k m).recover fi t)
  · intro m n
    filter_upwards [hAgree,hσ] with p hp hSig hpt
    have ht : t ≤ τ k m p := hpt
    by_cases h0 : t = 0
    · simp [I,itoSum,h0]
    · have hpos : 0 < τ k m p := (pos_iff_ne_zero.mpr h0).trans_le ht
      apply itoSum_eq_on_prefix
      · intro r hr
        exact hSig k m fi hpos r (hr.2.trans ht)
      · intro r hr
        exact (hp k m fi r (hr.2.trans ht)).symm
  · intro m
    filter_upwards [hJe] with p hp hpt
    have ht : t ≤ τ k m p := hpt
    change J i p (min t (τ k m p)) = enhancedParticleResidual η i t p
    rw [min_eq_left ht,hp]

end ISDE
