import GLNSpde.Entire.HuaPickrellSPDEJetCauchy
import GLNSpde.Entire.HuaPickrellRealBracket
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Canonical entire noise and its bracket, with stopped field measurability
in the original entire-path filtration. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

namespace GLNSpde
open Draft

abbrev HPJetPath := Path (LP (1/2))
abbrev HPJetIndex := Bool × Bool × Bool

def hpJetSite (z w : ℂ) (i : Bool) : ℂ := if i then w else z

/-- False is evaluation, true is first spectral differentiation. -/
def hpSpectralJet (d : Bool) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if d then deriv f z else f z

def hpSpectralDoubleJet (d e : Bool) (B : ℂ → ℂ → ℂ) (z w : ℂ) : ℂ :=
  hpSpectralJet d (fun u => hpSpectralJet e (B u) w) z

theorem hpSpectralJet_conj (d : Bool) {f : ℂ → ℂ}
    (hf : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    hpSpectralJet d f (conj z) = conj (hpSpectralJet d f z) := by
  cases d
  · exact hf z
  · have he : (conj ∘ f ∘ conj) = f := by
      funext q
      simp only [Function.comp_apply, hf, Complex.conj_conj]
    have h := congrFun (deriv_conj_conj (f := f)) (conj z)
    rw [he] at h
    simpa only [hpSpectralJet, ite_true, Function.comp_apply, Complex.conj_conj] using h

def hpJetKernel (f : LP (1/2)) (z w : ℂ) : ℂ :=
  2 * covariationDensity f.1.1 z w

theorem continuous_hpJetKernel :
    Continuous (fun q : LP (1/2) × ℂ × ℂ => hpJetKernel q.1 q.2.1 q.2.2) :=
  continuous_const.mul (continuous_covariationDensity_entire.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

def hpJetBracketPrimitive (t : Time) (p : HPJetPath) (z w : ℂ) : ℂ :=
  timeIntegral (fun u => hpJetKernel (p u) z w) t

theorem continuous_hpJetBracketPrimitive :
    Continuous (fun q : HPJetPath × Time × ℂ × ℂ =>
      hpJetBracketPrimitive q.2.1 q.1 q.2.2.1 q.2.2.2) := by
  unfold hpJetBracketPrimitive timeIntegral
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  · exact continuous_hpJetKernel.comp ((continuous_eval.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_real_toNNReal.comp continuous_snd))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  · exact NNReal.continuous_coe.comp (continuous_fst.comp continuous_snd)

def hpJetBracketAt (t : Time) (p : HPJetPath) : C(ℂ × ℂ, ℂ) :=
  ⟨fun q => hpJetBracketPrimitive t p q.1 q.2,
    continuous_hpJetBracketPrimitive.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))⟩

theorem continuous_hpJetBracketAt_path (p : HPJetPath) :
    Continuous (fun t => hpJetBracketAt t p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_hpJetBracketPrimitive.comp (continuous_const.prodMk continuous_id)

theorem stronglyAdapted_hpJetBracketAt : StronglyAdapted pathFiltration hpJetBracketAt := by
  intro t
  let : MeasurableSpace HPJetPath := pathFiltration t
  apply Measurable.stronglyMeasurable
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  exact pathFiltration_measurable_timeIntegral
    (continuous_hpJetKernel.comp (continuous_id.prodMk continuous_const)) t

theorem stronglyAdapted_hpResidualEntire (s : ℂ) :
    StronglyAdapted pathFiltration (fun t (p : HPJetPath) => hpResidualPath s p t) := by
  intro t
  let : MeasurableSpace HPJetPath := pathFiltration t
  apply Measurable.stronglyMeasurable
  exact (ContinuousMap.measurable_iff_eval.mpr (fun z => measurable_hpResidual_eval s z t)).subtype_mk

theorem stoppedProcess_hpJet_coe {Ω E : Type} (Y : Time → Ω → E) (τ : Ω → Time) :
    stoppedProcess Y (fun p => (τ p : WithTop Time)) =
      fun t p => Y (min t (τ p)) p := by
  funext t p
  simp only [stoppedProcess, ← WithTop.coe_min,
    WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

def hpStoppedSpectralResidual (s : ℂ) (τ : HPJetPath → Time) (t : Time)
    (p : HPJetPath) (z : ℂ) : ℂ :=
  (hpResidualPath s p (min t (τ p))).1 z

def hpStoppedSpectralBracket (τ : HPJetPath → Time) (t : Time)
    (p : HPJetPath) (z w : ℂ) : ℂ :=
  hpJetBracketPrimitive (min t (τ p)) p z w

def hpStoppedJetResidual (s : ℂ) (τ : HPJetPath → Time) (d : Bool) (t : Time)
    (p : HPJetPath) (z : ℂ) : ℂ :=
  hpSpectralJet d (hpStoppedSpectralResidual s τ t p) z

def hpStoppedJetComplexCompensator (τ : HPJetPath → Time) (d e : Bool) (t : Time)
    (p : HPJetPath) (z w : ℂ) : ℂ :=
  hpSpectralDoubleJet d e (hpStoppedSpectralBracket τ t p) z w

theorem hpStoppedJetResidual_conj (s : ℂ) (τ : HPJetPath → Time) (d : Bool)
    (t : Time) (p : HPJetPath) (z : ℂ) :
    hpStoppedJetResidual s τ d t p (conj z) = conj (hpStoppedJetResidual s τ d t p z) :=
  hpSpectralJet_conj d (hpResidualPath_eval_conj s p (min t (τ p))) z

theorem measurable_hpStoppedSpectralResidual (s : ℂ) (τ : HPJetPath → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time))) (t : Time) :
    @Measurable (HPJetPath × ℂ) ℂ ((pathFiltration t).prod inferInstance) inferInstance
      (fun q => hpStoppedSpectralResidual s τ t q.1 q.2) := by
  have h := (stronglyAdapted_hpResidualEntire s).stoppedProcess
    (fun p => (hpResidualPath s p).continuous) hτ
  rw [stoppedProcess_hpJet_coe] at h
  let : MeasurableSpace HPJetPath := pathFiltration t
  exact continuous_entire_eval.measurable.comp (((h t).measurable.comp measurable_fst).prodMk measurable_snd)

theorem measurable_hpStoppedSpectralBracket (τ : HPJetPath → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time))) (t : Time) :
    @Measurable (HPJetPath × (ℂ × ℂ)) ℂ ((pathFiltration t).prod inferInstance) inferInstance
      (fun q => hpStoppedSpectralBracket τ t q.1 q.2.1 q.2.2) := by
  have h := stronglyAdapted_hpJetBracketAt.stoppedProcess continuous_hpJetBracketAt_path hτ
  rw [stoppedProcess_hpJet_coe] at h
  let : MeasurableSpace HPJetPath := pathFiltration t
  exact continuous_eval.measurable.comp (((h t).measurable.comp measurable_fst).prodMk measurable_snd)

def hpJetStateVector (z w : ℂ) (f : LP (1/2)) (i : HPJetIndex) : ℝ :=
  complexProjection i.2.2 (hpSpectralJet i.2.1 f.1.1 (hpJetSite z w i.1))

theorem continuous_hpJetStateVector (z w : ℂ) : Continuous (hpJetStateVector z w) := by
  apply continuous_pi
  intro i
  apply (complexProjection i.2.2).continuous.comp
  cases hi : i.2.1
  · exact continuous_entire_eval.comp (continuous_subtype_val.prodMk continuous_const)
  · exact continuous_entire_eval.comp
      ((continuous_entireDeriv.comp continuous_subtype_val).prodMk continuous_const)

def hpStoppedJetProcess (z w : ℂ) (τ : HPJetPath → Time) (t : Time)
    (p : HPJetPath) (i : HPJetIndex) : ℝ :=
  hpJetStateVector z w (p (min t (τ p))) i

theorem stronglyAdapted_hpStoppedJetProcess (z w : ℂ) (τ : HPJetPath → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time))) :
    StronglyAdapted pathFiltration (hpStoppedJetProcess z w τ) := by
  have h : StronglyAdapted pathFiltration (fun t (p : HPJetPath) => p t) :=
    fun t => (pathFiltration_measurable_eval t t le_rfl).stronglyMeasurable
  have hStop := h.stoppedProcess (fun p => p.continuous) hτ
  rw [stoppedProcess_hpJet_coe] at hStop
  intro t
  exact (continuous_hpJetStateVector z w).comp_stronglyMeasurable (hStop t)

theorem continuous_hpStoppedJetProcess_path (z w : ℂ) (τ : HPJetPath → Time)
    (p : HPJetPath) : Continuous (fun t => hpStoppedJetProcess z w τ t p) :=
  (continuous_hpJetStateVector z w).comp (p.continuous.comp (continuous_id.min continuous_const))

def hpSpectralJetDrift (s z w : ℂ) (i : HPJetIndex) (f : LP (1/2)) : ℝ :=
  complexProjection i.2.2 (hpSpectralJet i.2.1 (hpDrift s f.1.1) (hpJetSite z w i.1))

def hpSpectralJetRealCovariance (z w : ℂ) (i j : HPJetIndex) (f : LP (1/2)) : ℝ :=
  hpJetRealBracket i.2.2 j.2.2
    (hpSpectralDoubleJet i.2.1 j.2.1 (hpJetKernel f) (hpJetSite z w i.1) (hpJetSite z w j.1),
      hpSpectralDoubleJet i.2.1 j.2.1 (hpJetKernel f) (hpJetSite z w i.1) (conj (hpJetSite z w j.1)))

def hpJetCenters (z w : ℂ) : Set ℂ := {z, w, conj z, conj w}

def hpJetSpectralSet (z w : ℂ) (ρ : ℝ) : Set ℂ :=
  Metric.closedBall z ρ ∪ Metric.closedBall w ρ ∪
    Metric.closedBall (conj z) ρ ∪ Metric.closedBall (conj w) ρ

theorem hpJetSpectralSet_contains {z w c : ℂ} {ρ : ℝ} (hc : c ∈ hpJetCenters z w) :
    Metric.closedBall c ρ ⊆ hpJetSpectralSet z w ρ := by
  simp only [hpJetCenters, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  intro q hq
  rcases hc with rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl hq))
  · exact Or.inl (Or.inl (Or.inr hq))
  · exact Or.inl (Or.inr hq)
  · exact Or.inr hq

/-- Uniform bounds through one common stopping clock. The rates are needed
only at strictly positive times, allowing an immediate stop on unsafe starts. -/
structure HPStoppedJetBounds (s z w : ℂ) (ρ : ℝ) (τ : HPJetPath → Time) where
  cap : ℝ≥0
  residual : ∀ p t, t ≤ τ p → ∀ u ∈ hpJetSpectralSet z w ρ,
    ‖(hpResidualPath s p t).1 u‖ ≤ (cap : ℝ)
  bracket : ∀ p t, t ≤ τ p → ∀ u ∈ hpJetSpectralSet z w ρ,
    ∀ v ∈ hpJetSpectralSet z w ρ, ‖hpJetBracketPrimitive t p u v‖ ≤ (cap : ℝ)
  drift : ∀ p t, 0 < t → t ≤ τ p → ∀ i,
    ‖hpSpectralJetDrift s z w i (p t)‖ ≤ (cap : ℝ)
  covariance : ∀ p t, 0 < t → t ≤ τ p → ∀ i j,
    ‖hpSpectralJetRealCovariance z w i j (p t)‖ ≤ (cap : ℝ)

end GLNSpde
