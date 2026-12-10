module

public import InterlacingDiffusions.Analysis.CompactDirichletResolventIVP
import Mathlib.Tactic

/-! Genuine source-(R) Poisson solutions from actual linear flux IVPs.
Only s′ is differentiated once; no derivative of the drift is introduced. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped NNReal Topology
namespace InterlacingDiffusions

/-- The actual source scale/speed first-order Poisson system. -/
def scalarPoissonFluxField (a b : ℝ → ℝ) (c k rate : ℝ) (f : ℝ → ℝ) :
    ℝ → (ℝ × ℝ) → ℝ × ℝ :=
  compactLinearFluxField (scalarScaleDensity a b c k)
    (fun t => rate*scalarSpeedDensity a b c k t) (fun t => scalarSpeedDensity a b c k t*f t)

/-- Actual differential equations for both coordinates on the full compact
segment; these are ordinary one-sided derivatives at its two endpoints. -/
def IsScalarPoissonFluxSolution (a b : ℝ → ℝ) (c k rate : ℝ) (f : ℝ → ℝ)
    (A C : ℝ) (Y : ℝ → ℝ × ℝ) : Prop :=
  ∀ t ∈ Icc A C, HasDerivWithinAt Y (scalarPoissonFluxField a b c k rate f t (Y t)) (Icc A C) t

namespace ScalarDiffusionRegularOn
variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)

include R in
/-- An actual continuous first-order flux solution has genuine C² first
coordinate and satisfies the original source Poisson expression. -/
theorem poisson_of_flux {c k A C rate : ℝ} {f : ℝ → ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hseg : Icc A C ⊆ I) (hf : ContinuousOn f I)
    (Y : ℝ → ℝ × ℝ) (hY : IsScalarPoissonFluxSolution a b c k rate f A C Y) :
    ContDiffOn ℝ 2 (fun t => (Y t).1) (Ioo A C) ∧
      ∀ t ∈ Ioo A C, scalarDiffusionGenerator a b (fun t => (Y t).1) t = rate*(Y t).1-f t := by
  let p := scalarScaleDensity a b c k
  let m := scalarSpeedDensity a b c k
  let u : ℝ → ℝ := fun t => (Y t).1
  let v : ℝ → ℝ := fun t => (Y t).2
  have hJI : Ioo A C ⊆ I := Ioo_subset_Icc_self.trans hseg
  have hYc : ContinuousOn Y (Ioo A C) :=
    (HasDerivWithinAt.continuousOn hY).mono Ioo_subset_Icc_self
  have huC : ContinuousOn u (Ioo A C) := continuous_fst.comp_continuousOn hYc
  have hvC : ContinuousOn v (Ioo A C) := continuous_snd.comp_continuousOn hYc
  have hp : ContDiffOn ℝ 1 p (Ioo A C) := (R.scaleDensity_contDiffOn hc k).mono hJI
  have hm : ContinuousOn m (Ioo A C) := (R.speedDensity_continuousOn hc hk).mono hJI
  have hD (t) (ht : t ∈ Ioo A C) : HasDerivAt Y
      (scalarPoissonFluxField a b c k rate f t (Y t)) t :=
    (hY t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have huD (t) (ht : t ∈ Ioo A C) : HasDerivAt u (p t*v t) t := (hD t ht).fst
  have hvD (t) (ht : t ∈ Ioo A C) : HasDerivAt v (rate*m t*u t-m t*f t) t := (hD t ht).snd
  have hv1 : ContDiffOn ℝ 1 v (Ioo A C) := by
    rw [show (1 : WithTop ℕ∞) = 0+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => (hvD t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
    rw [contDiffOn_zero]
    exact (((continuousOn_const.mul hm).mul huC).sub (hm.mul (hf.mono hJI))).congr
      (fun t ht => (hvD t ht).deriv)
  have hu2 : ContDiffOn ℝ 2 u (Ioo A C) := by
    rw [show (2 : WithTop ℕ∞) = 1+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun t ht => (huD t ht).differentiableAt.differentiableWithinAt,by simp,
      (hp.mul hv1).congr (fun t ht => (huD t ht).deriv)⟩
  refine ⟨hu2,?_⟩
  intro t ht
  have he : deriv u =ᶠ[𝓝 t] fun s => p s*v s :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs => (huD s hs).deriv
  have hsecond : deriv (deriv u) t = (-(b t/a t)*p t)*v t+p t*(rate*m t*u t-m t*f t) :=
    he.deriv_eq.trans (((R.hasDerivAt_scaleDensity hc (hJI ht) k).mul (hvD t ht)).deriv)
  change scalarDiffusionGenerator a b u t = rate*u t-f t
  rw [scalarDiffusionGenerator,hsecond,(huD t ht).deriv]
  change a t*((-(b t/a t)*scalarScaleDensity a b c k t)*v t+
    scalarScaleDensity a b c k t*(rate*(1/(a t*scalarScaleDensity a b c k t))*u t-
      (1/(a t*scalarScaleDensity a b c k t))*f t))+
    b t*(scalarScaleDensity a b c k t*v t) = rate*u t-f t
  field_simp [(R.positive t (hJI ht)).ne',(scalarScaleDensity_pos a b c hk t).ne']
  <;> ring

include R in
/-- Exact-(R) compact flux IVPs are actually constructed for arbitrary initial
state and continuous forcing. The source rate need not be positive for this IVP. -/
theorem exists_poisson_flux_ivp {c k A C rate : ℝ} {f : ℝ → ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hAC : A < C) (hseg : Icc A C ⊆ I) (hf : ContinuousOn f I)
    (y₀ : ℝ × ℝ) :
    ∃ Y : ℝ → ℝ × ℝ, Y A = y₀ ∧ IsScalarPoissonFluxSolution a b c k rate f A C Y ∧
      ContDiffOn ℝ 2 (fun t => (Y t).1) (Ioo A C) ∧
      ∀ t ∈ Ioo A C, scalarDiffusionGenerator a b (fun t => (Y t).1) t = rate*(Y t).1-f t := by
  obtain ⟨Y,hY0,hY⟩ := exists_compact_linear_flux_ivp
    (scalarScaleDensity a b c k) (fun t => rate*scalarSpeedDensity a b c k t)
    (fun t => scalarSpeedDensity a b c k t*f t) A C hAC
    ((R.scaleDensity_continuousOn hc k).mono hseg)
    ((continuousOn_const.mul (R.speedDensity_continuousOn hc hk)).mono hseg)
    (((R.speedDensity_continuousOn hc hk).mul hf).mono hseg) y₀
  exact ⟨Y,hY0,hY,R.poisson_of_flux hc hk hseg hf Y hY⟩

end ScalarDiffusionRegularOn
end InterlacingDiffusions
