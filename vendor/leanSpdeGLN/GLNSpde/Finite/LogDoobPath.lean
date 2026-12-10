module

public import GLNSpde.Finite.LogKernels
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorMarkovLaw

/-! Finite-horizon path measure for the logarithmic Doob transform in
Proposition 2.1 of arXiv:2605.06429v1. The actual collision-killed Brownian
terminal identity is an explicit input to the change of measure. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped ENNReal NNReal

namespace GLNSpde

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- The finite-horizon Doob terminal weight. It is truncated at zero on
ambient rows where the sign of the Vandermonde is negative. -/
def glLogDoobWeight (θ : ℝ) (T : ℝ≥0) (x y : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-glVandermondeRate θ n * T) *
    glLogVandermonde y / glLogVandermonde x)

theorem measurable_glLogDoobWeight (θ : ℝ) (T : ℝ≥0) (x : Fin n → ℝ) :
    Measurable (glLogDoobWeight θ T x) :=
  ((continuous_const.mul continuous_glLogVandermonde).div_const _).measurable.ennreal_ofReal

/-- Change of measure on the original path realization, with survival up to
and including the specified horizon. -/
def glLogDoobPathMeasure (θ : ℝ) (P : Measure Ω) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (T : ℝ≥0) (x : StrictY n) : Measure Ω :=
  (P.restrict (collisionEvent X T)ᶜ).withDensity
    (fun ω => glLogDoobWeight θ T x.val (X T ω))

theorem glLogDoobPathMeasure_absolutelyContinuous (θ : ℝ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (x : StrictY n) :
    glLogDoobPathMeasure θ P X T x ≪ P :=
  (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem glLogDoobPathMeasure_ae_strictMono (θ : ℝ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (x : StrictY n)
    (hinit : ∀ᵐ ω ∂P, X 0 ω = x.val)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (hC : MeasurableSet (collisionEvent X T)) :
    ∀ᵐ ω ∂glLogDoobPathMeasure θ P X T x, ∀ t ≤ T, StrictMono (X t ω) := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_of_ae hinit, ae_restrict_of_ae hc,
    ae_restrict_mem hC.compl] with ω hω0 hωc hωsurv t ht
  exact strictMono_of_no_collision (fun s => X s ω) hωc (hω0.symm ▸ x.property) t (by
    intro s hs
    by_contra hn
    exact hωsurv ⟨s, hs.trans ht, hn⟩)

private theorem map_terminal_weight (θ : ℝ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (x : StrictY n) (hXT : Measurable (X T)) :
    (glLogDoobPathMeasure θ P X T x).map (X T) =
      (collisionKilledTerminalLaw P X T).withDensity (glLogDoobWeight θ T x.val) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hXT hs, glLogDoobPathMeasure, withDensity_apply _ (hs.preimage hXT),
    withDensity_apply _ hs, collisionKilledTerminalLaw, Measure.restrict_map hXT hs,
    lintegral_map (measurable_glLogDoobWeight θ T x.val) hXT]

/-- Reweighting the actual killed law realizes the strict kernel (25) as a
terminal marginal. The equality in the hypothesis is directly supplied by
the Karlin–McGregor identification for the independent log drivers. -/
theorem map_glLogDoobPathMeasure_terminal (θ : ℝ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → Fin n → ℝ) {T : ℝ≥0} (hT : T ≠ 0) (x : StrictY n)
    (hinit : ∀ᵐ ω ∂P, X 0 ω = x.val)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (hC : MeasurableSet (collisionEvent X T)) (hXT : Measurable (X T))
    (hkilled : collisionKilledChamberLaw P X T =
      (chamberReferenceMeasure (n := n) volume).withDensity
        (fun y => ENNReal.ofReal (determinantKernel (glLogGaussian θ n T) x.val y))) :
    (glLogDoobPathMeasure θ P X T x).map (X T) =
      (glLogDoobKernel θ n T x).map Subtype.val := by
  have hp := map_collisionKilledChamberLaw P X T x.val x.property hinit hc hC hXT
  rw [hkilled, map_chamberReference_withDensity] at hp
  rw [map_terminal_weight θ P X T x hXT, ← hp, glLogDoobKernel_apply_of_ne_zero θ hT x]
  have hvol : (Measure.pi (fun _ : Fin n => volume) : Measure (Fin n → ℝ)) = volume :=
    volume_pi.symm
  have href : (chamberReferenceMeasure (n := n) volume) = chamberVolume n := by
    unfold chamberReferenceMeasure chamberVolume
    rw [hvol]
  rw [← href, map_chamberReference_withDensity, hvol]
  have hdet : Measurable (fun y : Fin n → ℝ =>
      ENNReal.ofReal (determinantKernel (glLogGaussian θ n T) x.val y)) := by
    exact ((continuous_glLogGaussian_det θ n T).comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  rw [← withDensity_mul _ hdet (measurable_glLogDoobWeight θ T x.val)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_strictChamber n)] with y hy
  have hyv : 0 < glLogVandermonde y := vandermonde_pos (Real.exp_strictMono.comp hy)
  have hxv : 0 < glLogVandermonde x.val := vandermonde_pos (Real.exp_strictMono.comp x.property)
  have hweight : 0 ≤ Real.exp (-glVandermondeRate θ n * T) *
      glLogVandermonde y / glLogVandermonde x.val := by positivity
  change ENNReal.ofReal (determinantKernel (glLogGaussian θ n T) x.val y) *
    ENNReal.ofReal (Real.exp (-glVandermondeRate θ n * T) *
      glLogVandermonde y / glLogVandermonde x.val) = _
  rw [← ENNReal.ofReal_mul' hweight, glLogDoobDensity_eq]
  congr 1
  ring

/-- The normalized Doob change is a probability law on the original
sample space. -/
theorem isProbabilityMeasure_glLogDoobPathMeasure (θ : ℝ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → Fin n → ℝ) {T : ℝ≥0} (hT : T ≠ 0) (x : StrictY n)
    (hinit : ∀ᵐ ω ∂P, X 0 ω = x.val)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (hC : MeasurableSet (collisionEvent X T)) (hXT : Measurable (X T))
    (hkilled : collisionKilledChamberLaw P X T =
      (chamberReferenceMeasure (n := n) volume).withDensity
        (fun y => ENNReal.ofReal (determinantKernel (glLogGaussian θ n T) x.val y))) :
    IsProbabilityMeasure (glLogDoobPathMeasure θ P X T x) := by
  constructor
  calc
    _ = ((glLogDoobPathMeasure θ P X T x).map (X T)) univ := by
      rw [Measure.map_apply hXT MeasurableSet.univ, preimage_univ]
    _ = 1 := by
      rw [map_glLogDoobPathMeasure_terminal θ P X hT x hinit hc hC hXT hkilled,
        Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, measure_univ]

end GLNSpde
