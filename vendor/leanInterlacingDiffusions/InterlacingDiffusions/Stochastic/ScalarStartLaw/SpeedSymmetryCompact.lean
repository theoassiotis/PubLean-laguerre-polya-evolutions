module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryOccupation
public import InterlacingDiffusions.Stochastic.CompactKilledResolventDensity
public import Mathlib.MeasureTheory.Integral.Prod

/-! The actual compact killed occupation is symmetric in the source speed
weight, as a consequence of its common Dirichlet Green kernel. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology Interval

namespace InterlacingDiffusions.ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)

include R in
/-- Re-anchoring the speed density multiplies it by a positive constant on
the source interval. The constant is independent of the terminal position. -/
theorem speedDensity_change_anchor {c l k : ℝ} (hc : c ∈ I) (hl : l ∈ I) {z : ℝ} (hz : z ∈ I) :
    scalarSpeedDensity a b c k z =
      (scalarScaleDensity a b c k l)⁻¹ * scalarSpeedDensity a b l 1 z := by
  have hi (p q : ℝ) (hp : p ∈ I) (hq : q ∈ I) :
      IntervalIntegrable (fun y => b y / a y) volume p q :=
    (R.ratio_continuousOn.mono (R.ordConnected.uIcc_subset hp hq)).intervalIntegrable
  have hs := intervalIntegral.integral_add_adjacent_intervals (hi c l hc hl) (hi l z hl hz)
  have he : Real.exp (-(∫ y in c..z, b y / a y)) =
      Real.exp (-(∫ y in c..l, b y / a y)) * Real.exp (-(∫ y in l..z, b y / a y)) := by
    rw [← hs, neg_add, Real.exp_add]
  simp only [scalarSpeedDensity, scalarScaleDensity, he, one_mul, one_div, mul_inv_rev]
  ring

end InterlacingDiffusions.ScalarDiffusionRegularOn

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ}

/-- Actual discounted compact occupation, extended by zero as a function
of real starts outside the open compact stage. -/
def compactOccupationExpectation
    (F : ∀ x : Ioo l u, ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x.val)
    (rate : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Ioo l u then ∫ ω, (F ⟨x, hx⟩).discountOccupation rate f ω ∂P else 0

/-- Bilinear speed symmetry for actual stochastic occupations. The Green
basis is the same for all starting points and both test functions. -/
theorem compactOccupationExpectation_speed_symmetry
    (F : ∀ x : Ioo l u, ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x.val)
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {A C rate : ℝ} (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (hRate : 0 < rate) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (f g : ℝ → ℝ) (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    (∫ x in Ioo l u, scalarSpeedDensity a b c k x * f x * compactOccupationExpectation F rate g x) =
    ∫ x in Ioo l u, scalarSpeedDensity a b c k x * g x * compactOccupationExpectation F rate f x := by
  obtain ⟨G, hGreen⟩ := R.exists_compact_dirichlet_resolvent_green hAl hlu huC hseg hRate
  let J := Icc l u
  let D := Ioo l u
  let μ := volume.restrict D
  let w := scalarSpeedDensity a b l 1
  let m := scalarSpeedDensity a b c k
  have hJI : J ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  have hlI : l ∈ I := hJI ⟨le_rfl, hlu.le⟩
  have hD (q : ℝ → ℝ) (hq : ContinuousOn q I) (x : ℝ) (hx : x ∈ D) :
      compactOccupationExpectation F rate q x = ∫ y, G.green x y * (w y * q y) ∂μ := by
    rw [compactOccupationExpectation, dite_eq_left hx,
      ((F ⟨x, hx⟩).discountOccupation_eq_compactDirichletResolvent R hAl hx.1 hx.2
        huC hseg rate hRate q hq).2, hGreen q hq x (Ioo_subset_Icc_self hx),
      intervalIntegral.integral_of_le hlu.le, integral_Ioc_eq_integral_Ioo]
  have hleft : ContinuousOn (fun x => (G.left x).1) (Icc A C) :=
    continuous_fst.comp_continuousOn (HasDerivWithinAt.continuousOn G.left_flux)
  have hright : ContinuousOn (fun x => (G.right x).1) (Icc A C) :=
    continuous_fst.comp_continuousOn (HasDerivWithinAt.continuousOn G.right_flux)
  have hGc : ContinuousOn (fun z : ℝ × ℝ => G.green z.1 z.2) (J ×ˢ J) :=
    ((hleft.comp (continuous_fst.min continuous_snd).continuousOn
      (fun _ hz => ⟨hAl.le.trans (le_min hz.1.1 hz.2.1),
        (min_le_left _ _).trans (hz.1.2.trans huC.le)⟩)).mul
    (hright.comp (continuous_fst.max continuous_snd).continuousOn
      (fun _ hz => ⟨hAl.le.trans (hz.1.1.trans (le_max_left _ _)),
        (max_le hz.1.2 hz.2.2).trans huC.le⟩))).div_const _
  let K (x y : ℝ) : ℝ := (m x * f x) * (G.green x y * (w y * g y))
  have hKc : ContinuousOn (uncurry K) (J ×ˢ J) :=
    ((((R.speedDensity_continuousOn hc hk).mul hf).mono hJI).comp
      continuous_fst.continuousOn (fun _ hz => hz.1)).mul
      (hGc.mul ((((R.speedDensity_continuousOn hlI (by norm_num)).mul hg).mono hJI).comp
        continuous_snd.continuousOn (fun _ hz => hz.2)))
  have hK : Integrable (uncurry K) (μ.prod μ) := by
    rw [show μ = volume.restrict D from rfl, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    exact (hKc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hswap (x y : ℝ) (hx : x ∈ D) (hy : y ∈ D) :
      K x y = (m y * g y) * (G.green y x * (w x * f x)) := by
    have hxI := hJI (Ioo_subset_Icc_self hx)
    have hyI := hJI (Ioo_subset_Icc_self hy)
    dsimp only [K, m, w]
    rw [R.speedDensity_change_anchor hc hlI hxI, R.speedDensity_change_anchor hc hlI hyI,
      G.green_comm x y]
    ring
  calc
    _ = ∫ x, ∫ y, K x y ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := D) measurableSet_Ioo] with x hx
      rw [hD g hg x hx, ← integral_const_mul]
    _ = ∫ y, ∫ x, K x y ∂μ ∂μ := integral_integral_swap hK
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := D) measurableSet_Ioo] with y hy
      rw [hD f hf y hy, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := D) measurableSet_Ioo] with x hx
      exact hswap x y hx hy

end InterlacingDiffusions.Stochastic.ScalarStartLaw
