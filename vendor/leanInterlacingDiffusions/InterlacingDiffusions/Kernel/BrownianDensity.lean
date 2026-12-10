module

public import InterlacingDiffusions.BrownianLive
public import InterlacingDiffusions.Kernel.GaussianKM
public import InterlacingDiffusions.Kernel.Doob
public import InterlacingDiffusions.Kernel.DensityComposition
import Mathlib.Tactic

/-! Exact density adapters for the Brownian interlacing link. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InterlacingDiffusions

def brownianLiveDensity (n : ℕ) (x : StrictX n) (y : StrictY n) : ℝ≥0∞ :=
  ENNReal.ofReal (brownianWeight x.val y.val)

def topVandermonde (n : ℕ) (x : StrictX n) : ℝ≥0∞ := ENNReal.ofReal (vandermonde x.val)

theorem measurable_topVandermonde (n : ℕ) : Measurable (topVandermonde n) :=
  (continuous_vandermonde.measurable.comp measurable_subtype_coe).ennreal_ofReal

theorem measurable_brownianLiveDensity (n : ℕ) :
    Measurable (Function.uncurry (brownianLiveDensity n)) :=
  (measurable_brownianWeight n).ennreal_ofReal.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd))

theorem brownianLiveKernel_eq_densityKernel (n : ℕ) :
    brownianLiveKernel n = densityKernel (chamberVolume n) (brownianLiveDensity n) := by
  apply Kernel.ext
  intro x
  apply Measure.ext
  intro s hs
  rw [brownianLiveKernel, Kernel.comapRight_apply,
    (strictYEmbedding n).comap_apply _ s]
  have hraw : Measurable (Function.uncurry
      (fun (x : StrictX n) y => ENNReal.ofReal (brownianWeight x.val y))) :=
    (measurable_brownianWeight n).ennreal_ofReal.comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  rw [brownianKernel, Kernel.withDensity_apply _ hraw,
    densityKernel_apply _ (measurable_brownianLiveDensity n),
    withDensity_apply _ hs]
  change (volume.withDensity (fun y => ENNReal.ofReal (brownianWeight x.val y)))
      (((↑) : StrictY n → (Fin n → ℝ)) '' s) = _
  rw [withDensity_apply _ ((strictYEmbedding n).measurableSet_image.mpr hs)]
  exact (setLIntegral_subtype (measurableSet_strictChamber n) s
    (fun y => ENNReal.ofReal (brownianWeight x.val y))).symm

/-- Unnormalized Brownian link with its constant n! retained. The h-transform
by V on both levels is exactly the normalized printed Brownian link. -/
def brownianBaseDensity (n : ℕ) (x : StrictX n) (y : StrictY n) : ℝ≥0∞ :=
  by classical
     exact if y.val ∈ fibre x.val then ENNReal.ofReal (n.factorial : ℝ) else 0

theorem measurable_brownianBaseDensity (n : ℕ) :
    Measurable (Function.uncurry (brownianBaseDensity n)) := by
  classical
  have hx (i : Fin (n + 1)) : Measurable (fun p : StrictX n × StrictY n => p.1.val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst)
  have hy (i : Fin n) : Measurable (fun p : StrictX n × StrictY n => p.2.val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd)
  have hset : MeasurableSet {p : StrictX n × StrictY n | p.2.val ∈ fibre p.1.val} := by
    have heq : {p : StrictX n × StrictY n | p.2.val ∈ fibre p.1.val} =
        ⋂ i : Fin n, {p | p.1.val i.castSucc ≤ p.2.val i} ∩
          {p | p.2.val i ≤ p.1.val i.succ} := by
      ext p
      simp [mem_fibre_iff, unequalInterlaces, lower, upper]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_le (hx _) (hy _)).inter
      (measurableSet_le (hy _) (hx _))
  change Measurable (fun p : StrictX n × StrictY n =>
    if p.2.val ∈ fibre p.1.val then ENNReal.ofReal (n.factorial : ℝ) else 0)
  exact Measurable.ite hset measurable_const measurable_const

def brownianBaseLink (n : ℕ) : Kernel (StrictX n) (StrictY n) :=
  densityKernel (chamberVolume n) (brownianBaseDensity n)

instance isSFiniteKernel_brownianBaseLink (n : ℕ) : IsSFiniteKernel (brownianBaseLink n) :=
  densityKernel_isSFinite _ _ (fun x y => by
    unfold brownianBaseDensity
    split <;> simp)

theorem brownianLiveDensity_eq_weight (n : ℕ) (x : StrictX n) (y : StrictY n) :
    brownianLiveDensity n x y = brownianBaseDensity n x y *
      (chamberVandermonde n y / topVandermonde n x) := by
  by_cases h : y.val ∈ fibre x.val
  · simp only [brownianLiveDensity, brownianWeight, Set.indicator_of_mem h,
      brownianBaseDensity, ite_eq_left h, brownianDensity, chamberVandermonde, topVandermonde]
    rw [ENNReal.ofReal_div_of_pos (vandermonde_pos x.property),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ n.factorial)]
    rw [mul_div_assoc]
  · simp [brownianLiveDensity, brownianWeight, brownianBaseDensity, h]

set_option backward.isDefEq.respectTransparency false in
theorem brownianLiveKernel_eq_weightedKernel (n : ℕ) :
    brownianLiveKernel n = weightedKernel (brownianBaseLink n) 1
      (topVandermonde n) (chamberVandermonde n) := by
  rw [brownianLiveKernel_eq_densityKernel]
  apply Kernel.ext_fun
  intro x f hf
  rw [lintegral_weightedKernel (brownianBaseLink n) 1 (measurable_topVandermonde n)
    (measurable_chamberVandermonde n) x hf]
  simp only [one_mul]
  have hm : Measurable (fun y : StrictY n =>
      (chamberVandermonde n y / topVandermonde n x) * f y) :=
    ((measurable_chamberVandermonde n).div_const _).mul hf
  rw [lintegral_densityKernel _ (measurable_brownianLiveDensity n) x hf]
  change _ = ∫⁻ y, (chamberVandermonde n y / topVandermonde n x) * f y
    ∂densityKernel (chamberVolume n) (brownianBaseDensity n) x
  rw [lintegral_densityKernel _ (measurable_brownianBaseDensity n) x hm]
  apply lintegral_congr
  intro y
  rw [brownianLiveDensity_eq_weight, mul_assoc]

end InterlacingDiffusions
