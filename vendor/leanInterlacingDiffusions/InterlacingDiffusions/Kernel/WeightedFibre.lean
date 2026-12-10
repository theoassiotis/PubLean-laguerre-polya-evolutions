module

public import InterlacingDiffusions.BrownianLive
public import InterlacingDiffusions.Kernel.Normalization

/-! The actual unequal-size initial link of (24), with its finite-positive
normalizing integral kept as an explicit admissibility hypothesis. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InterlacingDiffusions

/-- Coordinate product weight on the actual interlacing box. -/
def weightedFibreKernel (n : ℕ) (w : ℝ → ℝ≥0∞) :
    Kernel (StrictX n) (Fin n → ℝ) :=
  Kernel.withDensity (Kernel.const (StrictX n) volume)
    (fun x y => (fibre x.val).indicator (fun y => ∏ i : Fin n, w (y i)) y)

theorem measurable_weightedFibreKernel_density (n : ℕ) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) :
    Measurable (Function.uncurry (fun (x : StrictX n) y =>
      (fibre x.val).indicator (fun y => ∏ i : Fin n, w (y i)) y)) := by
  let G : Set (StrictX n × (Fin n → ℝ)) := {p | p.2 ∈ fibre p.1.val}
  have hG : MeasurableSet G := by
    have heq : G = ⋂ i : Fin n,
        {p | p.1.val i.castSucc ≤ p.2 i} ∩ {p | p.2 i ≤ p.1.val i.succ} := by
      ext p
      simp [G, mem_fibre_iff, unequalInterlaces, lower, upper]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    have hfirst : Measurable (fun p : StrictX n × (Fin n → ℝ) => p.1.val) :=
      measurable_subtype_coe.comp measurable_fst
    exact (measurableSet_le ((measurable_pi_apply i.castSucc).comp hfirst)
      ((measurable_pi_apply i).comp measurable_snd)).inter
      (measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply i.succ).comp hfirst))
  have heq : Function.uncurry (fun (x : StrictX n) y =>
      (fibre x.val).indicator (fun y => ∏ i : Fin n, w (y i)) y) =
      G.indicator (fun p => ∏ i : Fin n, w (p.2 i)) := rfl
  rw [heq]
  apply Measurable.indicator _ hG
  exact Finset.measurable_fun_prod _ (fun i _ =>
    hw.comp ((measurable_pi_apply i).comp measurable_snd))

theorem weightedFibreKernel_apply (n : ℕ) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    (x : StrictX n) :
    weightedFibreKernel n w x = volume.withDensity
      ((fibre x.val).indicator (fun y => ∏ i : Fin n, w (y i))) := by
  rw [weightedFibreKernel,
    Kernel.withDensity_apply _ (measurable_weightedFibreKernel_density n hw)]
  rfl

theorem weightedFibreKernel_apply_set (n : ℕ) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    (x : StrictX n) (s : Set (Fin n → ℝ)) :
    weightedFibreKernel n w x s =
      ∫⁻ y in s, (∏ i : Fin n, w (y i)) ∂volume.restrict (fibre x.val) := by
  rw [weightedFibreKernel_apply n hw,
    withDensity_indicator (measurableSet_fibre x.val), withDensity_apply']

theorem isSFiniteKernel_weightedFibreKernel (n : ℕ) (w : ℝ → ℝ≥0∞)
    (hwfinite : ∀ t, w t ≠ ⊤) : IsSFiniteKernel (weightedFibreKernel n w) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro x y
  by_cases hy : y ∈ fibre x.val
  · rw [Set.indicator_of_mem hy]
    exact ENNReal.prod_ne_top (fun i _ => hwfinite (y i))
  · simp [hy]

theorem kernelNormalizer_weightedFibreKernel (n : ℕ) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) {hhat : (Fin n → ℝ) → ℝ≥0∞} (hh : Measurable hhat)
    (x : StrictX n) :
    kernelNormalizer (weightedFibreKernel n w) hhat x = weightedNormalizer w hhat x.val := by
  unfold kernelNormalizer
  rw [weightedFibreKernel_apply n hw,
    lintegral_withDensity_eq_lintegral_mul _
      (Measurable.of_uncurry_left (measurable_weightedFibreKernel_density n hw)) hh]
  have heq : (fun y =>
      (fibre x.val).indicator (fun y => ∏ i : Fin n, w (y i)) y * hhat y) =
      (fibre x.val).indicator (fun y => (∏ i : Fin n, w (y i)) * hhat y) := by
    ext y
    by_cases hy : y ∈ fibre x.val <;> simp [hy]
  simp only [Pi.mul_apply]
  rw [heq, lintegral_indicator (measurableSet_fibre x.val)]
  rfl

/-- Normalization of the actual weighted-fibre kernel. Pointwise finiteness
of the speed weight supplies s-finiteness; admissibility is imposed separately. -/
def normalizedWeightedFibre (n : ℕ) (w : ℝ → ℝ≥0∞)
    (hhat : (Fin n → ℝ) → ℝ≥0∞) (hwfinite : ∀ t, w t ≠ ⊤) :
    Kernel (StrictX n) (Fin n → ℝ) := by
  letI := isSFiniteKernel_weightedFibreKernel n w hwfinite
  exact normalizedLink (weightedFibreKernel n w) hhat

theorem normalizedWeightedFibre_apply (n : ℕ) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hwfinite : ∀ t, w t ≠ ⊤)
    {hhat : (Fin n → ℝ) → ℝ≥0∞} (hh : Measurable hhat) (x : StrictX n) :
    normalizedWeightedFibre n w hhat hwfinite x =
      (volume.restrict (fibre x.val)).withDensity (fun y =>
        ((∏ i : Fin n, w (y i)) * hhat y) / weightedNormalizer w hhat x.val) := by
  let := isSFiniteKernel_weightedFibreKernel n w hwfinite
  change normalizedLink (weightedFibreKernel n w) hhat x = _
  rw [normalizedLink_apply _ hh, kernelNormalizer_weightedFibreKernel n hw hh,
    weightedFibreKernel_apply n hw, withDensity_indicator (measurableSet_fibre x.val)]
  have hp : Measurable (fun y : Fin n → ℝ => ∏ i : Fin n, w (y i)) :=
    Finset.measurable_fun_prod _ (fun i _ => hw.comp (measurable_pi_apply i))
  rw [← withDensity_mul _ hp (hh.div_const (weightedNormalizer w hhat x.val))]
  congr 1
  funext y
  simp only [Pi.mul_apply, div_eq_mul_inv, mul_assoc]

theorem normalizedWeightedFibre_apply_set (n : ℕ) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hwfinite : ∀ t, w t ≠ ⊤)
    {hhat : (Fin n → ℝ) → ℝ≥0∞} (hh : Measurable hhat)
    (x : StrictX n) (s : Set (Fin n → ℝ)) :
    normalizedWeightedFibre n w hhat hwfinite x s =
      ∫⁻ y in s, ((∏ i : Fin n, w (y i)) * hhat y) / weightedNormalizer w hhat x.val
        ∂volume.restrict (fibre x.val) := by
  rw [normalizedWeightedFibre_apply n hw hwfinite hh, withDensity_apply']

theorem isMarkovKernel_normalizedWeightedFibre (n : ℕ) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hwfinite : ∀ t, w t ≠ ⊤)
    {hhat : (Fin n → ℝ) → ℝ≥0∞} (hh : Measurable hhat)
    (hH : AdmissibleUnequalLink w hhat) :
    IsMarkovKernel (normalizedWeightedFibre n w hhat hwfinite) := by
  let := isSFiniteKernel_weightedFibreKernel n w hwfinite
  apply isMarkovKernel_normalizedLink _ hh
  intro x
  rw [kernelNormalizer_weightedFibreKernel n hw hh]
  exact hH x.val x.property

theorem normalizedWeightedFibre_strictFibre_compl (n : ℕ) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hwfinite : ∀ t, w t ≠ ⊤)
    {hhat : (Fin n → ℝ) → ℝ≥0∞} (hh : Measurable hhat) (x : StrictX n) :
    normalizedWeightedFibre n w hhat hwfinite x (strictFibre x.val)ᶜ = 0 := by
  rw [normalizedWeightedFibre_apply n hw hwfinite hh]
  apply withDensity_absolutelyContinuous _ _
  rw [Measure.restrict_congr_set (strictFibre_ae_eq_fibre x.val).symm]
  simp [Measure.restrict_apply, measurableSet_strictFibre]

theorem ae_strictMono_normalizedWeightedFibre (n : ℕ) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hwfinite : ∀ t, w t ≠ ⊤)
    {hhat : (Fin n → ℝ) → ℝ≥0∞} (hh : Measurable hhat) (x : StrictX n) :
    ∀ᵐ y ∂normalizedWeightedFibre n w hhat hwfinite x, StrictMono y := by
  have hs : ∀ᵐ y ∂normalizedWeightedFibre n w hhat hwfinite x, y ∈ strictFibre x.val :=
    ae_iff.mpr (normalizedWeightedFibre_strictFibre_compl n hw hwfinite hh x)
  filter_upwards [hs] with y hy
  exact strictMono_of_mem_strictFibre x.property.monotone hy

/-- The normalized weighted initial link with its actual strict Y state space. -/
def normalizedWeightedFibreLive (n : ℕ) (w : ℝ → ℝ≥0∞)
    (hhat : (Fin n → ℝ) → ℝ≥0∞) (hwfinite : ∀ t, w t ≠ ⊤) :
    Kernel (StrictX n) (StrictY n) :=
  (normalizedWeightedFibre n w hhat hwfinite).comapRight (strictYEmbedding n)

theorem isMarkovKernel_normalizedWeightedFibreLive (n : ℕ) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hwfinite : ∀ t, w t ≠ ⊤)
    {hhat : (Fin n → ℝ) → ℝ≥0∞} (hh : Measurable hhat)
    (hH : AdmissibleUnequalLink w hhat) :
    IsMarkovKernel (normalizedWeightedFibreLive n w hhat hwfinite) := by
  let := isMarkovKernel_normalizedWeightedFibre n hw hwfinite hh hH
  apply Kernel.IsMarkovKernel.comapRight
  intro x
  rw [Subtype.range_coe]
  exact (mem_ae_iff_prob_eq_one (measurableSet_strictChamber n)).mp
    (ae_strictMono_normalizedWeightedFibre n hw hwfinite hh x)

theorem normalizedWeightedFibreLive_map (n : ℕ) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hwfinite : ∀ t, w t ≠ ⊤)
    {hhat : (Fin n → ℝ) → ℝ≥0∞} (hh : Measurable hhat) :
    (normalizedWeightedFibreLive n w hhat hwfinite).map
      ((↑) : StrictY n → (Fin n → ℝ)) = normalizedWeightedFibre n w hhat hwfinite := by
  apply Kernel.ext
  intro x
  rw [Kernel.map_apply _ measurable_subtype_coe, normalizedWeightedFibreLive,
    Kernel.comapRight_apply, (strictYEmbedding n).map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem
    (ae_strictMono_normalizedWeightedFibre n hw hwfinite hh x)

end InterlacingDiffusions
