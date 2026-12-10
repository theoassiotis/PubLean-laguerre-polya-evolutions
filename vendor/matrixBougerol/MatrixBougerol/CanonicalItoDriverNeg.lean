module

public import MatrixBougerol.CanonicalItoLeftSum
public import MatrixBougerol.JointInMeasureConvergence

/-! Negating the actual Brownian driver negates its canonical continuous
local Itô integral. Literal left sums and uniqueness in measure prove the
identity without coefficient caps or moments. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.InitiallyKnownItoReversal
open MatrixBougerol.CanonicalItoLeftSum MatrixBougerol.JointInMeasureConvergence

namespace MatrixBougerol.CanonicalItoDriverNeg

def negDriver {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := fun t ω => -B t ω

theorem negDriver_isBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) : IsBrownianReal (negDriver B) P := by
  have he : -B = negDriver B := by
    funext t ω
    simp only [negDriver, Pi.neg_apply]
  rw [← he]
  exact hB.neg

theorem negDriver_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (hBa : StronglyAdapted ℱ B) :
    StronglyAdapted ℱ (negDriver B) := fun t => (hBa t).fun_neg

theorem negDriver_increment_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω => negDriver B t ω-negDriver B s ω) inferInstance) (ℱ s) P := by
  let D := fun ω => B t ω-B s ω
  have hD : Measurable[MeasurableSpace.comap D inferInstance] D :=
    measurable_iff_comap_le.mpr le_rfl
  have he : (fun ω => negDriver B t ω-negDriver B s ω) = fun ω => -D ω := by
    funext ω
    dsimp only [negDriver, D]
    ring
  rw [he]
  exact indep_of_indep_of_le_left (hind s t hst) hD.fun_neg.comap_le

theorem randomLeftSum_neg_driver {Ω : Type*} (B K : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) :
    randomLeftSum (negDriver B) K T n = fun ω => -randomLeftSum B K T n ω := by
  funext ω
  simp only [randomLeftSum, simpleItoSum, negDriver, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}

theorem continuousLocalIto_neg_driver_fixed (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0) :
    continuousLocalIto (negDriver_isBrownian hB) ℱ (negDriver_adapted ℱ B hBa)
      (negDriver_increment_indep ℱ B hind) K hKa hKc T =ᵐ[P]
      fun ω => -continuousLocalIto hB ℱ hBa hind K hKa hKc T ω := by
  have hpos := continuousLocalIto_leftSum_tendstoInMeasure hB ℱ hBa hind K hKa hKc T
  have hneg := continuousLocalIto_leftSum_tendstoInMeasure (negDriver_isBrownian hB)
    ℱ (negDriver_adapted ℱ B hBa) (negDriver_increment_indep ℱ B hind) K hKa hKc T
  have hm := continuous_comp_tendstoInMeasure _ _
    (fun n => (randomLeftSum_measurable ℱ hBa K hKa T n).aestronglyMeasurable)
    hpos (fun x : ℝ => -x) continuous_neg
  have he : randomLeftSum (negDriver B) K T =
      fun n ω => -randomLeftSum B K T n ω := by
    funext n
    exact randomLeftSum_neg_driver B K T n
  rw [he] at hneg
  exact tendstoInMeasure_ae_unique hneg hm

/-- One full-measure event for every time, with arbitrary continuous adapted
integrand and genuine past-independence data in the stated filtration. -/
theorem continuousLocalIto_neg_driver (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      continuousLocalIto (negDriver_isBrownian hB) ℱ (negDriver_adapted ℱ B hBa)
        (negDriver_increment_indep ℱ B hind) K hKa hKc T ω =
        -continuousLocalIto hB ℱ hBa hind K hKa hKc T ω := by
  have hc := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1
  have hnc := (continuousLocalIto_spec (negDriver_isBrownian hB) ℱ
    (negDriver_adapted ℱ B hBa) (negDriver_increment_indep ℱ B hind) K hKa hKc).2.1
  let q := TopologicalSpace.denseSeq ℝ≥0
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq ℝ≥0
  filter_upwards [hc, hnc, ae_all_iff.mpr fun k =>
    continuousLocalIto_neg_driver_fixed hB ℱ hBa hind K hKa hKc (q k)] with ω hc hnc he
  have h := hq.equalizer hnc hc.neg (funext he)
  exact congrFun h

end MatrixBougerol.CanonicalItoDriverNeg
