module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Order.Filter.CountablyGenerated
public import Mathlib.Order.Filter.Finite

/-! Countable-neighborhood reduction for almost-sure weak convergence.
No exchange of an uncountable family of almost-everywhere assertions is used. -/
@[expose] public section
open MeasureTheory Filter BoundedContinuousFunction TopologicalSpace
open scoped Topology
namespace OrbitalBeta.Foundations

theorem ae_tendsto_of_countablyGenerated_iInf_comap
    {S Y Z ι : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : ℕ → S → Y} {l : Filter Y} [l.IsCountablyGenerated]
    {g : ι → Y → Z} {L : ι → Filter Z}
    (hle : (⨅ i, comap (g i) (L i)) ≤ l)
    (hg : ∀ i, ∀ᵐ a ∂μ, Tendsto (fun n => g i (f n a)) atTop (L i)) :
    ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop l := by
  classical
  obtain ⟨b,hb⟩ := l.exists_antitone_basis
  have hbe : ∀ k, ∀ᵐ a ∂μ, ∀ᶠ n in atTop, f n a ∈ b k := by
    intro k
    have hmem : b k ∈ ⨅ i, comap (g i) (L i) := hle (hb.1.mem_of_mem (i := k) trivial)
    obtain ⟨I,hIfin,V,hV,hbV⟩ := mem_iInf.mp hmem
    let := hIfin.fintype
    have ha : ∀ᵐ a ∂μ, ∀ i : I, Tendsto (fun n => f n a) atTop (comap (g i.val) (L i.val)) := by
      apply ae_all_iff.mpr
      intro i
      filter_upwards [hg i.val] with a ha
      exact tendsto_comap_iff.mpr ha
    filter_upwards [ha] with a ha
    have he : ∀ᶠ n in atTop, ∀ i : I, f n a ∈ V i :=
      eventually_all.mpr (fun i => (ha i).eventually (hV i))
    filter_upwards [he] with n hn
    rw [hbV]
    exact Set.mem_iInter.mpr hn
  filter_upwards [ae_all_iff.mpr hbe] with a ha
  exact hb.1.tendsto_right_iff.mpr (fun k _ => ha k)

theorem ae_tendsto_probabilityMeasure_of_forall_integral
    {S Y : Type*} [MeasurableSpace S] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure S}
    {νn : ℕ → S → ProbabilityMeasure Y} {ν : ProbabilityMeasure Y}
    [(𝓝 ν).IsCountablyGenerated]
    (h : ∀ g : Y →ᵇ ℝ, ∀ᵐ a ∂μ,
      Tendsto (fun n => ∫ y, g y ∂(νn n a : Measure Y)) atTop
        (𝓝 (∫ y, g y ∂(ν : Measure Y)))) :
    ∀ᵐ a ∂μ, Tendsto (fun n => νn n a) atTop (𝓝 ν) := by
  let eval : (Y →ᵇ ℝ) → ProbabilityMeasure Y → ℝ := fun g η => ∫ y, g y ∂(η : Measure Y)
  let K : Filter (ProbabilityMeasure Y) := ⨅ g, comap (eval g) (𝓝 (eval g ν))
  have hK : K ≤ 𝓝 ν := by
    apply tendsto_id'.mp
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    have ht : Tendsto id K (comap (eval g) (𝓝 (eval g ν))) :=
      tendsto_id'.mpr (iInf_le (fun g => comap (eval g) (𝓝 (eval g ν))) g)
    exact tendsto_comap_iff.mp ht
  exact ae_tendsto_of_countablyGenerated_iInf_comap hK h

theorem ae_tendsto_probabilityMeasure_of_forall_integral_separable
    {S Y : Type*} [MeasurableSpace S] [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    [SeparableSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure S}
    {νn : ℕ → S → ProbabilityMeasure Y} {ν : ProbabilityMeasure Y}
    (h : ∀ g : Y →ᵇ ℝ, ∀ᵐ a ∂μ,
      Tendsto (fun n => ∫ y, g y ∂(νn n a : Measure Y)) atTop
        (𝓝 (∫ y, g y ∂(ν : Measure Y)))) :
    ∀ᵐ a ∂μ, Tendsto (fun n => νn n a) atTop (𝓝 ν) :=
  ae_tendsto_probabilityMeasure_of_forall_integral h

end OrbitalBeta.Foundations
