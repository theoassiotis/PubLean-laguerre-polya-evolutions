module

public import InterlacingDiffusions.Analysis.ScalarTwoRegularExtension
public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitExit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactSiegmund

/-! Both finite regular physical endpoints can be retained in the actual
reflected/absorbed Siegmund pair. Only the coefficient chart extends past
the physical endpoints. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

/-- Actual reflected source and conservatively absorbed dual paths for
both finite regular endpoints in Definition 2.3, conditions (6) and (7).
The reflection and absorption take place at the physical walls (l,u). -/
structure ScalarTwoRegularSiegmundFamily {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u) where
  reflected : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind
    E.diffusion E.drift univ (l - 1) l x.val u (u + 1) ((l + u) / 2)
  absorbed : ∀ y : Ioo l u,
    ScalarCompactHorizonFamily P B hB ℱ hBa hind E.diffusion E.dualDrift l u y.val
  cdf : ∀ (x y : Ioo l u) (t : ℝ≥0),
    (Measure.map ((reflected ⟨x.val, Ioo_subset_Icc_self x.property⟩).path t) P).real (Iic y.val) =
      (Measure.map ((absorbed y).path t) P).real (Ici x.val)

/-- Construct the genuine two-endpoint pair in a fixed coefficient chart
on the supplied strong Brownian basis. -/
theorem exists_scalarTwoRegularSiegmundFamily
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u) (hlu : l < u) :
    Nonempty (ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) := by
  have hc : (l + u) / 2 ∈ Ioo (l - 1) (u + 1) := ⟨by linarith, by linarith⟩
  have hAl : l - 1 < l := by linarith
  have huC : u < u + 1 := by linarith
  obtain ⟨F, G, hCDF⟩ := exists_compact_reflected_absorbed_siegmund_of_regular
    hB ℱ hBa hind hnull E.regular hc hAl hlu huC (subset_univ _)
  exact ⟨⟨F, G, hCDF⟩⟩

/-- The exact (R) and two (BC+) endpoint limits directly give the genuine
compact reflected/absorbed pair with both regular walls in place. -/
theorem exists_scalarTwoRegularSiegmundFamily_of_bcPlus
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {l u : ℝ} (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u) :
    ∃ E : ScalarTwoRegularExtension a b l u,
      Nonempty (ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) := by
  obtain ⟨E⟩ := exists_scalarTwoRegularExtension_of_bcPlus R hlu Dₗ Dᵤ
  exact ⟨E, exists_scalarTwoRegularSiegmundFamily hB ℱ hBa hind hnull E hlu⟩

/-- Both reflection/absorption orientations use the same two-endpoint
diffusion chart and its exact dual drift. -/
theorem exists_scalarTwoRegularSiegmundFamilies_of_bcPlus
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {l u : ℝ} (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u) :
    ∃ E : ScalarTwoRegularExtension a b l u,
      Nonempty (ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) ∧
      Nonempty (ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (E.swap Dₗ Dᵤ hlu)) := by
  obtain ⟨E, hF⟩ := exists_scalarTwoRegularSiegmundFamily_of_bcPlus hB ℱ hBa hind hnull R hlu Dₗ Dᵤ
  exact ⟨E, hF, exists_scalarTwoRegularSiegmundFamily hB ℱ hBa hind hnull (E.swap Dₗ Dᵤ hlu) hlu⟩

namespace ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)

/-- The absorbed dual prefix has the literal original diffusion, up to
and including the physical exit. The selected dual drift is its original
interior expression with the two exact finite endpoint traces. -/
def sourceAbsorbedPrefix (y : Ioo l u) (n : ℕ) :
    ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z))
      E.dualDrift l u y.val (scalarInteriorHorizon n) := by
  let S := (F.absorbed y).prefix_data n
  exact {
    S with
    noise_prefix := by
      filter_upwards [S.noise_prefix] with ω h t ht
      have hm := S.prefix_bounds (scalarInteriorHorizon_pos n) y.property.1 y.property.2 ω ht
      rw [h t ht, E.diffusion_eq hm] }

theorem sourceAbsorbedPrefix_path (y : Ioo l u) (n : ℕ) :
    (F.sourceAbsorbedPrefix y n).path = ((F.absorbed y).prefix_data n).path := rfl

/-- In the exchanged orientation the absorbed path has both literal
original coefficients up to its physical exit, including both closed
endpoint values. -/
def swappedSourceAbsorbedPrefix (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (E.swap Dₗ Dᵤ hlu))
    (x : Ioo l u) (n : ℕ) :
    ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z))
      b l u x.val (scalarInteriorHorizon n) := by
  let S := G.sourceAbsorbedPrefix x n
  exact {
    S with
    drift_prefix := by
      filter_upwards [S.drift_prefix] with ω h t ht
      have hm := S.prefix_bounds (scalarInteriorHorizon_pos n) x.property.1 x.property.2 ω ht
      exact (h t ht).trans
        ((congrFun (E.swap_dualDrift Dₗ Dᵤ hlu) (S.path t ω)).trans (E.drift_eq hm)) }

theorem swappedSourceAbsorbedPrefix_path (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (E.swap Dₗ Dᵤ hlu))
    (x : Ioo l u) (n : ℕ) :
    (swappedSourceAbsorbedPrefix hlu Dₗ Dᵤ G x n).path = ((G.absorbed x).prefix_data n).path := rfl

/-- The conservatively absorbed path reaches one of the two physical
endpoints at its finite physical exit time and then stays at that point. -/
theorem absorbed_at_physical_endpoint (y : Ioo l u) :
    ∀ᵐ ω ∂P, ∃ τ : ℝ≥0, (F.absorbed y).physicalExitTime ω = (τ : WithTop ℝ≥0) ∧
      ((F.absorbed y).path τ ω = l ∨ (F.absorbed y).path τ ω = u) ∧
      ∀ t ≥ τ, (F.absorbed y).path t ω = (F.absorbed y).path τ ω := by
  let G := F.absorbed y
  have R : ScalarDiffusionRegularOn E.diffusion E.dualDrift univ := E.regular.dual
  have hI : Icc l u ⊆ (univ : Set ℝ) := subset_univ _
  filter_upwards [G.exitTime_eq_physical R y.property.1 y.property.2 hI,
    G.exitTime_lt_top_ae R y.property.1 y.property.2 (mem_univ y.val)
      (by norm_num : (0 : ℝ) < 1) (mem_univ l) (mem_univ u),
    G.finite_exit_endpoint R y.property.1 y.property.2 hI,
    G.path_freezes_at_exit R y.property.1 y.property.2 hI] with ω hphys hfinite hpoint hstay
  obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.mp hfinite.ne
  exact ⟨τ, hphys.symm.trans hτ.symm, hpoint τ hτ.symm, hstay τ hτ.symm⟩

end ScalarTwoRegularSiegmundFamily

end InterlacingDiffusions.Stochastic
