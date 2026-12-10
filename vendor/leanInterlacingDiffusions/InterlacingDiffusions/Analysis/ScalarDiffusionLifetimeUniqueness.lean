module

public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeLaw
public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape

/-! Independence of the constructed interior lifetime path and its killed
marginals from the chosen compact exhaustion, on a fixed Brownian basis.
This is not a uniqueness-in-law assertion between different probability spaces. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ}

/-- Every actual prefix of one exhaustive family embeds in a later actual
prefix of the other. Both clock order and path agreement are proved from (R)
and same-Brownian uniqueness, not postulated as cross-family compatibility. -/
theorem cofinal_prefix_comparison (R : ScalarDiffusionRegularOn a b I)
    {E D : ScalarInteriorExhaustion I x}
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (G : ScalarInteriorFamily P B hB ℱ hBa hind a b D) :
    ∃ φ : ℕ → ℕ, ∀ᵐ ω ∂P, ∀ n, F.clock n ω ≤ G.clock (φ n) ω ∧
      ∀ t, t ≤ F.clock n ω → F.path t ω = G.path t ω := by
  have hgeom (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ D.lower m ≤ E.lower n ∧ E.upper n ≤ D.upper m := by
    obtain ⟨N, hN⟩ := D.eventually_contains_compact isCompact_Icc (E.inside n)
    let m := max N n
    have hle : E.lower n ≤ E.upper n := ((E.lower_initial n).trans (E.upper_initial n)).le
    have hl := hN m (le_max_left _ _) ⟨le_rfl, hle⟩
    have hu := hN m (le_max_left _ _) ⟨hle, le_rfl⟩
    exact ⟨m, le_max_right _ _, hl.1.le, hu.2.le⟩
  choose φ hφ using hgeom
  have hpair (n : ℕ) : ∀ᵐ ω ∂P, F.clock n ω ≤ G.clock (φ n) ω ∧
      ∀ t, t ≤ F.clock n ω → (F.prefix_data n).path t ω = (G.prefix_data (φ n)).path t ω :=
    ScalarStoppedPrefixSDE.nested_consistent_of_regular hB ℱ hBa hind R
      (hφ n).2.1 (E.upper_initial n) (E.lower_initial n) (hφ n).2.2 (D.inside (φ n))
      (scalarInteriorHorizon_pos n) (scalarInteriorHorizon_pos (φ n))
      (scalarInteriorHorizon_monotone (hφ n).1) (F.prefix_data n) (G.prefix_data (φ n))
      (F.noise_cap n) (G.noise_cap (φ n)) (F.noise_bound n) (G.noise_bound (φ n))
  refine ⟨φ, ?_⟩
  filter_upwards [ae_all_iff.mpr hpair, F.path_prefix, G.path_prefix] with ω hc hf hg n
  refine ⟨(hc n).1, ?_⟩
  intro t ht
  exact (hf n t ht).trans (((hc n).2 t ht).trans (hg (φ n) t (ht.trans (hc n).1)).symm)

/-- Any two constructed exhaustive scalar families on the same Brownian basis
have equal interior lifetimes and equal paths at every time before lifetime. -/
theorem lifetime_path_unique_of_regular (R : ScalarDiffusionRegularOn a b I)
    {E D : ScalarInteriorExhaustion I x}
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (G : ScalarInteriorFamily P B hB ℱ hBa hind a b D) :
    ∀ᵐ ω ∂P, F.lifetime ω = G.lifetime ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < F.lifetime ω → F.path t ω = G.path t ω := by
  obtain ⟨φ, hfg⟩ := cofinal_prefix_comparison R F G
  obtain ⟨ψ, hgf⟩ := cofinal_prefix_comparison R G F
  filter_upwards [hfg, hgf] with ω hfg hgf
  have hFG : F.lifetime ω ≤ G.lifetime ω :=
    iSup_le fun n => le_iSup_of_le (φ n) (WithTop.coe_le_coe.mpr (hfg n).1)
  have hGF : G.lifetime ω ≤ F.lifetime ω :=
    iSup_le fun n => le_iSup_of_le (ψ n) (WithTop.coe_le_coe.mpr (hgf n).1)
  refine ⟨le_antisymm hFG hGF, ?_⟩
  intro t ht
  obtain ⟨n, hn⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
  exact (hfg n).2 t hn.le

/-- Actual killed marginal equality for two exhaustive constructions on the
same Brownian probability space. This follows directly from the proved coupled
path/lifetime equality; it is not weak uniqueness on arbitrary spaces. -/
theorem killedLaw_eq_on_same_basis (R : ScalarDiffusionRegularOn a b I)
    {E D : ScalarInteriorExhaustion I x}
    (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (G : ScalarInteriorFamily P B hB ℱ hBa hind a b D) (t : ℝ≥0) :
    F.killedLaw t = G.killedLaw t := by
  have hfm : Measurable (F.path t) := ((F.path_adapted t).mono (ℱ.le t)).measurable
  have hgm : Measurable (G.path t) := ((G.path_adapted t).mono (ℱ.le t)).measurable
  ext A hA
  rw [killedLaw, killedLaw, Measure.map_apply hfm hA, Measure.map_apply hgm hA,
    Measure.restrict_apply (hfm hA), Measure.restrict_apply (hgm hA)]
  apply measure_congr
  filter_upwards [lifetime_path_unique_of_regular R F G] with ω he
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  apply propext
  constructor
  · rintro ⟨ha, ht⟩
    exact ⟨by rwa [← he.2 t ht], by rwa [← he.1]⟩
  · rintro ⟨ha, ht⟩
    have htF : (t : WithTop ℝ≥0) < F.lifetime ω := by rwa [he.1]
    exact ⟨by rwa [he.2 t htF], htF⟩

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
