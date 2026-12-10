module

public import OrbitalBeta.Boundary.OrbitalSubsequentialLimit
public import OrbitalBeta.Foundations.OrbitalFeller
public import OrbitalBeta.Foundations.FinitePrefixCompactness

/-! One common source-index subsequence of finite orbital laws converges at
every prefix to the same actual coherent array law. This establishes neither
uniqueness nor extremality nor prescribed O-V recovery of that limit law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace OrbitalBeta
open Draft Foundations

/-- Actual lower-prefix laws indexed by the original source level. Below
the target level use the orbital law from the fixed zero row. -/
def orbitalPrefixAt (θ : Theta) (a : Draft.Array) (k N : ℕ) :
    ProbabilityMeasure (OrbitalPrefix (k+1)) :=
  if h : k ≤ N then
    (finiteOrbitalProjection (dixonAnderson θ) k N h (a N)).toProbabilityMeasure
  else (orbitalBetaPrefix θ k (constantRow (k+1) 0)).toProbabilityMeasure

theorem orbitalPrefixAt_add (θ : Theta) (a : Draft.Array) (k n : ℕ) :
    orbitalPrefixAt θ a k (k+n) = orbitalPrefixLaw θ k n a := by
  simp only [orbitalPrefixAt, dite_eq_left (Nat.le_add_right k n), orbitalPrefixLaw]

/-- At any valid source level the projected prefix factors through its
target top-row marginal. -/
theorem finiteOrbitalProjection_eq_comp_rowKernel (K : Links)
    [∀ n, IsMarkovKernel (K n)] (k N : ℕ) (h : k ≤ N) :
    finiteOrbitalProjection K k N h =
      finiteOrbital K k ∘ₖ finiteOrbitalRowKernel K k N h := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [finiteOrbitalRowKernel, finiteOrbitalProjection_top_eq_downRowKernel,
    finiteOrbitalProjection_eq_comp_downRowKernel]

/-- The factorization is exact at every common source index, including the
finitely many fallback indices. -/
theorem orbitalPrefixAt_eq_comp (θ : Theta) (a : Draft.Array) (k N : ℕ) :
    orbitalPrefixAt θ a k N =
      (orbitalBetaPrefix θ k ∘ₘ
        (orbitalRowAt θ a k N : Measure (Row (k+1)))).toProbabilityMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  by_cases h : k ≤ N
  · simp only [orbitalPrefixAt, orbitalRowAt, dite_eq_left h, Measure.coe_toProbabilityMeasure]
    rw [finiteOrbitalProjection_eq_comp_rowKernel]
    rfl
  · simp only [orbitalPrefixAt, orbitalRowAt, dite_eq_right h, Measure.coe_toProbabilityMeasure]
    exact (Measure.dirac_bind (Kernel.measurable _) (constantRow (k+1) 0)).symm

theorem orbitalPrefixAt_top (θ : Theta) (a : Draft.Array) (k N : ℕ) :
    Measure.map Prod.snd (orbitalPrefixAt θ a k N : Measure (OrbitalPrefix (k+1))) =
      (orbitalRowAt θ a k N : Measure (Row (k+1))) := by
  rw [orbitalPrefixAt_eq_comp, Measure.coe_toProbabilityMeasure,
    Measure.map_comp _ _ measurable_snd, orbitalBetaPrefix_top, Measure.id_comp]

theorem orbitalPrefixAt_ae_interlaces (θ : Theta) (a : Draft.Array) (k N : ℕ) :
    ∀ᵐ p ∂(orbitalPrefixAt θ a k N : Measure (OrbitalPrefix (k+1))),
      PrefixInterlaces (k+1) p := by
  rw [orbitalPrefixAt_eq_comp, Measure.coe_toProbabilityMeasure]
  apply Measure.ae_comp_of_ae_ae (measurableSet_prefixInterlaces (k+1))
  exact ae_of_all _ (orbitalBetaPrefix_ae_interlaces θ k)

/-- O-V convergence gives tightness of every fixed prefix at the full
source-index family, with no shift depending on the target prefix. -/
theorem isTightMeasureSet_orbitalPrefixAt_of_ovLimit (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) (k : ℕ) :
    IsTightMeasureSet (range (fun N =>
      (orbitalPrefixAt (.finite t) a k N : Measure (OrbitalPrefix (k+1))))) := by
  apply isTightMeasureSet_range_prefix_of_top k _
    (orbitalPrefixAt_ae_interlaces (.finite t) a k)
  have heq : (fun N => Measure.map Prod.snd
      (orbitalPrefixAt (.finite t) a k N : Measure (OrbitalPrefix (k+1)))) =
      (fun N => (orbitalRowAt (.finite t) a k N : Measure (Row (k+1)))) :=
    funext (orbitalPrefixAt_top (.finite t) a k)
  rw [heq]
  exact isTightMeasureSet_orbitalRowAt_of_ovLimit t hω k

/-- Tightness also holds for the established shifted notation `k+n`. -/
theorem isTightMeasureSet_orbitalPrefixLaw_of_ovLimit (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) (k : ℕ) :
    IsTightMeasureSet (range (fun n =>
      (orbitalPrefixLaw (.finite t) k n a : Measure (OrbitalPrefix (k+1))))) := by
  apply (isTightMeasureSet_orbitalPrefixAt_of_ovLimit t hω k).subset
  rintro μ ⟨n, rfl⟩
  exact ⟨k+n, congrArg (fun p : ProbabilityMeasure (OrbitalPrefix (k+1)) =>
    (p : Measure (OrbitalPrefix (k+1)))) (orbitalPrefixAt_add (.finite t) a k n)⟩

/-- Weak convergence of the target top-row laws passes to the actual
prefix laws along the identical source-index family. -/
theorem tendsto_orbitalPrefixAt_of_row_tendsto (θ : Theta) (a : Draft.Array) (k : ℕ)
    {I : Type*} {l : Filter I} {Ns : I → ℕ} {μ : ProbabilityMeasure (Row (k+1))}
    (hμ : Tendsto (fun i => orbitalRowAt θ a k (Ns i)) l (𝓝 μ)) :
    Tendsto (fun i => orbitalPrefixAt θ a k (Ns i)) l
      (𝓝 (orbitalBetaPrefixMeasure θ k (μ : Measure (Row (k+1)))).toProbabilityMeasure) := by
  simpa only [orbitalPrefixAt_eq_comp, orbitalBetaPrefixMeasure, finiteOrbitalMeasure, orbitalBetaPrefix] using
    tendsto_orbitalBetaPrefixMeasure_probabilityMeasure θ k hμ



theorem arrayPrefixLaw_eq_orbitalBetaPrefixMeasure (θ : Theta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson θ) M) (k : ℕ) :
    arrayPrefixLaw M k =
      (orbitalBetaPrefixMeasure θ k
        (lawRowMarginals M k : Measure (Row (k+1)))).toProbabilityMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  exact coherent_prefix_marginal (dixonAnderson θ) M hM k

/-- Every O-V upper-row array has a common strictly increasing source-index
subsequence along which all finite orbital prefixes converge to the prefix
marginals of one actual coherent law. -/
theorem exists_coherent_orbitalPrefix_subsequence (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) :
    ∃ M : Draft.Law, Coherent (dixonAnderson (.finite t)) M ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
        Tendsto (fun n => orbitalPrefixAt (.finite t) a k (φ n)) atTop
          (𝓝 (arrayPrefixLaw M k)) := by
  obtain ⟨M, hM, φ, hφ, hlim⟩ := exists_coherent_orbitalRow_subsequence t hω
  refine ⟨M, hM, φ, hφ, fun k => ?_⟩
  rw [arrayPrefixLaw_eq_orbitalBetaPrefixMeasure (.finite t) M hM k]
  exact tendsto_orbitalPrefixAt_of_row_tendsto (.finite t) a k (hlim k)

end OrbitalBeta
