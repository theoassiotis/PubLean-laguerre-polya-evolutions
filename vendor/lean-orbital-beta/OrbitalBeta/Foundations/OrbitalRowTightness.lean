module

public import OrbitalBeta.Foundations.DownRowKernel
public import OrbitalBeta.Foundations.RandomRowTightness
public import OrbitalBeta.Foundations.DirichletTraceBranching
public import OrbitalBeta.Foundations.WeightedTraceRatio
public import OrbitalBeta.Boundary.ExtremalOrbitalLimit

/-! Actual fixed-rank orbital row laws, their scalar trace mixtures, and tightness. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace OrbitalBeta.Foundations
open Draft

/-- The fixed target row under the actual projected orbital prefix law. -/
def orbitalRowLaw (θ : Theta) (k n : ℕ) (a : Draft.Array) : ProbabilityMeasure (Row (k+1)) :=
  (OrbitalBeta.orbitalPrefixLaw θ k n a).map Prod.snd

theorem orbitalRowLaw_coe_eq_downRowKernel (θ : Theta) (k n : ℕ) (a : Draft.Array) :
    (orbitalRowLaw θ k n a : Measure (Row (k+1))) =
      downRowKernel (OrbitalBeta.dixonAnderson θ) k n (a (k+n)) := by
  change Measure.map Prod.snd
    (finiteOrbitalProjection (OrbitalBeta.dixonAnderson θ) k (k+n) (Nat.le_add_right k n) (a (k+n))) = _
  rw [← Kernel.map_apply _ measurable_snd, finiteOrbitalProjection_top_eq_downRowKernel]

theorem dirichletTraceKernel_comp_downRowKernel (t : PositiveTheta) (k n : ℕ) :
    dirichletTraceKernel t k ∘ₖ downRowKernel (OrbitalBeta.dixonAnderson (.finite t)) k n =
      dirichletTraceKernel t (k+n) := by
  induction n with
  | zero => rw [downRowKernel, Kernel.comp_id]; rfl
  | succ n ih =>
      rw [downRowKernel, ← Kernel.comp_assoc, ih, dirichletTraceKernel_comp_dixonAnderson]
      rfl

/-- Mixing the target-row Dirichlet trace gives exactly the original upper-row trace law. -/
theorem dirichletTraceKernel_comp_orbitalRowLaw (t : PositiveTheta) (k n : ℕ) (a : Draft.Array) :
    dirichletTraceKernel t k ∘ₘ (orbitalRowLaw (.finite t) k n a : Measure (Row (k+1))) =
      dirichletTraceKernel t (k+n) (a (k+n)) := by
  rw [orbitalRowLaw_coe_eq_downRowKernel]
  change (dirichletTraceKernel t k ∘ₖ downRowKernel (OrbitalBeta.dixonAnderson (.finite t)) k n) (a (k+n)) = _
  rw [dirichletTraceKernel_comp_downRowKernel]

/-- O-V convergence forces tightness of every actual fixed-rank orbital row marginal. -/
theorem isTightMeasureSet_orbitalRowLaw_of_ovLimit {a : Draft.Array} {ω : Omega}
    (t : PositiveTheta) (hω : OVLimit a ω) (k : ℕ) :
    IsTightMeasureSet (Set.range (fun n => (orbitalRowLaw (.finite t) k n a : Measure (Row (k+1))))) := by
  apply isTightMeasureSet_rows_of_dirichletTrace_mixtures t k
  have h := (tendsto_weightedTraceLaw_of_ovLimit t hω).comp (show Tendsto (fun n : ℕ => k+n) atTop atTop by simpa only [Nat.add_comm] using tendsto_add_atTop_nat k)
  have ht := isTightMeasureSet_range_of_probabilityMeasure_tendsto h
  simpa only [dirichletTraceKernel_comp_orbitalRowLaw, dirichletTraceKernel_apply,
    Function.comp_def, Measure.coe_toProbabilityMeasure] using ht

/-- Full source-index version; rows below the target rank use the zero-row point mass. -/
def orbitalRowAt (θ : Theta) (a : Draft.Array) (k N : ℕ) : ProbabilityMeasure (Row (k+1)) :=
  if h : k ≤ N then
    (finiteOrbitalRowKernel (OrbitalBeta.dixonAnderson θ) k N h (a N)).toProbabilityMeasure
  else (Measure.dirac (constantRow (k+1) 0)).toProbabilityMeasure

theorem orbitalRowAt_add (θ : Theta) (a : Draft.Array) (k n : ℕ) :
    orbitalRowAt θ a k (k+n) = orbitalRowLaw θ k n a := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [orbitalRowLaw_coe_eq_downRowKernel]
  simp only [orbitalRowAt, dite_eq_left (Nat.le_add_right k n), Measure.coe_toProbabilityMeasure,
    finiteOrbitalRowKernel]
  rw [finiteOrbitalProjection_top_eq_downRowKernel]

/-- Adjacent target rows at the same valid source index satisfy the actual DA law. -/
theorem orbitalRowAt_adjacent (θ : Theta) (a : Draft.Array) (k N : ℕ) (hk : k+1 ≤ N) :
    OrbitalBeta.dixonAnderson θ k ∘ₘ
        (orbitalRowAt θ a (k+1) N : Measure (Row (k+2))) =
      (orbitalRowAt θ a k N : Measure (Row (k+1))) := by
  have hk' : k ≤ N := (Nat.le_succ k).trans hk
  simp only [orbitalRowAt, dite_eq_left hk, dite_eq_left hk', Measure.coe_toProbabilityMeasure]
  change (OrbitalBeta.dixonAnderson θ k ∘ₖ
    finiteOrbitalRowKernel (OrbitalBeta.dixonAnderson θ) (k+1) N hk) (a N) = _
  rw [finiteOrbitalRowKernel_adjacent]

/-- The adjacent backward identity holds eventually for the common full source index. -/
theorem orbitalRowAt_adjacent_eventually (θ : Theta) (a : Draft.Array) (k : ℕ) :
    ∀ᶠ N in atTop, OrbitalBeta.dixonAnderson θ k ∘ₘ
        (orbitalRowAt θ a (k+1) N : Measure (Row (k+2))) =
      (orbitalRowAt θ a k N : Measure (Row (k+1))) :=
  (eventually_ge_atTop (k+1)).mono fun N hN => orbitalRowAt_adjacent θ a k N hN

/-- All source indices, including the finitely many fallback indices, form a tight row family. -/
theorem isTightMeasureSet_orbitalRowAt_of_ovLimit {a : Draft.Array} {ω : Omega}
    (t : PositiveTheta) (hω : OVLimit a ω) (k : ℕ) :
    IsTightMeasureSet (Set.range (fun N => (orbitalRowAt (.finite t) a k N : Measure (Row (k+1))))) := by
  have hz : IsTightMeasureSet ({Measure.dirac (constantRow (k+1) 0)} : Set (Measure (Row (k+1)))) :=
    isTightMeasureSet_singleton
  have ht := hz.union (isTightMeasureSet_orbitalRowLaw_of_ovLimit t hω k)
  apply ht.subset
  rintro ν ⟨N,rfl⟩
  by_cases hN : k ≤ N
  · apply Set.mem_union_right
    have hsum : k+(N-k) = N := Nat.add_sub_of_le hN
    have heq : orbitalRowAt (.finite t) a k N = orbitalRowLaw (.finite t) k (N-k) a := by
      simpa only [hsum] using orbitalRowAt_add (.finite t) a k (N-k)
    exact ⟨N-k, congrArg (fun p : ProbabilityMeasure (Row (k+1)) => (p : Measure (Row (k+1)))) heq.symm⟩
  · apply Set.mem_union_left
    simp only [orbitalRowAt, dite_eq_right hN, Measure.coe_toProbabilityMeasure, Set.mem_singleton_iff]

end OrbitalBeta.Foundations
