import ISDE.Intertwiners.FiniteLinkEscape

/-! Composition and preservation of C₀ for the positive finite links (35). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation

/-- The nonnegative finite projection between arbitrary levels. -/
noncomputable def positiveFiniteDACorner (k N : ℕ) (hk : k ≤ N) :
    Kernel (WFin (N+1)) (WFin (k+1)) :=
  ((finiteDACorner k N hk).comap orbitalRow continuous_orbitalRow.measurable).comapRight
    (measurableEmbedding_orbitalRow (k+1))

instance positiveFiniteDACorner_isMarkov (k N : ℕ) (hk : k ≤ N) :
    IsMarkovKernel (positiveFiniteDACorner k N hk) := by
  unfold positiveFiniteDACorner
  apply Kernel.IsMarkovKernel.comapRight
  intro b
  rw [range_orbitalRow, Kernel.comap_apply]
  exact (mem_ae_iff_prob_eq_one (isClosed_nonnegativeOrbitalRows _).measurableSet).mp
    (finiteDACorner_ae_nonnegative k N hk (orbitalRow b) b.property.2)

theorem map_positiveFiniteDACorner (k N : ℕ) (hk : k ≤ N) (b : WFin (N+1)) :
    (positiveFiniteDACorner k N hk b).map orbitalRow = finiteDACorner k N hk (orbitalRow b) := by
  rw [positiveFiniteDACorner, Kernel.comapRight_apply, Kernel.comap_apply,
    (measurableEmbedding_orbitalRow (k+1)).map_comap, range_orbitalRow]
  exact Measure.restrict_eq_self_of_ae_mem (finiteDACorner_ae_nonnegative k N hk (orbitalRow b) b.property.2)

@[simp] theorem positiveFiniteDACorner_refl (k : ℕ) :
    positiveFiniteDACorner k k le_rfl = Kernel.id := by
  ext x S hS
  have h := map_positiveFiniteDACorner k k le_rfl x
  rw [finiteDACorner, finiteOrbitalRowKernel_refl, Kernel.id_apply, ← Measure.map_dirac'
    continuous_orbitalRow.measurable] at h
  rw [Kernel.id_apply]
  exact congrArg (fun μ : Measure (WFin (k+1)) => μ S)
    ((measurableEmbedding_orbitalRow (k+1)).map_injective h)

theorem positiveFiniteDACorner_succ_top (k N : ℕ) (hk : k ≤ N) :
    positiveFiniteDACorner k (N+1) (hk.trans (Nat.le_succ N)) =
      positiveFiniteDACorner k N hk ∘ₖ positiveDALink N := by
  ext x S hS
  have h : (positiveFiniteDACorner k (N+1) (hk.trans (Nat.le_succ N)) x).map orbitalRow =
      ((positiveFiniteDACorner k N hk ∘ₖ positiveDALink N) x).map orbitalRow := by
    rw [map_positiveFiniteDACorner, Kernel.comp_apply, Measure.map_bind (Kernel.aemeasurable _)
      continuous_orbitalRow.measurable.aemeasurable]
    simp_rw [map_positiveFiniteDACorner]
    rw [← Measure.bind_map continuous_orbitalRow.measurable.aemeasurable (Kernel.aemeasurable _),
      map_positiveDALink, ← Kernel.comp_apply]
    change finiteOrbitalRowKernel (dixonAnderson (.finite thetaOne)) k (N+1)
      (hk.trans (Nat.le_succ N)) _ = _
    rw [finiteOrbitalRowKernel_succ_top _ _ _ hk]
    rfl
  exact congrArg (fun μ : Measure (WFin (k+1)) => μ S)
    ((measurableEmbedding_orbitalRow (k+1)).map_injective h)

theorem preservesC0_positiveFiniteDACorner (k N : ℕ) (hk : k ≤ N) :
    PreservesC0 (positiveFiniteDACorner k N hk) := by
  induction N with
  | zero =>
    have h : k = 0 := by omega
    subst k
    rw [positiveFiniteDACorner_refl]
    intro f
    exact ⟨f, fun x => by simp [Kernel.id_apply, integral_dirac' f x
      f.continuous.measurable.stronglyMeasurable]⟩
  | succ N ih =>
    by_cases h : k = N + 1
    · subst k
      rw [positiveFiniteDACorner_refl]
      intro f
      exact ⟨f, fun x => by simp [Kernel.id_apply, integral_dirac' f x
        f.continuous.measurable.stronglyMeasurable]⟩
    have hk' : k ≤ N := by omega
    rw [positiveFiniteDACorner_succ_top _ _ hk']
    exact (preservesC0_positiveDALink N).comp _ _ (ih hk')

theorem positiveFiniteDACorner_comp_boundary (k N : ℕ) (hk : k ≤ N) :
    positiveFiniteDACorner k N hk ∘ₖ positiveBoundaryLink N = positiveBoundaryLink k := by
  induction N with
  | zero =>
    have h : k = 0 := by omega
    subst k
    rw [positiveFiniteDACorner_refl, Kernel.id_comp]
  | succ N ih =>
    by_cases h : k = N + 1
    · subst k
      rw [positiveFiniteDACorner_refl, Kernel.id_comp]
    have hk' : k ≤ N := by omega
    rw [positiveFiniteDACorner_succ_top _ _ hk', Kernel.comp_assoc, positiveBoundaryLink_consistent, ih hk']

/-- Consistency through adjacent links implies consistency through every
finite corner, including the identity at equal levels. -/
theorem positiveFiniteDACorner_intertwines
    (P : ∀ n, MarkovSemigroup (WFin (n+1)))
    (hP : ∀ n t, positiveDALink n ∘ₖ (P (n+1)).kernel t =
      (P n).kernel t ∘ₖ positiveDALink n) (k N : ℕ) (hk : k ≤ N) (t : Time) :
    positiveFiniteDACorner k N hk ∘ₖ (P N).kernel t =
      (P k).kernel t ∘ₖ positiveFiniteDACorner k N hk := by
  induction N with
  | zero =>
    have he : k = 0 := by omega
    subst k
    rw [positiveFiniteDACorner_refl, Kernel.id_comp, Kernel.comp_id]
  | succ N ih =>
    by_cases he : k = N+1
    · subst k
      rw [positiveFiniteDACorner_refl, Kernel.id_comp, Kernel.comp_id]
    have hk' : k ≤ N := by omega
    rw [positiveFiniteDACorner_succ_top _ _ hk', Kernel.comp_assoc, hP N t,
      ← Kernel.comp_assoc, ih hk', Kernel.comp_assoc]

end ISDE
