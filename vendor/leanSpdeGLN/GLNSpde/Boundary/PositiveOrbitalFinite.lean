module

public import GLNSpde.Boundary.PositiveOrbitalParameters
public import OrbitalBeta.Foundations.OrbitalRowTightness

/-! Closed nonnegative support of the actual iterated finite orbital laws. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace GLNSpde
open Draft
open OrbitalBeta.Draft OrbitalBeta.Foundations

/-- Nonnegative ordered rows form a closed subset of the signed chamber. -/
theorem isClosed_nonnegativeOrbitalRow (n : ℕ) : IsClosed {a : Row n | ∀ i, 0 ≤ a.val i} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_subtype_val)

theorem glDownRowKernel_nonnegative (θ : Theta) (k : ℕ) :
    ∀ (m : ℕ) (b : Row (k+m+1)), (∀ i, 0 ≤ b.val i) →
      ∀ᵐ a ∂downRowKernel (OrbitalBeta.dixonAnderson θ) k m b, ∀ i, 0 ≤ a.val i := by
  intro m
  induction m with
  | zero =>
      intro b hb
      rw [downRowKernel, Kernel.id_apply]
      exact (ae_dirac_iff (isClosed_nonnegativeOrbitalRow (k+1)).measurableSet).mpr hb
  | succ m ih =>
      intro b hb
      rw [downRowKernel, Kernel.comp_apply]
      apply Measure.ae_comp_of_ae_ae (isClosed_nonnegativeOrbitalRow (k+1)).measurableSet
      filter_upwards [((OrbitalBeta.dixonAnderson_spec θ).2 (k+m) b).1] with a ha
      exact ih a (fun i => (hb i.succ).trans (ha i).1)

theorem glOrbitalRowLaw_nonnegative (a : (n : ℕ) → WPlus (n+1)) (θ : Theta) (k m : ℕ) :
    ∀ᵐ b ∂(orbitalRowLaw θ k m (fun n => glOrbitalRow (a n)) : Measure (Row (k+1))), ∀ i, 0 ≤ b.val i := by
  rw [orbitalRowLaw_coe_eq_downRowKernel]
  exact glDownRowKernel_nonnegative θ k m (glOrbitalRow (a (k+m))) (a (k+m)).property.2

end GLNSpde
