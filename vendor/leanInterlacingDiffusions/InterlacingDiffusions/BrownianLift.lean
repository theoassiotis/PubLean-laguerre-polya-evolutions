module

public import InterlacingDiffusions.BrownianSupport
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Tactic

/-! The joint initial link (δ_x, Λ(x,dy)) in Proposition 3.2.
StrictX occurs here because this is a linked initial law. No assertion is made
that the full reflected process's live state requires strict X. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace InterlacingDiffusions

def brownianJointKernel (n : ℕ) : Kernel (StrictX n) (StrictX n × (Fin n → ℝ)) :=
  Kernel.id ×ₖ brownianKernel n

instance isMarkovKernel_brownianJointKernel (n : ℕ) :
    IsMarkovKernel (brownianJointKernel n) := by
  unfold brownianJointKernel
  infer_instance

theorem brownianJointKernel_fst (n : ℕ) :
    (brownianJointKernel n).fst = Kernel.id :=
  Kernel.fst_prod _ _

/-- Fibre support in exactly the projection-kernel form used by Markov functions. -/
theorem brownianJointKernel_projection (n : ℕ) :
    Kernel.deterministic Prod.fst measurable_fst ∘ₖ brownianJointKernel n = Kernel.id := by
  rw [Kernel.deterministic_comp_eq_map, ← Kernel.fst_eq, brownianJointKernel_fst]

theorem brownianJointKernel_snd (n : ℕ) :
    (brownianJointKernel n).snd = brownianKernel n :=
  Kernel.snd_prod _ _

theorem brownianJointKernel_apply (n : ℕ) (x : StrictX n)
    {s : Set (StrictX n × (Fin n → ℝ))} (hs : MeasurableSet s) :
    brownianJointKernel n x s = brownianKernel n x (Prod.mk x ⁻¹' s) :=
  Kernel.id_prod_apply' _ _ hs

def jointFibre (n : ℕ) : Set (StrictX n × (Fin n → ℝ)) :=
  {z | unequalInterlaces z.1.val z.2}

theorem measurableSet_jointFibre (n : ℕ) : MeasurableSet (jointFibre n) := by
  have heq : jointFibre n = ⋂ i : Fin n,
      {z | z.1.val i.castSucc ≤ z.2 i} ∩ {z | z.2 i ≤ z.1.val i.succ} := by
    ext z
    simp [jointFibre, unequalInterlaces, lower, upper]
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  have htop (j : Fin (n + 1)) : Measurable
      (fun z : StrictX n × (Fin n → ℝ) => z.1.val j) :=
    (measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_fst)
  have hbottom (j : Fin n) : Measurable
      (fun z : StrictX n × (Fin n → ℝ) => z.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact (measurableSet_le (htop i.castSucc) (hbottom i)).inter
    (measurableSet_le (hbottom i) (htop i.succ))

theorem brownianJointKernel_fibre_compl (n : ℕ) (x : StrictX n) :
    brownianJointKernel n x (jointFibre n)ᶜ = 0 := by
  rw [brownianJointKernel_apply _ _ (measurableSet_jointFibre n).compl]
  have heq : Prod.mk x ⁻¹' (jointFibre n)ᶜ = (fibre x.val)ᶜ := by
    ext y
    simp [jointFibre, mem_fibre_iff]
  rw [heq]
  exact brownianKernel_fibre_compl n x

end InterlacingDiffusions
