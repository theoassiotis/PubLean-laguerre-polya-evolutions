import ISDE.WeakSolution

/-! The marked-particle interaction and the enhanced drift in (122)
of arXiv:2408.00717v2. -/

namespace ISDE

/-- The nonnegative surplus in the enhanced mass coordinate. -/
noncomputable def excessParticleMass (a : OmegaPlus) : ℝ :=
  (gamma a : ℝ) - mass (particles a)

/-- The interaction picked out by the marked canonical product in (128). -/
noncomputable def enhancedInteraction (a : OmegaPlus) (i : ℕ) : ℝ :=
  excessParticleMass a + ∑' j, interaction (particles a).val i j

/-- The enhanced drift in (122). -/
noncomputable def enhancedParticleDrift (η : ℝ) (i : ℕ) (a : OmegaPlus) : ℝ :=
  -(η / 2) * (particles a).val i + enhancedInteraction a i

theorem enhancedParticleDrift_eq (η : ℝ) (i : ℕ) (a : OmegaPlus) :
    enhancedParticleDrift η i a =
      -(η / 2) * (particles a).val i + ((gamma a : ℝ) - mass (particles a)) +
        ∑' j, interaction (particles a).val i j := by
  rw [enhancedParticleDrift, enhancedInteraction, excessParticleMass, add_assoc]

theorem enhancedParticleDrift_eq_infiniteDrift_add_excess (η : ℝ) (i : ℕ) (a : OmegaPlus) :
    enhancedParticleDrift η i a = infiniteDrift η i (particles a) + excessParticleMass a := by
  rw [enhancedParticleDrift_eq, infiniteDrift, excessParticleMass, add_right_comm]

end ISDE
