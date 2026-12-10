import GLNSpde.Entire.PositiveGLGibbsLogPaths
import GLNSpde.Finite.LogBridgeAvoidanceIntegrals
import GLNSpde.Finite.LogBridgeShiftSupport
import GLNSpde.Finite.LogInteriorBridgeWiener

/-! Positive bridge avoidance in the exact Gibbs event of Proposition 2.16. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory

namespace GLNSpde
open Draft

/-- The exact avoiding event has positive probability under the
reference product bridges for every strictly ordered positive path.
The observed logarithmic block supplies the continuous witness in its corridor. -/
theorem glGibbsAvoidance_pos (p : Path UpsilonPlus) (l k : ℕ) {a b : Time}
    (hab : a < b) (hp : ∀ t : Time, strictPositive (p t).val.1) :
    0 < bridgeLaw interiorBridgeWienerLaw p l k a b (avoiding p l k a b) := by
  let q := positiveLogWindow l k a b p
  have hU : p ∈ positiveLogWindowDomain l k a b := fun i t => (hp t.val).2 _
  have ha (i : Fin k) : q i ⟨a, le_rfl, hab.le⟩ =
      logCoordinate p (l + i.val) a :=
    positiveLogWindow_apply hU i ⟨a, le_rfl, hab.le⟩
  have hb (i : Fin k) : q i ⟨b, hab.le, le_rfl⟩ =
      logCoordinate p (l + i.val) b :=
    positiveLogWindow_apply hU i ⟨b, hab.le, le_rfl⟩
  have hopen : IsOpen (avoiding p l k a b) := by
    have he : avoiding p l k a b =
        {z | bridgeStrictAvoidance (glGibbsWall p (l+k) a b)
          (if l = 0 then none else some (glGibbsWall p (l-1) a b)) z} := by
      ext z
      exact (glGibbsStrictAvoidance_iff p l k a b (fun t => (hp t.val).2) z).symm
    rw [he]
    exact isOpen_bridgeStrictAvoidance _ _
  exact bridges_isOpen_pos interiorBridgeWienerLaw interiorBridgeWienerLaw_brownian hab _ _ q
    ha hb hopen (positiveLogWindow_mem_avoiding p l k a b hp)

/-- For the actual strict-start GL boundary law, the Gibbs normalization
is nonzero almost surely, simultaneously over all finite blocks and all
nontrivial windows. -/
theorem glBoundaryGibbsAvoidance_ne_zero_ae (θ : ℝ) (v : UpsilonPlus)
    (hv : strictPositive v.val.1) :
    ∀ᵐ p ∂(glBoundaryPathFamily θ v : Measure (Path UpsilonPlus)),
      ∀ (l k : ℕ) (a b : Time), a < b →
        bridgeLaw interiorBridgeWienerLaw p l k a b (avoiding p l k a b) ≠ 0 :=
  (proposition25_strict θ v hv).mono fun p hp l k _ _ hab =>
    (glGibbsAvoidance_pos p l k hab hp).ne'

end GLNSpde
