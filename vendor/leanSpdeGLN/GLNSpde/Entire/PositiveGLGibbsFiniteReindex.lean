import GLNSpde.Entire.PositiveGLGibbsLogPaths
import GLNSpde.Finite.LogBridgeAvoidanceIntegrals
import GLNSpde.Finite.LogInteriorBridgeGlobalGibbs

/-! Reversal and a common shift transport the finite logarithmic bridge
reference to the receiving decreasing edge coordinates. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GLNSpde
open Draft

/-- Reverse the order of a finite bridge block and shift every coordinate
by the same logarithmic edge normalization. -/
def reverseShiftBridgeBlock {a b : Time} {k : ℕ} (c : ℝ)
    (q : BridgePaths a b k) : BridgePaths a b k :=
  fun i => q i.rev - ContinuousMap.const _ c

theorem measurable_reverseShiftBridgeBlock {a b : Time} {k : ℕ} (c : ℝ) :
    Measurable (reverseShiftBridgeBlock (a := a) (b := b) (k := k) c) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i.rev)).sub measurable_const

/-- Under the exact product bridge reference, shifting every bridge by the
same constant shifts each endpoint by that constant. Reversal permutes the
independent scalar Wiener references. -/
theorem bridges_map_reverseShift (W : ProbabilityMeasure (Path ℝ)) (a b : Time)
    {k : ℕ} (x y : Fin k → ℝ) (c : ℝ) :
    (bridges W a b x y).map (reverseShiftBridgeBlock c) =
      bridges W a b (fun i => x i.rev - c) (fun i => y i.rev - c) := by
  let P := Measure.pi (fun _ : Fin k => (W : Measure (Path ℝ)))
  let B (x y : Fin k → ℝ) (p : Fin k → Path ℝ) : BridgePaths a b k :=
    fun i => brownianBridge a b (x i) (y i) (p i)
  have hB (x y : Fin k → ℝ) : Measurable (B x y) :=
    Measurable.of_eval fun i =>
      (continuous_brownianBridge_path a b (x i) (y i)).measurable.comp (measurable_pi_apply i)
  let R (p : Fin k → Path ℝ) : Fin k → Path ℝ := fun i => p i.rev
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply i.rev
  have hRP : P.map R = P := by
    let e : Fin k ≃ Fin k := Fin.revPerm
    have hRe : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin k => Path ℝ) e) :
        (Fin k → Path ℝ) → Fin k → Path ℝ) = R := by
      funext p i
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      simp [R, e]
    rw [← hRe]
    exact (measurePreserving_piCongrLeft (fun _ : Fin k => (W : Measure (Path ℝ))) e).map_eq
  let x' (i : Fin k) := x i.rev - c
  let y' (i : Fin k) := y i.rev - c
  have he : (reverseShiftBridgeBlock c) ∘ B x y = B x' y' ∘ R := by
    funext p i
    ext t
    change x i.rev + bridgeFraction a b t * (y i.rev - x i.rev) + p i.rev (t.val-a) -
        bridgeFraction a b t * p i.rev (b-a) - c =
      (x i.rev-c) + bridgeFraction a b t * ((y i.rev-c) - (x i.rev-c)) +
        p i.rev (t.val-a) - bridgeFraction a b t * p i.rev (b-a)
    ring
  change (P.map (B x y)).map (reverseShiftBridgeBlock c) = P.map (B x' y')
  rw [Measure.map_map (measurable_reverseShiftBridgeBlock c) (hB x y),
    he, ← Measure.map_map (hB x' y') hR, hRP]

/-- The increasing logarithmic block corresponding to the receiving
decreasing block beginning at rank `l` starts at `n-(l+k)`. -/
theorem rev_interiorBridgeBlockIndex {n l k : ℕ} (h : l+k ≤ n)
    (hn : n-(l+k)+k ≤ n) (i : Fin k) :
    (interiorBridgeBlockIndex hn i.rev).val.rev = (⟨l + i.val, by omega⟩ : Fin n) := by
  apply Fin.ext
  simp only [interiorBridgeBlockIndex, Equiv.coe_fn_mk, Fin.val_rev]
  omega

/-- Reversal exchanges the increasing finite block with the decreasing
block in the receiving Gibbs formulation. -/
theorem rev_mem_interiorBridgeBlock_iff {n l k : ℕ} (h : l+k ≤ n) (i : Fin n) :
    i.rev ∈ interiorBridgeBlock n (n-(l+k)) k ↔ l ≤ i.val ∧ i.val < l+k := by
  simp only [interiorBridgeBlock, mem_ofPred_eq, Fin.val_rev]
  omega

/-- Strict avoidance only uses positivity of the existing walls. This
version applies also to a finite row embedded with a zero tail. -/
theorem glGibbsStrictAvoidance_iff_of_walls_pos (p : Path UpsilonPlus)
    (l k : ℕ) (a b : Time)
    (hL : ∀ t : Window a b, 0 < (p t.val).val.1 (l+k))
    (hU : 0 < l → ∀ t : Window a b, 0 < (p t.val).val.1 (l-1)) (q : BridgePaths a b k) :
    bridgeStrictAvoidance (glGibbsWall p (l+k) a b)
      (if l = 0 then none else some (glGibbsWall p (l-1) a b)) q ↔ q ∈ avoiding p l k a b := by
  constructor
  · intro h t
    refine ⟨fun i j hij => h.1 i j hij t, ?_, ?_⟩
    · intro i hl
      rw [← glGibbsWall_apply (hU hl) t]
      exact h.2.2 _ (ite_eq_right_iff.mpr fun he => (hl.ne' he).elim) i t
    · intro i
      rw [← glGibbsWall_apply hL t]
      exact h.2.1 i t
  · intro h
    refine ⟨fun i j hij t => (h t).1 hij, ?_, ?_⟩
    · intro i t
      rw [glGibbsWall_apply hL t]
      exact (h t).2.2 i
    · intro u hu i t
      by_cases hl : l = 0
      · rw [ite_eq_left hl] at hu
        contradiction
      · rw [ite_eq_right hl] at hu
        rw [← Option.some.inj hu, glGibbsWall_apply (hU (Nat.pos_of_ne_zero hl)) t]
        exact (h t).2.1 i (Nat.pos_of_ne_zero hl)

end GLNSpde
