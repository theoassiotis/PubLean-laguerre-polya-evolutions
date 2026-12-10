module

public import InterlacingDiffusions.Reflection.LowerBarrier
import Mathlib.Tactic

/-! Path uniqueness for the corrected deterministic two-wall Skorokhod conditions
on p49 of arXiv:1607.07182v3. This proves no existence theorem and no stochastic
equation. Individual regulators are not asserted unique when the walls meet. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace InterlacingDiffusions.Reflection

/-- An actual continuous path and continuous increasing regulators, with their
actual Stieltjes measures satisfying the corrected contact conditions. -/
structure TwoWallSolution (z l r : C(ℝ≥0, ℝ)) where
  path : C(ℝ≥0, ℝ)
  lowerPush : StieltjesFunction ℝ≥0
  upperPush : StieltjesFunction ℝ≥0
  continuous_lower : Continuous lowerPush
  continuous_upper : Continuous upperPush
  lower_zero : lowerPush 0 = 0
  upper_zero : upperPush 0 = 0
  decomposition : ∀ t, path t = z t + lowerPush t - upperPush t
  lower_bound : ∀ t, l t ≤ path t
  upper_bound : ∀ t, path t ≤ r t
  lower_contact : lowerPush.measure {t | l t < path t} = 0
  upper_contact : upperPush.measure {t | path t < r t} = 0

theorem stieltjes_eq_of_measure_Ioc_zero (k : StieltjesFunction ℝ≥0)
    {a b : ℝ≥0} (hab : a ≤ b) (h : k.measure (Ioc a b) = 0) : k a = k b := by
  rw [k.measure_Ioc, ENNReal.ofReal_eq_zero] at h
  have hm := k.mono hab
  linarith

theorem TwoWallSolution.path_zero {z l r : C(ℝ≥0, ℝ)} (S : TwoWallSolution z l r) :
    S.path 0 = z 0 := by
  simp [S.decomposition, S.lower_zero, S.upper_zero]

private theorem path_le_of_solutions {z l r : C(ℝ≥0, ℝ)}
    (S T : TwoWallSolution z l r) (t : ℝ≥0) : S.path t ≤ T.path t := by
  by_contra h
  have hpos : T.path t < S.path t := lt_of_not_ge h
  let A : Set ℝ≥0 := Icc 0 t ∩ {u | S.path u ≤ T.path u}
  have hclosed : IsClosed {u | S.path u ≤ T.path u} :=
    isClosed_le S.path.continuous T.path.continuous
  have hcompact : IsCompact A := isCompact_Icc.inter_right hclosed
  have hnonempty : A.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le⟩,
    by change S.path 0 ≤ T.path 0; rw [S.path_zero, T.path_zero]⟩⟩
  obtain ⟨a, ha, hgreatest⟩ := hcompact.exists_isGreatest hnonempty
  have hat : a ≤ t := ha.1.2
  have hgap : ∀ u ∈ Ioc a t, T.path u < S.path u := by
    intro u hu
    by_contra hlt
    have huA : u ∈ A := ⟨⟨zero_le, hu.2⟩, le_of_not_gt hlt⟩
    exact (not_le_of_gt hu.1) (hgreatest huA)
  have hL : S.lowerPush a = S.lowerPush t := by
    apply stieltjes_eq_of_measure_Ioc_zero _ hat
    apply measure_mono_null (t := {u | l u < S.path u}) _ S.lower_contact
    intro u hu
    exact (T.lower_bound u).trans_lt (hgap u hu)
  have hU : T.upperPush a = T.upperPush t := by
    apply stieltjes_eq_of_measure_Ioc_zero _ hat
    apply measure_mono_null (t := {u | T.path u < r u}) _ T.upper_contact
    intro u hu
    exact (hgap u hu).trans_le (S.upper_bound u)
  have hLm := T.lowerPush.mono hat
  have hUm := S.upperPush.mono hat
  have hstart : S.path a ≤ T.path a := ha.2
  rw [S.decomposition, T.decomposition] at hpos hstart
  linarith

/-- The reflected path is unique for a fixed input and fixed continuous walls.
No strict separation of the walls is needed for path (net-regulator) uniqueness. -/
theorem TwoWallSolution.path_unique {z l r : C(ℝ≥0, ℝ)}
    (S T : TwoWallSolution z l r) : S.path = T.path := by
  ext t
  exact le_antisymm (path_le_of_solutions S T t) (path_le_of_solutions T S t)

theorem TwoWallSolution.net_unique {z l r : C(ℝ≥0, ℝ)}
    (S T : TwoWallSolution z l r) (t : ℝ≥0) :
    S.lowerPush t - S.upperPush t = T.lowerPush t - T.upperPush t := by
  have h := congrArg (fun f : C(ℝ≥0, ℝ) => f t) (S.path_unique T)
  rw [S.decomposition, T.decomposition] at h
  linarith

/-- The signed correction, with the corrected lower-minus-upper convention. -/
def TwoWallSolution.net {z l r : C(ℝ≥0, ℝ)} (S : TwoWallSolution z l r)
    (t : ℝ≥0) : ℝ := S.lowerPush t - S.upperPush t

private theorem net_sub_le_of_input_lower_bound {z z' l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : TwoWallSolution z' l r)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0)
    (hinput : ∀ u, u ≤ t → -ε ≤ z u - z' u) :
    S.net t - T.net t ≤ ε := by
  by_contra h
  have hpos : ε < S.net t - T.net t := lt_of_not_ge h
  have hc : Continuous (fun u => S.net u - T.net u) :=
    (S.continuous_lower.sub S.continuous_upper).sub
      (T.continuous_lower.sub T.continuous_upper)
  let A : Set ℝ≥0 := Icc 0 t ∩ {u | S.net u - T.net u ≤ ε}
  have hcompact : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  have hnonempty : A.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le⟩, by
    simpa [TwoWallSolution.net, S.lower_zero, S.upper_zero,
      T.lower_zero, T.upper_zero] using hε⟩⟩
  obtain ⟨a, ha, hgreatest⟩ := hcompact.exists_isGreatest hnonempty
  have hat : a ≤ t := ha.1.2
  have hgap : ∀ u ∈ Ioc a t, T.path u < S.path u := by
    intro u hu
    have hnet : ε < S.net u - T.net u := by
      by_contra hlt
      have huA : u ∈ A := ⟨⟨zero_le, hu.2⟩, le_of_not_gt hlt⟩
      exact (not_le_of_gt hu.1) (hgreatest huA)
    have hi := hinput u hu.2
    rw [S.decomposition, T.decomposition]
    dsimp [TwoWallSolution.net] at hnet
    linarith
  have hL : S.lowerPush a = S.lowerPush t := by
    apply stieltjes_eq_of_measure_Ioc_zero _ hat
    apply measure_mono_null (t := {u | l u < S.path u}) _ S.lower_contact
    intro u hu
    exact (T.lower_bound u).trans_lt (hgap u hu)
  have hU : T.upperPush a = T.upperPush t := by
    apply stieltjes_eq_of_measure_Ioc_zero _ hat
    apply measure_mono_null (t := {u | T.path u < r u}) _ T.upper_contact
    intro u hu
    exact (hgap u hu).trans_le (S.upper_bound u)
  have hLm := T.lowerPush.mono hat
  have hUm := S.upperPush.mono hat
  have hstart : S.net a - T.net a ≤ ε := ha.2
  dsimp [TwoWallSolution.net] at hstart hpos
  linarith

/-- Prefix uniform stability for the net regulator, for fixed walls. -/
theorem TwoWallSolution.net_stability {z z' l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : TwoWallSolution z' l r)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0)
    (hinput : ∀ u, u ≤ t → |z u - z' u| ≤ ε) :
    |S.net t - T.net t| ≤ ε := by
  apply abs_le.mpr
  constructor
  · have h := net_sub_le_of_input_lower_bound T S hε t (fun u hu => by
      have hi := (abs_le.mp (hinput u hu)).2
      linarith)
    linarith
  · exact net_sub_le_of_input_lower_bound S T hε t
      (fun u hu => (abs_le.mp (hinput u hu)).1)

/-- The deterministic fixed-wall Skorokhod path map is 2-Lipschitz on prefixes,
whenever the supplied solutions exist. -/
theorem TwoWallSolution.path_stability {z z' l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : TwoWallSolution z' l r)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ≥0)
    (hinput : ∀ u, u ≤ t → |z u - z' u| ≤ ε) :
    |S.path t - T.path t| ≤ 2 * ε := by
  have hn := S.net_stability T hε t hinput
  have hi := hinput t le_rfl
  have heq : S.path t - T.path t = (z t - z' t) + (S.net t - T.net t) := by
    rw [S.decomposition, T.decomposition]
    dsimp [TwoWallSolution.net]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith)

end InterlacingDiffusions.Reflection
