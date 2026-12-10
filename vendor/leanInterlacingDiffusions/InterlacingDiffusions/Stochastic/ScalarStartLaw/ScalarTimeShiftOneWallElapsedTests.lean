module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PathLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Preserve conditional test identities under stopped-measurable upper
time approximation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Fixed-time conditional integrals determine the integrals at a measurable
time parameter, provided both tests converge under upper time rounding. -/
theorem integral_eq_of_measurable_elapsed_time
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {m₀ : MeasurableSpace Ω} (hm : m₀ ≤ m)
    (Y Z : ℝ≥0 → Ω → ℝ)
    (hY : @Measurable (ℝ≥0 × Ω) ℝ (MeasurableSpace.prod inferInstance m) _
      (fun p => Y p.1 p.2))
    (hZ : @Measurable (ℝ≥0 × Ω) ℝ (MeasurableSpace.prod inferInstance m) _
      (fun p => Z p.1 p.2))
    (C : ℝ) (hYb : ∀ v ω, ‖Y v ω‖ ≤ C) (hZb : ∀ v ω, ‖Z v ω‖ ≤ C)
    (hYc : ∀ᵐ ω ∂P, ∀ v, Tendsto (fun n => Y (upwardTimeGrid n v) ω) atTop (𝓝 (Y v ω)))
    (hZc : ∀ᵐ ω ∂P, ∀ v, Tendsto (fun n => Z (upwardTimeGrid n v) ω) atTop (𝓝 (Z v ω)))
    (hFix : ∀ v {D : Set Ω}, MeasurableSet[m₀] D → (∫ ω in D, Y v ω ∂P) = ∫ ω in D, Z v ω ∂P)
    (q : Ω → ℝ≥0) (hq : Measurable[m₀] q) {A : Set Ω} (hA : MeasurableSet[m₀] A) :
    (∫ ω in A, Y (q ω) ω ∂P) = ∫ ω in A, Z (q ω) ω ∂P := by
  let qn (n : ℕ) (ω : Ω) := upwardTimeGrid n (q ω)
  have hGrid (n : ℕ) : Measurable (upwardTimeGrid n) := by
    apply measurable_of_Iic
    intro v
    have he : upwardTimeGrid n ⁻¹' Iic v =
        Iic ((Nat.floor (v*((n : ℝ≥0)+1)) : ℝ≥0)/((n : ℝ≥0)+1)) :=
      Set.ext (fun s => upwardTimeGrid_le_iff n s v)
    rw [he]
    exact measurableSet_Iic
  have hqn (n : ℕ) : Measurable[m₀] (qn n) := (hGrid n).comp hq
  have hqnm (n : ℕ) : @Measurable Ω ℝ≥0 m _ (qn n) := (hqn n).mono hm le_rfl
  have hmId : @Measurable Ω Ω m m id := measurable_id
  have hYm (n : ℕ) : @Measurable Ω ℝ m _ (fun ω => Y (qn n ω) ω) :=
    hY.comp ((hqnm n).prodMk hmId)
  have hZm (n : ℕ) : @Measurable Ω ℝ m _ (fun ω => Z (qn n ω) ω) :=
    hZ.comp ((hqnm n).prodMk hmId)
  have hStep (n : ℕ) : (∫ ω in A, Y (qn n ω) ω ∂P) = ∫ ω in A, Z (qn n ω) ω ∂P := by
    let J := Set.range (qn n)
    have hCnt : Countable J := by
      apply Set.Countable.to_subtype
      apply (countable_range (fun j : ℕ => (j : ℝ≥0)/((n : ℝ≥0)+1))).mono
      rintro _ ⟨ω,rfl⟩
      exact ⟨Nat.ceil (((n : ℝ≥0)+1)*q ω),rfl⟩
    let : Countable J := hCnt
    let D (j : J) := A ∩ {ω | qn n ω = j.val}
    have hD (j : J) : MeasurableSet[m₀] (D j) :=
      hA.inter (hqn n (measurableSet_singleton j.val))
    have hDm (j : J) := hm _ (hD j)
    have hDis : Pairwise (Disjoint on D) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro ω hi hj
      exact hij (Subtype.ext (hi.2.symm.trans hj.2))
    have hUnion : ⋃ j, D j = A := by
      ext ω
      simp only [mem_iUnion,D,mem_inter_iff,mem_ofPred_eq]
      exact ⟨fun ⟨_,ha,_⟩ => ha,fun ha => ⟨⟨qn n ω,mem_range_self ω⟩,ha,rfl⟩⟩
    have hYi : Integrable (fun ω => Y (qn n ω) ω) P :=
      (integrable_const C).mono' (hYm n).aestronglyMeasurable
        (Eventually.of_forall fun ω => hYb (qn n ω) ω)
    have hZi : Integrable (fun ω => Z (qn n ω) ω) P :=
      (integrable_const C).mono' (hZm n).aestronglyMeasurable
        (Eventually.of_forall fun ω => hZb (qn n ω) ω)
    rw [← hUnion,integral_iUnion hDm hDis hYi.integrableOn,integral_iUnion hDm hDis hZi.integrableOn]
    apply tsum_congr
    intro j
    calc
      _ = ∫ ω in D j, Y j.val ω ∂P := by
        apply setIntegral_congr_fun (hDm j)
        intro ω hω
        exact congrArg (fun v => Y v ω) (show qn n ω = j.val from hω.2)
      _ = ∫ ω in D j, Z j.val ω ∂P := hFix j.val (hD j)
      _ = _ := by
        apply setIntegral_congr_fun (hDm j)
        intro ω hω
        exact congrArg (fun v => Z v ω) (show qn n ω = j.val from hω.2).symm
  have hL := tendsto_integral_of_dominated_convergence (μ := P.restrict A) (fun _ => C)
    (fun n => (hYm n).aestronglyMeasurable) (integrable_const C)
    (fun n => Eventually.of_forall (fun ω => hYb (qn n ω) ω))
    (ae_restrict_of_ae (hYc.mono fun ω h => h (q ω)))
  have hR := tendsto_integral_of_dominated_convergence (μ := P.restrict A) (fun _ => C)
    (fun n => (hZm n).aestronglyMeasurable) (integrable_const C)
    (fun n => Eventually.of_forall (fun ω => hZb (qn n ω) ω))
    (ae_restrict_of_ae (hZc.mono fun ω h => h (q ω)))
  exact tendsto_nhds_unique hL (hR.congr fun n => (hStep n).symm)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
