module

public import GLNSpde.Finite.LogBridgePairTangency
public import Mathlib.Probability.Independence.Basic

/-! Null boundary margins for the finite product bridge reference law
of Propositions 2.15 and 2.16. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace GLNSpde
open Draft

private theorem measurable_bridgeMargin {Ω : Type} [MeasurableSpace Ω] {a b : Time}
    {F G : Ω → C(Window a b, ℝ)} (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun ω => F ω - G ω) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((ContinuousMap.measurable_eval t).comp hF).sub
    ((ContinuousMap.measurable_eval t).comp hG)

/-- All pair margins and the margins for the observed walls avoid a
noncrossing tangency. Omitting the upper wall gives the top-block case. -/
def bridgeTangencyFree {a b : Time} {k : ℕ} (lower : C(Window a b, ℝ))
    (upper : Option C(Window a b, ℝ)) (q : BridgePaths a b k) : Prop :=
  (∀ i j, i < j → q i - q j ∉ bridgeWindowTouchesZero) ∧
  (∀ i, q i - lower ∉ bridgeWindowTouchesZero) ∧
  (∀ u, upper = some u → ∀ i, u - q i ∉ bridgeWindowTouchesZero)

theorem measurableSet_bridgeTangencyFree {a b : Time} {k : ℕ} (hab : a ≤ b)
    (lower : C(Window a b, ℝ)) (upper : Option C(Window a b, ℝ)) :
    MeasurableSet {q : BridgePaths a b k | bridgeTangencyFree lower upper q} := by
  have hT := measurableSet_bridgeWindowTouchesZero hab
  have h₁ : MeasurableSet {q : BridgePaths a b k | ∀ i j, i < j →
      q i - q j ∉ bridgeWindowTouchesZero} := by
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i < j
    · simp only [hij, forall_const]
      exact (hT.preimage (measurable_bridgeMargin (measurable_pi_apply i) (measurable_pi_apply j))).compl
    · simp [hij]
  have h₂ : MeasurableSet {q : BridgePaths a b k | ∀ i, q i - lower ∉ bridgeWindowTouchesZero} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (hT.preimage (measurable_bridgeMargin (measurable_pi_apply i) measurable_const)).compl
  cases upper with
  | none =>
    convert h₁.inter h₂ using 1
    ext q
    simp [bridgeTangencyFree]
  | some u =>
    have h₃ : MeasurableSet {q : BridgePaths a b k | ∀ i, u - q i ∉ bridgeWindowTouchesZero} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        (hT.preimage (measurable_bridgeMargin measurable_const (measurable_pi_apply i))).compl
    convert h₁.inter (h₂.inter h₃) using 1
    ext q
    simp [bridgeTangencyFree]

/-- The independent product bridge law has no tangencies to the
moving walls or among mutually avoiding curves at strict endpoints. -/
theorem bridges_tangencyFree_ae (W : ProbabilityMeasure (Path ℝ))
    (hW : IsBrownianReal (fun t p => p t) (W : Measure (Path ℝ)))
    {a b : Time} (hab : a < b) {k : ℕ} (x y : Fin k → ℝ)
    (hx : StrictAnti x) (hy : StrictAnti y) (lower : C(Window a b, ℝ))
    (upper : Option C(Window a b, ℝ))
    (hL : ∀ i, lower ⟨a, le_rfl, hab.le⟩ < x i ∧ lower ⟨b, hab.le, le_rfl⟩ < y i)
    (hU : ∀ u, upper = some u → ∀ i,
      x i < u ⟨a, le_rfl, hab.le⟩ ∧ y i < u ⟨b, hab.le, le_rfl⟩) :
    ∀ᵐ q ∂bridges W a b x y, bridgeTangencyFree lower upper q := by
  let μ := (W : Measure (Path ℝ))
  let P := Measure.pi (fun _ : Fin k => μ)
  let A (p : Fin k → Path ℝ) (i : Fin k) := brownianBridge a b (x i) (y i) (p i)
  have hA : Measurable A := Measurable.of_eval fun i =>
    (continuous_brownianBridge_path a b (x i) (y i)).measurable.comp (measurable_pi_apply i)
  change ∀ᵐ q ∂P.map A, bridgeTangencyFree lower upper q
  rw [ae_map_iff hA.aemeasurable (measurableSet_bridgeTangencyFree hab.le lower upper)]
  have hpair (i j : Fin k) : ∀ᵐ p ∂P, i < j → A p i - A p j ∉ bridgeWindowTouchesZero := by
    by_cases hij : i < j
    · simp only [hij, forall_const]
      let E : Set (Path ℝ × Path ℝ) :=
        {p | brownianBridge a b (x i) (y i) p.1 - brownianBridge a b (x j) (y j) p.2 ∈
          bridgeWindowTouchesZero}
      have hE : MeasurableSet E := (measurableSet_bridgeWindowTouchesZero hab.le).preimage
        (measurable_bridgeMargin
          ((continuous_brownianBridge_path a b (x i) (y i)).measurable.comp measurable_fst)
          ((continuous_brownianBridge_path a b (x j) (y j)).measurable.comp measurable_snd))
      have hM (i : Fin k) : P.map (fun p => p i) = μ :=
        (measurePreserving_eval (fun _ : Fin k => μ) i).map_eq
      have hind : iIndepFun (fun (i : Fin k) (p : Fin k → Path ℝ) => p i) P :=
        iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
      have hmeas : Measurable (fun p : Fin k → Path ℝ => (p i, p j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      have hmap : P.map (fun p => (p i, p j)) = μ.prod μ := by
        rw [(hind.indepFun hij.ne).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
          (measurable_pi_apply j).aemeasurable, hM, hM]
      have hz := brownianBridge_pair_tangency_null W hW hab (hx hij) (hy hij)
      change μ.prod μ E = 0 at hz
      rw [← hmap, Measure.map_apply hmeas hE] at hz
      apply ae_iff.mpr
      convert hz using 2
      ext p
      exact not_not
    · exact ae_of_all _ fun _ h => (hij h).elim
  have hcmp (i : Fin k) (u : C(Window a b, ℝ)) (upperWall : Bool) :
      (μ {p | (if upperWall then u - brownianBridge a b (x i) (y i) p
        else brownianBridge a b (x i) (y i) p - u) ∈ bridgeWindowTouchesZero} = 0) →
      ∀ᵐ p ∂P, (if upperWall then u - A p i else A p i - u) ∉ bridgeWindowTouchesZero := by
    intro h
    let M : Path ℝ → C(Window a b, ℝ) := fun p =>
      if upperWall then u - brownianBridge a b (x i) (y i) p else brownianBridge a b (x i) (y i) p - u
    have hM : Measurable M := by
      cases upperWall
      · exact measurable_bridgeMargin (continuous_brownianBridge_path a b (x i) (y i)).measurable measurable_const
      · exact measurable_bridgeMargin measurable_const (continuous_brownianBridge_path a b (x i) (y i)).measurable
    let E := M ⁻¹' bridgeWindowTouchesZero
    have hE : MeasurableSet E := (measurableSet_bridgeWindowTouchesZero hab.le).preimage hM
    change μ E = 0 at h
    rw [← (measurePreserving_eval (fun _ : Fin k => μ) i).map_eq,
      Measure.map_apply (measurable_pi_apply i) hE] at h
    apply ae_iff.mpr
    convert h using 2
    ext p
    exact not_not
  have hl (i : Fin k) : ∀ᵐ p ∂P, A p i - lower ∉ bridgeWindowTouchesZero :=
    hcmp i lower false (brownianBridge_lowerWall_tangency_null (B := id) hW measurable_id hab
      (x i) (y i) lower (hL i).1 (hL i).2)
  have hU' (u : C(Window a b, ℝ)) (hu : upper = some u) (i : Fin k) :
      ∀ᵐ p ∂P, u - A p i ∉ bridgeWindowTouchesZero :=
    hcmp i u true (brownianBridge_upperWall_tangency_null (B := id) hW measurable_id hab
      (x i) (y i) u (hU u hu i).1 (hU u hu i).2)
  cases upper with
  | none =>
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hpair i), ae_all_iff.mpr hl] with p hp hpl
    exact ⟨hp, hpl, fun _ hu => nomatch hu⟩
  | some u =>
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hpair i), ae_all_iff.mpr hl,
      ae_all_iff.mpr (hU' u rfl)] with p hp hpl hpu
    exact ⟨hp, hpl, fun _ hu => Option.some.inj hu ▸ hpu⟩

end GLNSpde
