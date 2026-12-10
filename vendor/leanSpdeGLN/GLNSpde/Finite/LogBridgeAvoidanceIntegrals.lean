module

public import GLNSpde.Finite.LogBridgeAvoidanceStability
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Passing the unnormalized avoiding-bridge integrals to the limit.
The normalized kernel needs positive avoidance probability. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace GLNSpde
open Draft

private theorem isOpen_bridgePositive {a b : Time} :
    IsOpen {p : C(Window a b, ℝ) | ∀ t, 0 < p t} := by
  convert ContinuousMap.isOpen_setOfPred_mapsTo
    (isCompact_univ : IsCompact (univ : Set (Window a b))) (isOpen_Ioi (a := (0 : ℝ))) using 1
  ext p
  simp [mapsTo_univ_iff]

/-- Strict avoidance is open in the whole finite block for fixed continuous walls. -/
theorem isOpen_bridgeStrictAvoidance {a b : Time} {k : ℕ} (l : C(Window a b, ℝ))
    (u : Option C(Window a b, ℝ)) :
    IsOpen {q : BridgePaths a b k | bridgeStrictAvoidance l u q} := by
  have h₁ : IsOpen {q : BridgePaths a b k | ∀ i j, i < j → ∀ t, q j t < q i t} := by
    rw [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    rw [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    by_cases hij : i < j
    · simp only [hij, forall_const]
      have h : Continuous (fun q : BridgePaths a b k => q i - q j) :=
        (continuous_apply i).sub (continuous_apply j)
      convert (isOpen_bridgePositive (a := a) (b := b)).preimage h using 1
      ext p
      simp [sub_pos]
    · simp [hij]
  have h₂ : IsOpen {q : BridgePaths a b k | ∀ i t, l t < q i t} := by
    rw [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    have h : Continuous (fun q : BridgePaths a b k => q i - l) :=
      (continuous_apply i).sub continuous_const
    convert (isOpen_bridgePositive (a := a) (b := b)).preimage h using 1
    ext p
    simp [sub_pos]
  cases u with
  | none =>
    convert h₁.inter h₂ using 1
    ext q
    simp [bridgeStrictAvoidance]
  | some u =>
    have h₃ : IsOpen {q : BridgePaths a b k | ∀ i t, q i t < u t} := by
      rw [ofPred_forall]
      apply isOpen_iInter_of_finite
      intro i
      have h : Continuous (fun q : BridgePaths a b k => u - q i) :=
        continuous_const.sub (continuous_apply i)
      convert (isOpen_bridgePositive (a := a) (b := b)).preimage h using 1
      ext p
      simp [sub_pos]
    convert h₁.inter (h₂.inter h₃) using 1
    ext q
    simp [bridgeStrictAvoidance]

private def bridgeWienerBlock {a b : Time} {k : ℕ} (x y : Fin k → ℝ)
    (p : Fin k → Path ℝ) : BridgePaths a b k :=
  fun i => brownianBridge a b (x i) (y i) (p i)

private theorem measurable_bridgeWienerBlock {a b : Time} {k : ℕ} (x y : Fin k → ℝ) :
    Measurable (bridgeWienerBlock (a := a) (b := b) x y) :=
  Measurable.of_eval fun i =>
    (continuous_brownianBridge_path a b (x i) (y i)).measurable.comp (measurable_pi_apply i)

private theorem tendsto_bridgeWienerBlock {a b : Time} {k : ℕ}
    {xN yN : ℕ → Fin k → ℝ} {x y : Fin k → ℝ}
    (hx : Tendsto xN atTop (𝓝 x)) (hy : Tendsto yN atTop (𝓝 y))
    (p : Fin k → Path ℝ) :
    Tendsto (fun n => bridgeWienerBlock (a := a) (b := b) (xN n) (yN n) p)
      atTop (𝓝 (bridgeWienerBlock (a := a) (b := b) x y p)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hxi : Tendsto (fun n => xN n i) atTop (𝓝 (x i)) :=
    ((continuous_apply i).tendsto x).comp hx
  have hyi : Tendsto (fun n => yN n i) atTop (𝓝 (y i)) :=
    ((continuous_apply i).tendsto y).comp hy
  exact ((continuous_brownianBridge_data a b).tendsto ((x i, y i), p i)).comp
    ((hxi.prodMk_nhds hyi).prodMk_nhds tendsto_const_nhds)

/-- The unnormalized avoiding-bridge integrals converge as both
endpoints and the continuous walls converge. The upper-wall option is
either absent throughout or present throughout. -/
theorem tendsto_bridgeStrictAvoidance_integral
    (W : ProbabilityMeasure (Path ℝ)) (hW : IsBrownianReal (fun t p => p t) (W : Measure (Path ℝ)))
    {a b : Time} (hab : a < b) {k : ℕ} {xN yN : ℕ → Fin k → ℝ} {x y : Fin k → ℝ}
    (hx : Tendsto xN atTop (𝓝 x)) (hy : Tendsto yN atTop (𝓝 y))
    (hsx : StrictAnti x) (hsy : StrictAnti y)
    {lN : ℕ → C(Window a b, ℝ)} {l : C(Window a b, ℝ)}
    (hl : Tendsto lN atTop (𝓝 l)) {uN : ℕ → Option C(Window a b, ℝ)}
    {u : Option C(Window a b, ℝ)}
    (hu : (u = none ∧ ∀ n, uN n = none) ∨
      ∃ (vN : ℕ → C(Window a b, ℝ)) (v : C(Window a b, ℝ)),
        u = some v ∧ (∀ n, uN n = some (vN n)) ∧ Tendsto vN atTop (𝓝 v))
    (hL : ∀ i, l ⟨a, le_rfl, hab.le⟩ < x i ∧ l ⟨b, hab.le, le_rfl⟩ < y i)
    (hU : ∀ v, u = some v → ∀ i, x i < v ⟨a, le_rfl, hab.le⟩ ∧ y i < v ⟨b, hab.le, le_rfl⟩)
    (F : BridgePaths a b k → ℝ) (hF : Continuous F) (hFm : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ q, |F q| ≤ C) :
    Tendsto (fun n => ∫ q in {q | bridgeStrictAvoidance (lN n) (uN n) q},
      F q ∂bridges W a b (xN n) (yN n)) atTop
      (𝓝 (∫ q in {q | bridgeStrictAvoidance l u q}, F q ∂bridges W a b x y)) := by
  classical
  let P := Measure.pi (fun _ : Fin k => (W : Measure (Path ℝ)))
  let A (x' y' : Fin k → ℝ) := bridgeWienerBlock (a := a) (b := b) x' y'
  let E (l' : C(Window a b, ℝ)) (u' : Option C(Window a b, ℝ)) :=
    {q : BridgePaths a b k | bridgeStrictAvoidance l' u' q}
  have hE (l' : C(Window a b, ℝ)) (u' : Option C(Window a b, ℝ)) : MeasurableSet (E l' u') :=
    (isOpen_bridgeStrictAvoidance l' u').measurableSet
  have hrewrite (x' y' : Fin k → ℝ) (l' : C(Window a b, ℝ)) (u' : Option C(Window a b, ℝ)) :
      (∫ q in E l' u', F q ∂bridges W a b x' y') =
        ∫ p, (E l' u').indicator F (A x' y' p) ∂P := by
    rw [← integral_indicator (hE l' u')]
    change ∫ q, (E l' u').indicator F q ∂P.map (A x' y') = _
    exact integral_map (measurable_bridgeWienerBlock x' y').aemeasurable
      (hFm.indicator (hE l' u')).aestronglyMeasurable
  change Tendsto (fun n => ∫ q in E (lN n) (uN n), F q ∂bridges W a b (xN n) (yN n))
    atTop (𝓝 (∫ q in E l u, F q ∂bridges W a b x y))
  simp only [hrewrite]
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    exact ((hFm.indicator (hE (lN n) (uN n))).comp
      (measurable_bridgeWienerBlock (xN n) (yN n))).aestronglyMeasurable
  · exact integrable_const C
  · intro n
    refine ae_of_all _ fun p => ?_
    by_cases hp : A (xN n) (yN n) p ∈ E (lN n) (uN n)
    · rw [indicator_of_mem hp, Real.norm_eq_abs]
      exact hbound _
    · rw [indicator_of_notMem hp, norm_zero]
      exact hC
  · have hf := bridges_tangencyFree_ae W hW hab x y hsx hsy l u hL hU
    change ∀ᵐ q ∂P.map (A x y), bridgeTangencyFree l u q at hf
    have hf' := (ae_map_iff (measurable_bridgeWienerBlock x y).aemeasurable
      (measurableSet_bridgeTangencyFree hab.le l u)).mp hf
    filter_upwards [hf'] with p hp
    have hq := tendsto_bridgeWienerBlock (a := a) (b := b) hx hy p
    have hstab : ∀ᶠ n in atTop, A (xN n) (yN n) p ∈ E (lN n) (uN n) ↔ A x y p ∈ E l u := by
      rcases hu with ⟨hu, huN⟩ | ⟨vN, v, hu, huN, hv⟩
      · simpa only [E, mem_ofPred_eq, hu, huN] using
          eventually_bridgeStrictAvoidance_iff_of_tendsto_lower hq hl (hu ▸ hp)
      · simpa only [E, mem_ofPred_eq, hu, huN] using
          eventually_bridgeStrictAvoidance_iff_of_tendsto_twoWalls hq hl hv (hu ▸ hp)
    by_cases he : A x y p ∈ E l u
    · rw [indicator_of_mem he]
      apply ((hF.tendsto _).comp hq).congr'
      exact hstab.mono fun _ hn => (indicator_of_mem (hn.mpr he) F).symm
    · rw [indicator_of_notMem he]
      apply tendsto_const_nhds.congr'
      exact hstab.mono fun _ hn => (indicator_of_notMem (fun h => he (hn.mp h)) F).symm

/-- The conditional bridge integrals converge whenever the limiting
avoidance event has positive probability. This keeps positivity explicit. -/
theorem tendsto_condBridgeStrictAvoidance_integral
    (W : ProbabilityMeasure (Path ℝ)) (hW : IsBrownianReal (fun t p => p t) (W : Measure (Path ℝ)))
    {a b : Time} (hab : a < b) {k : ℕ} {xN yN : ℕ → Fin k → ℝ} {x y : Fin k → ℝ}
    (hx : Tendsto xN atTop (𝓝 x)) (hy : Tendsto yN atTop (𝓝 y))
    (hsx : StrictAnti x) (hsy : StrictAnti y)
    {lN : ℕ → C(Window a b, ℝ)} {l : C(Window a b, ℝ)}
    (hl : Tendsto lN atTop (𝓝 l)) {uN : ℕ → Option C(Window a b, ℝ)}
    {u : Option C(Window a b, ℝ)}
    (hu : (u = none ∧ ∀ n, uN n = none) ∨
      ∃ (vN : ℕ → C(Window a b, ℝ)) (v : C(Window a b, ℝ)),
        u = some v ∧ (∀ n, uN n = some (vN n)) ∧ Tendsto vN atTop (𝓝 v))
    (hL : ∀ i, l ⟨a, le_rfl, hab.le⟩ < x i ∧ l ⟨b, hab.le, le_rfl⟩ < y i)
    (hU : ∀ v, u = some v → ∀ i, x i < v ⟨a, le_rfl, hab.le⟩ ∧ y i < v ⟨b, hab.le, le_rfl⟩)
    (hpos : bridges W a b x y {q | bridgeStrictAvoidance l u q} ≠ 0)
    (F : BridgePaths a b k → ℝ) (hF : Continuous F) (hFm : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ q, |F q| ≤ C) :
    Tendsto (fun n => ∫ q, F q ∂cond (bridges W a b (xN n) (yN n))
      {q | bridgeStrictAvoidance (lN n) (uN n) q}) atTop
      (𝓝 (∫ q, F q ∂cond (bridges W a b x y) {q | bridgeStrictAvoidance l u q})) := by
  have hN := tendsto_bridgeStrictAvoidance_integral W hW hab hx hy hsx hsy hl hu hL hU
    F hF hFm hC hbound
  have hD := tendsto_bridgeStrictAvoidance_integral W hW hab hx hy hsx hsy hl hu hL hU
    (fun _ => (1 : ℝ)) continuous_const measurable_const
    (show (0 : ℝ) ≤ 1 from zero_le_one) (fun _ => by simp)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hD
  let : IsFiniteMeasure (bridges W a b x y) := by
    unfold bridges
    infer_instance
  have hne : (bridges W a b x y).real {q | bridgeStrictAvoidance l u q} ≠ 0 := by
    change ((bridges W a b x y) {q | bridgeStrictAvoidance l u q}).toReal ≠ 0
    exact ENNReal.toReal_ne_zero.mpr ⟨hpos, measure_ne_top _ _⟩
  simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  exact (hD.inv₀ hne).mul hN

end GLNSpde
