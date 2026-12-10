module

public import GLNSpde.Finite.LogBridgeTangency

/-! The scalar null-tangency result in the original bridge time window,
for either deterministic wall. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GLNSpde
open Draft

/-- Continuous margins that stay nonnegative but touch zero. -/
def bridgeWindowTouchesZero {a b : Time} : Set C(Window a b, ℝ) :=
  {p | (∀ t, 0 ≤ p t) ∧ ∃ t, p t = 0}

/-- Add the left endpoint to elapsed bridge time. -/
def bridgeElapsedToWindow {a b : Time} (hab : a ≤ b) (u : Window 0 (b-a)) : Window a b :=
  ⟨a + u.val, le_add_of_nonneg_right bot_le,
    (add_le_add_right u.property.2 a).trans_eq (add_tsub_cancel_of_le hab)⟩

theorem continuous_bridgeElapsedToWindow {a b : Time} (hab : a ≤ b) :
    Continuous (bridgeElapsedToWindow hab) :=
  (continuous_const.add continuous_subtype_val).subtype_mk _

theorem surjective_bridgeElapsedToWindow {a b : Time} (hab : a ≤ b) :
    Function.Surjective (bridgeElapsedToWindow hab) := by
  intro t
  refine ⟨⟨t.val-a, bot_le, tsub_le_tsub_right t.property.2 a⟩, Subtype.ext ?_⟩
  exact add_tsub_cancel_of_le t.property.1

theorem bridgeWindowTouchesZero_iff_comp_elapsed {a b : Time} (hab : a ≤ b)
    (p : C(Window a b, ℝ)) :
    p ∈ bridgeWindowTouchesZero ↔
      p.comp ⟨bridgeElapsedToWindow hab, continuous_bridgeElapsedToWindow hab⟩ ∈
        bridgeTouchesZero := by
  change ((∀ t : Window a b, 0 ≤ p t) ∧ ∃ t : Window a b, p t = 0) ↔
    ((∀ u : Window 0 (b-a), 0 ≤ p (bridgeElapsedToWindow hab u)) ∧
      ∃ u : Window 0 (b-a), p (bridgeElapsedToWindow hab u) = 0)
  exact ⟨fun h => ⟨fun u => h.1 _, (surjective_bridgeElapsedToWindow hab).exists.mp h.2⟩,
    fun h => ⟨(surjective_bridgeElapsedToWindow hab).forall.mpr h.1,
      (surjective_bridgeElapsedToWindow hab).exists.mpr h.2⟩⟩

theorem measurableSet_bridgeWindowTouchesZero {a b : Time} (hab : a ≤ b) :
    MeasurableSet (bridgeWindowTouchesZero (a := a) (b := b)) := by
  have he : bridgeWindowTouchesZero (a := a) (b := b) =
      (fun p : C(Window a b, ℝ) => p.comp
        ⟨bridgeElapsedToWindow hab, continuous_bridgeElapsedToWindow hab⟩) ⁻¹' bridgeTouchesZero := by
    ext p
    exact bridgeWindowTouchesZero_iff_comp_elapsed hab p
  rw [he]
  exact (measurableSet_bridgeTouchesZero _).preimage
    (ContinuousMap.continuous_precomp ⟨_, continuous_bridgeElapsedToWindow hab⟩).measurable

private theorem bridgeFraction_elapsed {a b : Time} (hab : a ≤ b)
    (u : Window 0 (b-a)) :
    bridgeFraction a b (bridgeElapsedToWindow hab u) = (u.val : ℝ) / ((b-a : Time) : ℝ) := by
  simp [bridgeFraction, bridgeElapsedToWindow, NNReal.coe_sub hab]

private theorem brownianBridge_elapsed {a b : Time} (hab : a ≤ b) (x y : ℝ)
    (p : Path ℝ) (u : Window 0 (b-a)) :
    brownianBridge a b x y p (bridgeElapsedToWindow hab u) =
      x + (u.val : ℝ) / ((b-a : Time) : ℝ) * (y-x) +
        brownianBridgeResidual (b-a) (id : Path ℝ → Path ℝ) u.val p := by
  unfold brownianBridge
  change _ + bridgeFraction a b (bridgeElapsedToWindow hab u) * _ +
      p (a + u.val - a) - bridgeFraction a b (bridgeElapsedToWindow hab u) * _ = _
  rw [bridgeFraction_elapsed hab, add_tsub_cancel_left]
  simp only [brownianBridgeResidual, min_eq_left u.property.2, id_eq]
  ring

private def bridgeAffineWindow (a b : Time) (x y : ℝ) : C(Window a b, ℝ) :=
  ⟨fun t => x + bridgeFraction a b t * (y-x), by unfold bridgeFraction; fun_prop⟩

private theorem bridgeAffineWindow_left {a b : Time} (hab : a < b) (x y : ℝ) :
    bridgeAffineWindow a b x y ⟨a, le_rfl, hab.le⟩ = x := by
  change x + (((a : ℝ)-a)/((b : ℝ)-a))*(y-x) = x
  simp

private theorem bridgeAffineWindow_right {a b : Time} (hab : a < b) (x y : ℝ) :
    bridgeAffineWindow a b x y ⟨b, hab.le, le_rfl⟩ = y := by
  have hd : (b : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.ne')
  change x + (((b : ℝ)-a)/((b : ℝ)-a))*(y-x) = y
  rw [div_self hd]
  ring

/-- An actual unit Brownian bridge above any deterministic continuous
lower wall has zero probability of touching it without crossing. -/
theorem brownianBridge_lowerWall_tangency_null {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B) {a b : Time}
    (hab : a < b) (x y : ℝ) (wall : C(Window a b, ℝ))
    (hx : wall ⟨a, le_rfl, hab.le⟩ < x) (hy : wall ⟨b, hab.le, le_rfl⟩ < y) :
    P {ω | brownianBridge a b x y (B ω) - wall ∈ bridgeWindowTouchesZero} = 0 := by
  let E : C(Window 0 (b-a), Window a b) :=
    ⟨bridgeElapsedToWindow hab.le, continuous_bridgeElapsedToWindow hab.le⟩
  let g := (bridgeAffineWindow a b x y - wall).comp E
  have h0 : E ⟨0, bot_le, bot_le⟩ = ⟨a, le_rfl, hab.le⟩ := Subtype.ext (add_zero a)
  have h1 : E ⟨b-a, bot_le, le_rfl⟩ = ⟨b, hab.le, le_rfl⟩ :=
    Subtype.ext (add_tsub_cancel_of_le hab.le)
  have hg0 : 0 < g ⟨0, bot_le, bot_le⟩ := by
    change 0 < (bridgeAffineWindow a b x y) (E _) - wall (E _)
    rw [h0, bridgeAffineWindow_left hab]
    exact sub_pos.mpr hx
  have hg1 : 0 < g ⟨b-a, bot_le, le_rfl⟩ := by
    change 0 < (bridgeAffineWindow a b x y) (E _) - wall (E _)
    rw [h1, bridgeAffineWindow_right hab]
    exact sub_pos.mpr hy
  have h := brownianBridgeResidual_tangency_null hB hBm (tsub_pos_of_lt hab)
    (show (0 : ℝ) < 1 from zero_lt_one) g hg0 hg1
  convert h using 2
  ext ω
  change (brownianBridge a b x y (B ω) - wall) ∈ bridgeWindowTouchesZero ↔ _
  rw [bridgeWindowTouchesZero_iff_comp_elapsed hab.le]
  let q : C(Window 0 (b-a), ℝ) :=
    ⟨fun t => g t + 1 * brownianBridgeResidual (b-a) B t.val ω, by
      have hR : Continuous (fun t : Window 0 (b-a) => brownianBridgeResidual (b-a) B t.val ω) :=
        (brownianBridgeResidualPath (b-a) B ω).continuous.comp continuous_subtype_val
      fun_prop⟩
  change (brownianBridge a b x y (B ω) - wall).comp E ∈ bridgeTouchesZero ↔ q ∈ bridgeTouchesZero
  suffices he : (brownianBridge a b x y (B ω) - wall).comp E = q by rw [he]
  ext u
  change brownianBridge a b x y (B ω) (bridgeElapsedToWindow hab.le u) - wall (E u) =
    ((bridgeAffineWindow a b x y) (E u) - wall (E u)) +
      1 * brownianBridgeResidual (b-a) B u.val ω
  rw [brownianBridge_elapsed hab.le]
  change x + (u.val : ℝ) / ((b-a : Time) : ℝ) * (y-x) +
      brownianBridgeResidual (b-a) B u.val ω - wall (E u) =
    (x + bridgeFraction a b (bridgeElapsedToWindow hab.le u) * (y-x) - wall (E u)) +
      1 * brownianBridgeResidual (b-a) B u.val ω
  rw [bridgeFraction_elapsed hab.le]
  ring

/-- The upper-wall version follows by reflecting the same standard
Brownian path and its two prescribed bridge endpoints. -/
theorem brownianBridge_upperWall_tangency_null {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B) {a b : Time}
    (hab : a < b) (x y : ℝ) (wall : C(Window a b, ℝ))
    (hx : x < wall ⟨a, le_rfl, hab.le⟩) (hy : y < wall ⟨b, hab.le, le_rfl⟩) :
    P {ω | wall - brownianBridge a b x y (B ω) ∈ bridgeWindowTouchesZero} = 0 := by
  let B' (ω : Ω) := -B ω
  have hB' : IsBrownianReal (fun t ω => B' ω t) P := hB.neg
  have hBm' : Measurable B' := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ((ContinuousMap.measurable_eval u).comp hBm).neg
  have h := brownianBridge_lowerWall_tangency_null hB' hBm' hab (-x) (-y) (-wall)
    (neg_lt_neg hx) (neg_lt_neg hy)
  convert h using 2
  ext ω
  change (wall - brownianBridge a b x y (B ω)) ∈ bridgeWindowTouchesZero ↔
    (brownianBridge a b (-x) (-y) (B' ω) - (-wall)) ∈ bridgeWindowTouchesZero
  have he : wall - brownianBridge a b x y (B ω) =
      brownianBridge a b (-x) (-y) (B' ω) - (-wall) := by
    ext t
    change wall t - (x + bridgeFraction a b t * (y-x) + B ω (t.val-a) -
      bridgeFraction a b t * B ω (b-a)) =
      -x + bridgeFraction a b t * (-y - -x) + -(B ω (t.val-a)) -
        bridgeFraction a b t * -(B ω (b-a)) - -(wall t)
    ring
  rw [he]

end GLNSpde
