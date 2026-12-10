module

public import GLNSpde.Finite.LogInteriorBridgeSource

/-! Ordered selected blocks and the nearest exterior walls in Definition
2.11. Log rows here are increasing, so the left index supplies the lower
wall and the right index supplies the upper wall. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal
namespace GLNSpde
open Draft

def interiorBridgeBlock (n l k : ℕ) : Set (Fin n) :=
  {i | l ≤ i.val ∧ i.val < l + k}

/-- Full row ordering after resampling a consecutive block is equivalent to
ordering within that block and avoidance of its two nearest exterior walls.
At the two extreme indices the corresponding wall condition is absent. -/
theorem strictMono_resampled_block_iff {n l k : ℕ} (hlk : l + k ≤ n)
    (y z : Fin n → ℝ) (hy : StrictMono y)
    (hz : ∀ i, i ∉ interiorBridgeBlock n l k → z i = y i) :
    StrictMono z ↔
      StrictMono (fun i : interiorBridgeBlock n l k => z i.val) ∧
      (∀ (hl : 0 < l) (i : interiorBridgeBlock n l k),
        y ⟨l - 1, by omega⟩ < z i.val) ∧
      (∀ (hr : l + k < n) (i : interiorBridgeBlock n l k),
        z i.val < y ⟨l + k, hr⟩) := by
  constructor
  · intro h
    refine ⟨h.comp (fun i j hij => hij), ?_, ?_⟩
    · intro hl i
      have hb : (⟨l - 1, by omega⟩ : Fin n) ∉ interiorBridgeBlock n l k := by
        change ¬(l ≤ l - 1 ∧ l - 1 < l + k)
        omega
      rw [← hz _ hb]
      apply h
      have hi := i.property
      change l ≤ i.val.val ∧ i.val.val < l + k at hi
      change l - 1 < i.val.val
      omega
    · intro hr i
      have hb : (⟨l + k, hr⟩ : Fin n) ∉ interiorBridgeBlock n l k := by
        change ¬(l ≤ l + k ∧ l + k < l + k)
        omega
      rw [← hz _ hb]
      apply h
      exact i.property.2
  · rintro ⟨hS, hL, hR⟩ i j hij
    by_cases hi : i ∈ interiorBridgeBlock n l k
    · by_cases hj : j ∈ interiorBridgeBlock n l k
      · exact hS (show (⟨i, hi⟩ : interiorBridgeBlock n l k) <
          (⟨j, hj⟩ : interiorBridgeBlock n l k) from hij)
      · have hi' : l ≤ i.val ∧ i.val < l + k := hi
        have hj' : ¬(l ≤ j.val ∧ j.val < l + k) := hj
        have hrj : l + k ≤ j.val := by omega
        have hr : l + k < n := hrj.trans_lt j.isLt
        rw [hz j hj]
        exact (hR hr ⟨i, hi⟩).trans_le (hy.monotone (show (⟨l + k, hr⟩ : Fin n) ≤ j from hrj))
    · by_cases hj : j ∈ interiorBridgeBlock n l k
      · have hi' : ¬(l ≤ i.val ∧ i.val < l + k) := hi
        have hj' : l ≤ j.val ∧ j.val < l + k := hj
        have hil : i.val < l := by omega
        have hl : 0 < l := (Nat.zero_le i.val).trans_lt hil
        rw [hz i hi]
        exact (hy.monotone (show i ≤ (⟨l - 1, by omega⟩ : Fin n) by
          change i.val ≤ l - 1
          omega)).trans_lt (hL hl ⟨j, hj⟩)
      · rw [hz i hi, hz j hj]
        exact hy hij

/-- The two wall inequalities in the finite source event, written in the
increasing log-coordinate convention. -/
def interiorGLBridgeBlockAvoidance {n l k : ℕ} (hlk : l + k ≤ n)
    (θ : ℝ) (x : Fin n → ℝ) (a b : Time) :
    Set ((Fin n → Path ℝ) × (interiorBridgeBlock n l k → Path ℝ)) :=
  {q | ∀ t : Window a b,
    StrictMono (fun i : interiorBridgeBlock n l k =>
      interiorGLBridgeReconstruction θ x (interiorBridgeBlock n l k) a q t.val i.val) ∧
    (∀ (hl : 0 < l) (i : interiorBridgeBlock n l k),
      interiorGLRowFromBrownian θ x q.1 t.val ⟨l - 1, by omega⟩ <
        interiorGLBridgeReconstruction θ x (interiorBridgeBlock n l k) a q t.val i.val) ∧
    (∀ (hr : l + k < n) (i : interiorBridgeBlock n l k),
      interiorGLBridgeReconstruction θ x (interiorBridgeBlock n l k) a q t.val i.val <
        interiorGLRowFromBrownian θ x q.1 t.val ⟨l + k, hr⟩)}

theorem interiorGLRowFromBrownian_erased_unselected (θ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (S : Set (Fin n)) (a b : Time) (p : Fin n → Path ℝ) (i : Fin n) (hi : i ∉ S) (t : Time) :
    interiorGLRowFromBrownian θ x (interiorBridgeErasedRow S a b p) t i =
      interiorGLRowFromBrownian θ x p t i := by
  simp [interiorGLRowFromBrownian, interiorBridgeErasedRow, hi]

theorem interiorGLBridgeReconstruction_unselected (θ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (S : Set (Fin n)) (a : Time) (q : (Fin n → Path ℝ) × (S → Path ℝ))
    (i : Fin n) (hi : i ∉ S) (t : Time) :
    interiorGLBridgeReconstruction θ x S a q t i = interiorGLRowFromBrownian θ x q.1 t i := by
  simp [interiorGLBridgeReconstruction, interiorGLRowFromBrownian, interiorBridgeReconstructRow, hi]

/-- For an ordered exterior realization, the full-row local event is
exactly the selected-block event between its nearest exterior walls. -/
theorem interiorGLBridgeLocalSurvival_iff_block {n l k : ℕ} (hlk : l + k ≤ n)
    (θ : ℝ) (x : Fin n → ℝ) (a b : Time) (p : Fin n → Path ℝ)
    (hstrict : ∀ t ∈ Icc a b, StrictMono (interiorGLRowFromBrownian θ x p t))
    (r : interiorBridgeBlock n l k → Path ℝ) :
    (interiorBridgeErasedRow (interiorBridgeBlock n l k) a b p, r) ∈
        interiorGLBridgeLocalSurvival θ x (interiorBridgeBlock n l k) a b ↔
      (interiorBridgeErasedRow (interiorBridgeBlock n l k) a b p, r) ∈
        interiorGLBridgeBlockAvoidance hlk θ x a b := by
  let S := interiorBridgeBlock n l k
  let q := (interiorBridgeErasedRow S a b p, r)
  have hrow (t : Window a b) :
      StrictMono (interiorGLBridgeReconstruction θ x S a q t.val) ↔
        StrictMono (fun i : S => interiorGLBridgeReconstruction θ x S a q t.val i.val) ∧
        (∀ (hl : 0 < l) (i : S),
          interiorGLRowFromBrownian θ x q.1 t.val ⟨l - 1, by omega⟩ <
            interiorGLBridgeReconstruction θ x S a q t.val i.val) ∧
        (∀ (hr : l + k < n) (i : S),
          interiorGLBridgeReconstruction θ x S a q t.val i.val <
            interiorGLRowFromBrownian θ x q.1 t.val ⟨l + k, hr⟩) := by
    have he (i : Fin n) (hi : i ∉ S) :
        interiorGLBridgeReconstruction θ x S a q t.val i =
          interiorGLRowFromBrownian θ x p t.val i := by
      rw [interiorGLBridgeReconstruction_unselected θ x S a q i hi]
      exact interiorGLRowFromBrownian_erased_unselected θ x S a b p i hi t.val
    have h := strictMono_resampled_block_iff hlk (interiorGLRowFromBrownian θ x p t.val)
      (interiorGLBridgeReconstruction θ x S a q t.val) (hstrict t.val t.property) he
    have hL (hl : 0 < l) :
        interiorGLRowFromBrownian θ x p t.val ⟨l - 1, by omega⟩ =
          interiorGLRowFromBrownian θ x q.1 t.val ⟨l - 1, by omega⟩ := by
      symm
      apply interiorGLRowFromBrownian_erased_unselected
      change ¬(l ≤ l - 1 ∧ l - 1 < l + k)
      omega
    have hR (hr : l + k < n) :
        interiorGLRowFromBrownian θ x p t.val ⟨l + k, hr⟩ =
          interiorGLRowFromBrownian θ x q.1 t.val ⟨l + k, hr⟩ := by
      symm
      apply interiorGLRowFromBrownian_erased_unselected
      change ¬(l ≤ l + k ∧ l + k < l + k)
      omega
    refine h.trans ?_
    constructor
    · rintro ⟨hS, hlow, hupp⟩
      refine ⟨hS, ?_, ?_⟩
      · intro hl i
        rw [← hL hl]
        exact hlow hl i
      · intro hr i
        rw [← hR hr]
        exact hupp hr i
    · rintro ⟨hS, hlow, hupp⟩
      refine ⟨hS, ?_, ?_⟩
      · intro hl i
        rw [hL hl]
        exact hlow hl i
      · intro hr i
        rw [hR hr]
        exact hupp hr i
  change (∀ t ∈ Icc a b, StrictMono (interiorGLBridgeReconstruction θ x S a q t)) ↔ _
  constructor
  · intro h t
    exact (hrow t).mp (h t.val t.property)
  · intro h t ht
    exact (hrow ⟨t, ht⟩).mpr (h ⟨t, ht⟩)

/-- The finite Doob law resamples each consecutive selected block between
its nearest two exterior walls. -/
theorem constructedLogDoobMeasure_interior_block_condExp {n l k : ℕ} (hlk : l + k ≤ n)
    (θ : ℝ) (x : StrictY n) {a b H : Time} (hab : a < b) (hbH : b ≤ H)
    (f : LogRowPath n → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ p, ‖f p‖ ≤ C) :
    let S := interiorBridgeBlock n l k
    let X := constructedInteriorBridgeExterior S a b
    let Y := constructedInteriorBridgeResidual S a b
    let Q := constructedLogDoobMeasure θ x H
    let μ := (constructedLogBrownianMeasure n).map Y
    Q[fun ω => f (constructedIndependentLogBrownianPath θ x.val ω) |
      MeasurableSpace.comap (constructedInteriorLogExterior θ x.val S a b) inferInstance] =ᵐ[Q]
        fun ω => ∫ r, f (interiorGLBridgeReconstruction θ x.val S a (X ω, r))
          ∂((μ {r | (X ω, r) ∈ interiorGLBridgeBlockAvoidance hlk θ x.val a b})⁻¹ •
            μ.restrict {r | (X ω, r) ∈ interiorGLBridgeBlockAvoidance hlk θ x.val a b}) := by
  dsimp only
  filter_upwards [constructedLogDoobMeasure_interior_local_condExp θ x
    (interiorBridgeBlock n l k) hab hbH f hf C hC,
    constructedLogDoobMeasure_ae_strictMono θ x H] with ω hω hstrict
  have he : {r | (constructedInteriorBridgeExterior (interiorBridgeBlock n l k) a b ω, r) ∈
        interiorGLBridgeLocalSurvival θ x.val (interiorBridgeBlock n l k) a b} =
      {r | (constructedInteriorBridgeExterior (interiorBridgeBlock n l k) a b ω, r) ∈
        interiorGLBridgeBlockAvoidance hlk θ x.val a b} := by
    ext r
    exact interiorGLBridgeLocalSurvival_iff_block hlk θ x.val a b
      (fun i => constructedLogDriverPath n i ω)
      (fun t ht => hstrict t (ht.2.trans hbH)) r
  rw [← he]
  exact hω

/-- The source nearest-wall conditioning event has positive reference
probability for almost every actual exterior realization. -/
theorem constructedLogDoobMeasure_interior_block_survival_nonzero {n l k : ℕ}
    (hlk : l + k ≤ n) (θ : ℝ) (x : StrictY n)
    {a b H : Time} (hab : a < b) (hbH : b ≤ H) :
    let S := interiorBridgeBlock n l k
    let X := constructedInteriorBridgeExterior S a b
    let μ := (constructedLogBrownianMeasure n).map (constructedInteriorBridgeResidual S a b)
    ∀ᵐ ω ∂constructedLogDoobMeasure θ x H,
      μ {r | (X ω, r) ∈ interiorGLBridgeBlockAvoidance hlk θ x.val a b} ≠ 0 := by
  dsimp only
  filter_upwards [ae_of_ae_map
    (measurable_constructedInteriorBridgeExterior (interiorBridgeBlock n l k) a b).aemeasurable
    (constructedLogDoobMeasure_interior_local_survival_nonzero θ x
      (interiorBridgeBlock n l k) hab hbH),
    constructedLogDoobMeasure_ae_strictMono θ x H] with ω hpos hstrict
  have he : {r | (constructedInteriorBridgeExterior (interiorBridgeBlock n l k) a b ω, r) ∈
        interiorGLBridgeLocalSurvival θ x.val (interiorBridgeBlock n l k) a b} =
      {r | (constructedInteriorBridgeExterior (interiorBridgeBlock n l k) a b ω, r) ∈
        interiorGLBridgeBlockAvoidance hlk θ x.val a b} := by
    ext r
    exact interiorGLBridgeLocalSurvival_iff_block hlk θ x.val a b
      (fun i => constructedLogDriverPath n i ω)
      (fun t ht => hstrict t (ht.2.trans hbH)) r
  rwa [← he]

end GLNSpde
