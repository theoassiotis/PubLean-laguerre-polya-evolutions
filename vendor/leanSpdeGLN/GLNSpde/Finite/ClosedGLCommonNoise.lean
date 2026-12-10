module

public import GLNSpde.Finite.ClosedFiniteSDE

/-! Prescribed-driver realizations on the full finite closed chamber. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Stochastic
open scoped NNReal Classical

namespace GLNSpde
open Draft

variable {n : ℕ} {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration Time m} {B : Fin n → Ω → Path ℝ}

/-- The retained physical Brownian drivers, reversed to increasing log order. -/
def glPrefixLogDrivers (x : WPlus n) (B : Fin n → Ω → Path ℝ) :
    Fin (glPositiveRank x) → Ω → Path ℝ :=
  fun i => B (Fin.castLE (glPositiveRank_le x) i.rev)

theorem isBrownianFamily_glPrefixLogDrivers (hB : isBrownianFamily P F B)
    (x : WPlus n) : isBrownianFamily P F (glPrefixLogDrivers x B) :=
  isBrownianFamily_reverse (isBrownianFamily_precomp hB _ (Fin.castLE_injective _))

/-- Continuous path readout with deterministic initial rank. The original
Brownian drivers of the retained prefix keep the same physical labels. -/
def closedGLBrownianPath (θ : ℝ) (x : WPlus n) (B : Fin n → Ω → Path ℝ)
    (ω : Ω) : Path (WPlus n) :=
  glZeroExtendPath (glPositiveRank_le x)
    (positiveFiniteBrownianPath θ (glPositivePrefix x) (glPrefixLogDrivers x B) ω)

theorem measurable_closedGLBrownianPath (hB : ∀ i, Measurable (B i)) (θ : ℝ) (x : WPlus n) :
    Measurable (closedGLBrownianPath θ x B) :=
  (continuous_glZeroExtendPath _).measurable.comp
    (measurable_positiveFiniteBrownianPath (fun i => hB (Fin.castLE _ i.rev)) _ _)

@[simp] theorem closedGLBrownianPath_initial (θ : ℝ) (x : WPlus n)
    (B : Fin n → Ω → Path ℝ) (ω : Ω) : closedGLBrownianPath θ x B ω 0 = x := by
  change glZeroExtendRow (glPositiveRank_le x)
    (positiveFiniteBrownianPath θ (glPositivePrefix x) (glPrefixLogDrivers x B) ω 0) = x
  rw [positiveFiniteBrownianPath_initial, glZeroExtend_positivePrefix]

/-- Noise set on which the path readout equals its causal evaluation at
every time. Its definition allows arbitrary singular starts and rank zero. -/
def closedGLBrownianGoodSet (θ : ℝ) (x : WPlus n) (B : Fin n → Ω → Path ℝ) : Set Ω :=
  let a := (closedPositiveLogHomeomorph (glPositiveRank x)).symm (glPositivePrefix x)
  jointBrownianLogPath (glPrefixLogDrivers x B) ⁻¹' closedLogNoiseSet θ a.val a.property

theorem measurableSet_closedGLBrownianGoodSet (hB : ∀ i, Measurable (B i)) (θ : ℝ)
    (x : WPlus n) : MeasurableSet (closedGLBrownianGoodSet θ x B) :=
  (closedLogNoiseSet_measurable _ _ _).preimage
    (measurable_jointBrownianLogPath (fun i => hB (Fin.castLE _ i.rev)))

theorem closedGLBrownianGoodSet_pullback {Ω' : Type} (f : Ω' → Ω) (θ : ℝ)
    (x : WPlus n) (B : Fin n → Ω → Path ℝ) :
    closedGLBrownianGoodSet θ x (fun i ω => B i (f ω)) =
      f ⁻¹' closedGLBrownianGoodSet θ x B := rfl

variable [IsProbabilityMeasure P]

theorem closedGLBrownianGoodSet_full (hB : isBrownianFamily P F B) (θ : ℝ) (x : WPlus n) :
    ∀ᵐ ω ∂P, ω ∈ closedGLBrownianGoodSet θ x B :=
  jointBrownianLogPath_closedLogNoiseSet_ae (isBrownianFamily_glPrefixLogDrivers hB x) θ _

theorem closedGLBrownianPath_law (hB : isBrownianFamily P F B) (θ : ℝ) (x : WPlus n) :
    P.map (closedGLBrownianPath θ x B) = (closedGLFiniteLaw θ x : Measure (Path (WPlus n))) := by
  let h := glPositiveRank_le x
  have hP := measurable_positiveFiniteBrownianPath (isBrownianFamily_glPrefixLogDrivers hB x).1
    θ (glPositivePrefix x)
  change P.map (glZeroExtendPath h ∘ positiveFiniteBrownianPath θ (glPositivePrefix x)
    (glPrefixLogDrivers x B)) = _
  rw [← Measure.map_map (continuous_glZeroExtendPath h).measurable hP,
    positiveFiniteBrownianPath_law (isBrownianFamily_glPrefixLogDrivers hB x) θ]
  rfl

set_option maxHeartbeats 800000 in
/-- On a trace contained in the good noise set, the closed path readout
solves the original dyadic equation with the specified physical drivers.
A zero-tail coordinate has zero drift and diffusion. -/
theorem closedGLBrownianPath_equation (hB : isBrownianFamily P F B)
    (θ : ℝ) (x : WPlus n) (hgood : ∀ ω, ω ∈ closedGLBrownianGoodSet θ x B) :
    (∀ t, Measurable[F t] (fun ω => closedGLBrownianPath θ x B ω t)) ∧
    (∀ᵐ ω ∂P, ∀ (i : Fin n) (t : ℝ),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (closedGLBrownianPath θ x B ω r.toNNReal).val i)
        volume 0 t) ∧
    ∀ i t, TendstoInMeasure P
      (fun k => itoSum (fun u ω => (closedGLBrownianPath θ x B ω u).val i) (fun u ω => B i ω u) t k)
      atTop (fun ω => (closedGLBrownianPath θ x B ω t).val i -
        (closedGLBrownianPath θ x B ω 0).val i -
        timeIntegral (fun u => glFiniteDrift θ (closedGLBrownianPath θ x B ω u).val i) t) := by
  let r := glPositiveRank x
  let h := glPositiveRank_le x
  let a := glPositivePrefix x
  let C := glPrefixLogDrivers x B
  let X := positiveFiniteBrownianPath θ a C
  let Y := closedGLBrownianPath θ x B
  obtain ⟨hXa, hXi, hXI⟩ :=
    positiveFiniteBrownianPath_equation (isBrownianFamily_glPrefixLogDrivers hB x) θ a hgood
  have hd (i : Fin n) (t : Time) (ω : Ω) :
      glFiniteDrift θ (Y ω t).val i =
        if hi : i.val < r then glFiniteDrift θ (X ω t).val ⟨i.val, hi⟩ else 0 :=
    glFiniteDrift_zeroExtend θ h _ i
  refine ⟨fun t => (continuous_glZeroExtendRow h).measurable.comp (hXa t), ?_, ?_⟩
  · filter_upwards [hXi] with ω hi i t
    change IntervalIntegrable (fun u : ℝ => glFiniteDrift θ (Y ω u.toNNReal).val i) volume 0 t
    simp only [hd]
    split
    · exact hi _ t
    · exact intervalIntegrable_const
  · intro i t
    by_cases hi : i.val < r
    · let j : Fin r := ⟨i.val, hi⟩
      have he : Fin.castLE h j = i := Fin.ext rfl
      have hX (s : Time) (ω : Ω) : (Y ω s).val i = (X ω s).val j := by
        rw [← he]
        exact glZeroExtendRow_prefix h _ j
      have hDrift (s : Time) (ω : Ω) : glFiniteDrift θ (Y ω s).val i =
          glFiniteDrift θ (X ω s).val j := (hd _ _ _).trans (dite_eq_left hi)
      have hCeq : C j.rev = B i := by
        change B (Fin.castLE h j.rev.rev) = _
        rw [Fin.rev_rev, he]
      change TendstoInMeasure P (fun k => itoSum (fun u ω => (Y ω u).val i)
          (fun u ω => B i ω u) t k) atTop
        (fun ω => (Y ω t).val i - (Y ω 0).val i -
          timeIntegral (fun u => glFiniteDrift θ (Y ω u).val i) t)
      simp_rw [hX, hDrift]
      have hk := hXI j t
      change TendstoInMeasure P (fun k => itoSum (fun u ω => (X ω u).val j)
          (fun u ω => C j.rev ω u) t k) atTop
        (fun ω => (X ω t).val j - (X ω 0).val j -
          timeIntegral (fun u => glFiniteDrift θ (X ω u).val j) t) at hk
      rwa [hCeq] at hk
    · have hY (s : Time) (ω : Ω) : (Y ω s).val i = 0 :=
        glZeroExtendRow_tail h _ i (Nat.le_of_not_gt hi)
      have hD (s : Time) (ω : Ω) : glFiniteDrift θ (Y ω s).val i = 0 :=
        (hd _ _ _).trans (dite_eq_right hi)
      change TendstoInMeasure P (fun k => itoSum (fun u ω => (Y ω u).val i)
          (fun u ω => B i ω u) t k) atTop
        (fun ω => (Y ω t).val i - (Y ω 0).val i -
          timeIntegral (fun u => glFiniteDrift θ (Y ω u).val i) t)
      have hZ (k : ℕ) : itoSum (fun _ _ => 0) (fun u ω => B i ω u) t k = (fun _ => 0) := by
        funext ω
        simp [itoSum]
      simp only [hY, hD, hZ, timeIntegral, intervalIntegral.integral_zero, sub_self]
      exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (ae_of_all _ fun _ => tendsto_const_nhds)

end GLNSpde
