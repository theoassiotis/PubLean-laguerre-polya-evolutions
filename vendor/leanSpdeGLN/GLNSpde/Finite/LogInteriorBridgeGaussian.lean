module

public import GLNSpde.Finite.LogBrownianBridgeVector

/-! Arbitrary deterministic-window Brownian residuals and their independence
from all exterior coordinates. These are the unconditioned inputs for the
finite Gibbs resampling argument in Proposition 2.13. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GLNSpde
open Draft MatrixBougerol.FiniteBrownianFiltration

/-- Elapsed-window evaluation clipped at the right endpoint. -/
def interiorBridgeTime (a b u : Time) : Time := min (a + u) b

/-- Affine fraction measured from the left endpoint of the window. -/
def interiorBridgeFraction (a b u : Time) : ℝ :=
  ((interiorBridgeTime a b u : Time) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))

/-- Centered residual on an arbitrary window, in elapsed time coordinates. -/
def interiorBridgeResidual {Ω : Type} (a b : Time) (B : Ω → Path ℝ)
    (u : Time) (ω : Ω) : ℝ :=
  B ω (interiorBridgeTime a b u) - B ω a -
    interiorBridgeFraction a b u * (B ω b - B ω a)

/-- Compact-open path version of the residual. -/
def interiorBridgeResidualPath {Ω : Type} (a b : Time) (B : Ω → Path ℝ)
    (ω : Ω) : Path ℝ :=
  ⟨fun u => interiorBridgeResidual a b B u ω, by
    unfold interiorBridgeResidual interiorBridgeFraction interiorBridgeTime
    exact (((B ω).continuous.comp ((continuous_const.add continuous_id).min
      continuous_const)).sub continuous_const).sub
        ((((NNReal.continuous_coe.comp ((continuous_const.add continuous_id).min
          continuous_const)).sub continuous_const).div_const _).mul continuous_const)⟩

theorem measurable_interiorBridgeResidualPath {Ω : Type} [MeasurableSpace Ω]
    (a b : Time) {B : Ω → Path ℝ} (hB : Measurable B) :
    Measurable (interiorBridgeResidualPath a b B) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (((ContinuousMap.measurable_eval _).comp hB).sub
    ((ContinuousMap.measurable_eval _).comp hB)).sub
      (measurable_const.mul (((ContinuousMap.measurable_eval _).comp hB).sub
        ((ContinuousMap.measurable_eval _).comp hB)))

/-- Full exterior index set, with both window endpoints retained. -/
abbrev InteriorBridgeExterior {ι : Type} (S : Set ι) (a b : Time) :=
  {q : ι × Time // ¬ (q.1 ∈ S ∧ a < q.2 ∧ q.2 < b)}

def interiorBridgeExterior {ι Ω : Type} (S : Set ι) (a b : Time)
    (B : ι → Ω → Path ℝ) (ω : Ω) (q : InteriorBridgeExterior S a b) : ℝ :=
  B q.val.1 ω q.val.2

theorem interiorBridgeTime_mem {a b : Time} (hab : a ≤ b) (u : Time) :
    interiorBridgeTime a b u ∈ Icc a b :=
  ⟨le_min (le_add_of_nonneg_right bot_le) hab, min_le_right _ _⟩

@[simp] theorem interiorBridgeResidual_zero {Ω : Type} {a b : Time} (hab : a ≤ b)
    (B : Ω → Path ℝ) (ω : Ω) : interiorBridgeResidual a b B 0 ω = 0 := by
  simp [interiorBridgeResidual, interiorBridgeFraction, interiorBridgeTime, min_eq_left hab]

theorem interiorBridgeResidual_of_ge {Ω : Type} {a b : Time} (hab : a < b)
    (B : Ω → Path ℝ) (ω : Ω) {u : Time} (hu : b - a ≤ u) :
    interiorBridgeResidual a b B u ω = 0 := by
  have hb : b ≤ a + u := by
    have h : b ≤ u + a := (tsub_le_iff_right).mp hu
    simpa only [add_comm] using h
  have hd : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.ne')
  simp [interiorBridgeResidual, interiorBridgeFraction, interiorBridgeTime, min_eq_right hb, hd]

theorem interiorBridgeResidual_reconstruction {Ω : Type} {a b : Time}
    (B : Ω → Path ℝ) (ω : Ω) {t : Time} (ht : t ∈ Icc a b) :
    B ω t = B ω a + ((t : ℝ) - a) / ((b : ℝ) - a) * (B ω b - B ω a) +
      interiorBridgeResidual a b B (t - a) ω := by
  unfold interiorBridgeResidual interiorBridgeFraction interiorBridgeTime
  rw [add_tsub_cancel_of_le ht.1, min_eq_left ht.2]
  ring

private theorem raw_paths_independent {ι Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ι → Ω → Path ℝ} (hpaths : iIndepFun B P) :
    iIndepFun (fun i ω t => B i ω t) P :=
  hpaths.comp (fun _ p t => p t)
    (fun _ => Measurable.of_eval fun t => ContinuousMap.measurable_eval t)

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → Ω → Path ℝ}

omit [IsProbabilityMeasure P] in
/-- Joint Gaussianity of all selected residual evaluations and all exterior
evaluations, including the unresampled coordinates at interior times. -/
theorem interiorBridgeExterior_isGaussianProcess
    (hB : ∀ i, IsBrownianReal (fun t ω => B i ω t) P)
    (hpaths : iIndepFun B P) (S : Set ι) (a b : Time) :
    IsGaussianProcess (Sum.elim
      (fun p : S × Time => interiorBridgeResidual a b (B p.1.val) p.2)
      (fun q : InteriorBridgeExterior S a b => fun ω => B q.val.1 ω q.val.2)) P := by
  have hG := driver_isGaussianProcess (fun i => (hB i).toIsPreBrownianReal)
    (raw_paths_independent hpaths)
  apply hG.of_isGaussianProcess
  rintro (⟨i, u⟩ | q)
  · let K : Finset (ι × Time) := {(i.val, interiorBridgeTime a b u), (i.val, a), (i.val, b)}
    refine ⟨K,
      { toFun z := z ⟨(i.val, interiorBridgeTime a b u), by simp [K]⟩ -
          z ⟨(i.val, a), by simp [K]⟩ - interiorBridgeFraction a b u *
            (z ⟨(i.val, b), by simp [K]⟩ - z ⟨(i.val, a), by simp [K]⟩)
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, ?_⟩
    intro ω
    rfl
  · refine ⟨{q.val}, ContinuousLinearMap.proj (R := ℝ)
      (⟨q.val, by simp⟩ : ({q.val} : Finset (ι × Time))), ?_⟩
    intro ω
    rfl

/-- The bridge residual has zero covariance against every exterior
Brownian evaluation. -/
theorem interiorBridgeResidual_covariance_exterior
    (hB : ∀ i, IsBrownianReal (fun t ω => B i ω t) P)
    (hpaths : iIndepFun B P) {S : Set ι} {a b : Time} (hab : a < b)
    (i : S) (u : Time) (q : InteriorBridgeExterior S a b) :
    cov[interiorBridgeResidual a b (B i.val) u, (fun ω => B q.val.1 ω q.val.2); P] = 0 := by
  have hG := driver_isGaussianProcess (fun i => (hB i).toIsPreBrownianReal)
    (raw_paths_independent hpaths)
  have hp (i : ι) (t : Time) : MemLp (fun ω => B i ω t) 2 P :=
    (hG.hasGaussianLaw_eval (i, t)).memLp_two
  change cov[(fun ω => (B i.val ω (interiorBridgeTime a b u) - B i.val ω a) -
    interiorBridgeFraction a b u * (B i.val ω b - B i.val ω a)),
    (fun ω => B q.val.1 ω q.val.2); P] = 0
  have h₁ : MemLp (fun ω => B i.val ω (interiorBridgeTime a b u) - B i.val ω a) 2 P :=
    (hp i.val (interiorBridgeTime a b u)).sub (hp i.val a)
  have h₂ : MemLp (fun ω => interiorBridgeFraction a b u * (B i.val ω b - B i.val ω a)) 2 P :=
    ((hp i.val b).sub (hp i.val a)).const_mul (interiorBridgeFraction a b u)
  rw [covariance_fun_sub_left h₁ h₂ (hp q.val.1 q.val.2), covariance_const_mul_left,
    covariance_fun_sub_left (hp i.val (interiorBridgeTime a b u)) (hp i.val a) (hp q.val.1 q.val.2),
    covariance_fun_sub_left (hp i.val b) (hp i.val a) (hp q.val.1 q.val.2)]
  have hc (s t : Time) :
      cov[(fun ω => B i.val ω s), (fun ω => B q.val.1 ω t); P] =
        if i.val = q.val.1 then (min s t : ℝ≥0) else 0 :=
    driver_covariance (fun i => (hB i).toIsPreBrownianReal) (raw_paths_independent hpaths)
      (i.val, s) (q.val.1, t)
  simp only [hc]
  by_cases hi : i.val = q.val.1
  · simp only [hi, ite_true]
    have hqt : q.val.2 ≤ a ∨ b ≤ q.val.2 := by
      by_contra! h
      exact q.property ⟨hi ▸ i.property, h.1, h.2⟩
    have hm := interiorBridgeTime_mem hab.le u
    rcases hqt with hqa | hbq
    · simp only [min_eq_right (hqa.trans hm.1), min_eq_right hqa,
        min_eq_right (hqa.trans hab.le), sub_self, mul_zero]
    · simp only [min_eq_left (hm.2.trans hbq), min_eq_left (hab.le.trans hbq), min_eq_left hbq]
      unfold interiorBridgeFraction
      have hd : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.ne')
      field_simp [hd]
      ring
  · simp [hi]

/-- All selected raw bridge residuals are jointly independent of all
exterior evaluations. -/
theorem interiorBridgeResidual_raw_indep_exterior
    (hB : ∀ i, IsBrownianReal (fun t ω => B i ω t) P)
    (hpaths : iIndepFun B P) (S : Set ι) {a b : Time} (hab : a < b) :
    IndepFun (fun ω (p : S × Time) => interiorBridgeResidual a b (B p.1.val) p.2 ω)
      (interiorBridgeExterior S a b B) P := by
  have hG := interiorBridgeExterior_isGaussianProcess hB hpaths S a b
  exact hG.indepFun_of_covariance_eq_zero
    (fun p => hG.aemeasurable (Sum.inl p)) (fun q => hG.aemeasurable (Sum.inr q))
    (fun p q => interiorBridgeResidual_covariance_exterior hB hpaths hab p.1 p.2 q)

/-- Independence in the compact-open Borel path space, for the entire
selected block and the full exterior sigma algebra. -/
theorem interiorBridgeResidualPath_indep_exterior
    (hB : ∀ i, IsBrownianReal (fun t ω => B i ω t) P)
    (hpaths : iIndepFun B P) (S : Set ι) {a b : Time} (hab : a < b) :
    IndepFun (fun ω (i : S) => interiorBridgeResidualPath a b (B i.val) ω)
      (interiorBridgeExterior S a b B) P := by
  apply indep_of_indep_of_le_left (interiorBridgeResidual_raw_indep_exterior hB hpaths S hab)
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro i
  rw [MeasurableSpace.comap_comp, ContinuousMap.measurableSpace_eq_iSup_comap_eval,
    MeasurableSpace.comap_iSup]
  apply iSup_le
  intro u
  rw [MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_le_comap_of_eq_comp
    (fun p : (S × Time) → ℝ => p (i, u)) (measurable_pi_apply (i, u)) rfl

end GLNSpde
