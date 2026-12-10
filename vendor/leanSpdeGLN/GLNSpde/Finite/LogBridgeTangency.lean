module

public import GLNSpde.Finite.LogBridgeMidpoint
public import Mathlib.MeasureTheory.Measure.Prod

/-! A centered Brownian bridge plus a continuous boundary has zero
probability of remaining nonnegative and touching the boundary when the
two deterministic endpoint margins are positive. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GLNSpde
open Draft

/-- A continuous margin stays nonnegative but touches zero on the window. -/
def bridgeTouchesZero {T : Time} : Set C(Window 0 T, ℝ) :=
  {p | (∀ t, 0 ≤ p t) ∧ ∃ t, p t = 0}

theorem measurableSet_bridgeTouchesZero (T : Time) :
    MeasurableSet (bridgeTouchesZero (T := T)) := by
  have he : bridgeTouchesZero (T := T) =
      SDiff.sdiff (⋂ t : Window 0 T, {p : C(Window 0 T, ℝ) | 0 ≤ p t})
        {p : C(Window 0 T, ℝ) | MapsTo p univ (Ioi 0)} := by
    ext p
    simp only [bridgeTouchesZero, mem_ofPred_eq, mem_sdiff, mem_iInter, mapsTo_univ_iff]
    constructor
    · rintro ⟨hp, t, ht⟩
      exact ⟨hp, fun h => (show 0 < p t from h t).ne' ht⟩
    · rintro ⟨hp, hn⟩
      refine ⟨hp, ?_⟩
      by_contra! h
      exact hn (fun t => lt_of_le_of_ne (hp t) (Ne.symm (h t)))
  rw [he]
  have hc (t : Window 0 T) : IsClosed {p : C(Window 0 T, ℝ) | 0 ≤ p t} :=
    isClosed_le continuous_const (continuous_eval_const t)
  exact (isClosed_iInter hc).measurableSet.diff
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi).measurableSet

private def midpointMargin {T : Time} (m : Time) (σ : ℝ) (g : C(Window 0 T, ℝ))
    (q : Path ℝ × ℝ) : C(Window 0 T, ℝ) :=
  ⟨fun t => g t + σ * (q.1 t.val + q.2 * bridgeMidpointTent T m t.val), by fun_prop⟩

private theorem continuous_midpointMargin {T : Time} (m : Time) (σ : ℝ)
    (g : C(Window 0 T, ℝ)) : Continuous (midpointMargin m σ g) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun q : (Path ℝ × ℝ) × Window 0 T => q.1.1 q.2.val) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  exact (g.continuous.comp continuous_snd).add (continuous_const.mul (h.add
    ((continuous_snd.comp continuous_fst).mul
      ((bridgeMidpointTent T m).continuous.comp (continuous_subtype_val.comp continuous_snd)))))

private theorem midpointMargin_tangency_subsingleton {T m : Time}
    (hm : 0 < m) (hmT : m < T) {σ : ℝ} (hσ : 0 < σ) (g : C(Window 0 T, ℝ))
    (r : Path ℝ) (h0 : 0 < g ⟨0, bot_le, bot_le⟩ + σ * r 0)
    (hT : 0 < g ⟨T, bot_le, le_rfl⟩ + σ * r T) :
    (Prod.mk r ⁻¹' (midpointMargin m σ g ⁻¹' bridgeTouchesZero)).Subsingleton := by
  intro y hy z hz
  change midpointMargin m σ g (r, y) ∈ bridgeTouchesZero at hy
  change midpointMargin m σ g (r, z) ∈ bridgeTouchesZero at hz
  have hno (y z : ℝ) (hyz : y < z)
      (hy : midpointMargin m σ g (r, y) ∈ bridgeTouchesZero)
      (hz : midpointMargin m σ g (r, z) ∈ bridgeTouchesZero) : False := by
    obtain ⟨t, ht⟩ := hz.2
    have ht0 : 0 < t.val := by
      by_contra! h
      have ht' : t = ⟨0, bot_le, bot_le⟩ := Subtype.ext (le_antisymm h bot_le)
      rw [ht'] at ht
      change g ⟨0, bot_le, bot_le⟩ + σ * (r 0 + z * bridgeMidpointTent T m 0) = 0 at ht
      rw [bridgeMidpointTent_zero, mul_zero, add_zero] at ht
      exact h0.ne' ht
    have htT : t.val < T := by
      by_contra! h
      have ht' : t = ⟨T, bot_le, le_rfl⟩ := Subtype.ext (le_antisymm t.property.2 h)
      rw [ht'] at ht
      change g ⟨T, bot_le, le_rfl⟩ + σ * (r T + z * bridgeMidpointTent T m T) = 0 at ht
      rw [bridgeMidpointTent_terminal (hm.trans hmT).ne' hmT.le, mul_zero, add_zero] at ht
      exact hT.ne' ht
    have hlt : midpointMargin m σ g (r, y) t < midpointMargin m σ g (r, z) t := by
      change g t + σ * (r t.val + y * bridgeMidpointTent T m t.val) <
        g t + σ * (r t.val + z * bridgeMidpointTent T m t.val)
      exact add_lt_add_right (mul_lt_mul_of_pos_left
        (add_lt_add_right (mul_lt_mul_of_pos_right hyz (bridgeMidpointTent_pos hm hmT ht0 htT)) _) hσ) _
    exact ((hy.1 t).trans_lt hlt).ne' ht
  exact le_antisymm (le_of_not_gt fun h => hno z y h hz hy)
    (le_of_not_gt fun h => hno y z h hy hz)

/-- Scalar deterministic-wall tangencies are null for a positive
multiple of the centered Brownian bridge. The comparison function may
be any continuous path strictly positive at the two endpoints. -/
theorem brownianBridgeResidual_tangency_null {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B) {T : Time}
    (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ) (g : C(Window 0 T, ℝ))
    (hg0 : 0 < g ⟨0, bot_le, bot_le⟩) (hgT : 0 < g ⟨T, bot_le, le_rfl⟩) :
    P {ω | (⟨fun t => g t + σ * brownianBridgeResidual T B t.val ω, by
      have h : Continuous (fun t : Window 0 T => brownianBridgeResidual T B t.val ω) :=
        (brownianBridgeResidualPath T B ω).continuous.comp continuous_subtype_val
      fun_prop⟩ : C(Window 0 T, ℝ)) ∈ bridgeTouchesZero} = 0 := by
  obtain ⟨m, hm, hmT⟩ := exists_between hT
  let R := bridgeWithoutMidpoint T m B
  let Y := brownianBridgeResidual T B m
  let F := midpointMargin m σ g
  let E := F ⁻¹' bridgeTouchesZero
  have hEm : MeasurableSet E := (measurableSet_bridgeTouchesZero T).preimage
    (continuous_midpointMargin m σ g).measurable
  have hRm : Measurable R := measurable_bridgeWithoutMidpoint T m hBm
  have hYm : Measurable Y := (ContinuousMap.measurable_eval m).comp
    (measurable_brownianBridgeResidualPath T hBm)
  have hRy := bridgeWithoutMidpoint_indep_and_diffuse hB hm hmT
  let : NullSingletonClass (P.map Y) := hRy.2
  have hmap : P.map (fun ω => (R ω, Y ω)) = (P.map R).prod (P.map Y) :=
    hRy.1.map_prod_eq_prod_map_map hRm.aemeasurable hYm.aemeasurable
  have hEnd : ∀ᵐ r ∂P.map R, r 0 = 0 ∧ r T = 0 := by
    have hS : MeasurableSet {r : Path ℝ | r 0 = 0 ∧ r T = 0} :=
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const).inter
        (measurableSet_eq_fun (ContinuousMap.measurable_eval T) measurable_const)
    rw [ae_map_iff hRm.aemeasurable hS]
    filter_upwards [brownianBridgeResidual_zero_ae hB T] with ω hω
    change (brownianBridgeResidual T B 0 ω - Y ω * bridgeMidpointTent T m 0 = 0) ∧
      (brownianBridgeResidual T B T ω - Y ω * bridgeMidpointTent T m T = 0)
    simp [hω, brownianBridgeResidual_terminal hT.ne', bridgeMidpointTent_terminal hT.ne' hmT.le]
  have hzero : (P.map R).prod (P.map Y) E = 0 := by
    apply Measure.measure_prod_null_of_ae_null hEm
    filter_upwards [hEnd] with r hr
    exact (midpointMargin_tangency_subsingleton hm hmT hσ g r (by simpa [hr.1] using hg0)
      (by simpa [hr.2] using hgT)).measure_zero (P.map Y)
  rw [← hmap, Measure.map_apply (hRm.prodMk hYm) hEm] at hzero
  convert hzero using 2
  ext ω
  change _ ↔ F (R ω, Y ω) ∈ bridgeTouchesZero
  suffices he : F (R ω, Y ω) = ⟨fun t => g t + σ * brownianBridgeResidual T B t.val ω,
      by
        have h : Continuous (fun t : Window 0 T => brownianBridgeResidual T B t.val ω) :=
          (brownianBridgeResidualPath T B ω).continuous.comp continuous_subtype_val
        fun_prop⟩ by rw [he]; rfl
  ext t
  change g t + σ * ((brownianBridgeResidual T B t.val ω -
    Y ω * bridgeMidpointTent T m t.val) + Y ω * bridgeMidpointTent T m t.val) = _
  rw [sub_add_cancel]
  rfl

end GLNSpde
