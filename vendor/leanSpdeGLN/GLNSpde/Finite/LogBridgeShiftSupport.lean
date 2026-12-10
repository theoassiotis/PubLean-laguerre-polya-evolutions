module

public import GLNSpde.Finite.LogBridgeSmallBall
public import GLNSpde.Finite.LogBridgeShiftSupportSpline
public import GLNSpde.Finite.LogBridgePairTangency
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Positive support in every uniform neighborhood of a continuous bridge
with its prescribed endpoints, for the actual Wiener reference. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace GLNSpde
open Draft

/-- The centered bridge assigns positive mass to a uniform neighborhood of
any continuous path with both endpoints zero. -/
theorem brownianBridgeResidual_shiftedSmallBall_pos {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B) {T : Time} (hT : 0 < T)
    (f : C(Window 0 T, ℝ))
    (h0 : f ⟨0, le_rfl, hT.le⟩ = 0) (h1 : f ⟨T, hT.le, le_rfl⟩ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    0 < P {ω | ∀ t : Window 0 T, |brownianBridgeResidual T B t.val ω - f t| < ε} := by
  obtain ⟨n, m, c, hm, hg⟩ := exists_bridgeCovarianceShift_approx hT f h0 h1
    (show 0 < ε / 2 by positivity)
  let g : Path ℝ := ∑ j : Fin n, c j • bridgeCovariancePath T (m j)
  let R := brownianBridgeResidualPath T B
  let ν := P.map R
  let A : Set (Path ℝ) := {p | ∀ t : Window 0 T, |p t.val - f t| < ε}
  let w : C(Window 0 T, Time) := ⟨Subtype.val, continuous_subtype_val⟩
  have hAeq : A = (fun p : Path ℝ => p.comp w - f) ⁻¹'
      {q : C(Window 0 T, ℝ) | MapsTo q univ (Ioo (-ε) ε)} := by
    ext p
    simp [A, w, mapsTo_univ_iff, abs_lt]
  have hA : MeasurableSet A := by
    rw [hAeq]
    exact ((ContinuousMap.isOpen_setOfPred_mapsTo
      (isCompact_univ : IsCompact (univ : Set (Window 0 T))) isOpen_Ioo).preimage
      ((ContinuousMap.continuous_precomp w).sub continuous_const)).measurableSet
  have hR : Measurable R := measurable_brownianBridgeResidualPath T hBm
  have hshiftm : Measurable (fun q : Path ℝ => q + g) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (ContinuousMap.measurable_eval t).add measurable_const
  have hAC : ν.map (fun q : Path ℝ => q + g) ≪ ν := by
    exact brownianBridgeResidual_map_sumCovarianceShift_ac hB hBm hT
      Finset.univ m c (fun j _ => hm j)
  have hsmall := brownianBridgeResidual_smallBall_pos hB hBm hT (show 0 < ε / 2 by positivity)
  have hshiftPos : 0 < ν.map (fun q : Path ℝ => q + g) A := by
    rw [Measure.map_apply hshiftm hA]
    change 0 < P.map R ((fun q : Path ℝ => q + g) ⁻¹' A)
    rw [Measure.map_apply hR (hA.preimage hshiftm)]
    refine hsmall.trans_le (measure_mono ?_)
    intro ω hω t
    change |brownianBridgeResidual T B t.val ω + g t.val - f t| < ε
    have he : brownianBridgeResidual T B t.val ω + g t.val - f t =
        brownianBridgeResidual T B t.val ω + (g t.val - f t) := by ring
    rw [he]
    have hk : |g t.val - f t| < ε / 2 := hg t
    have hs : |brownianBridgeResidual T B t.val ω| < ε / 2 := hω t.val
    exact (abs_add_le _ _).trans_lt (by linarith only [hk, hs])
  have hpos : 0 < ν A := by
    by_contra! h
    exact hshiftPos.ne' (hAC (nonpos_iff_eq_zero.mp h))
  rw [show ν = P.map R from rfl, Measure.map_apply hR hA] at hpos
  exact hpos

private def elapsedAffine (T : Time) (x y : ℝ) : C(Window 0 T, ℝ) :=
  ⟨fun t => x + (t.val : ℝ) / (T : ℝ) * (y - x), by fun_prop⟩

private theorem brownianBridge_elapsed_eq {Ω : Type} {B : Ω → Path ℝ}
    {a b : Time} (hab : a < b) (x y : ℝ) (ω : Ω) (t : Window 0 (b-a)) :
    brownianBridge a b x y (B ω) (bridgeElapsedToWindow hab.le t) =
      elapsedAffine (b-a) x y t + brownianBridgeResidual (b-a) B t.val ω := by
  have hfrac : bridgeFraction a b (bridgeElapsedToWindow hab.le t) =
      (t.val : ℝ) / ((b-a : Time) : ℝ) := by
    simp [bridgeFraction, bridgeElapsedToWindow, NNReal.coe_sub hab.le]
  have ht : a + t.val - a = t.val := add_tsub_cancel_left _ _
  simp only [brownianBridge, ContinuousMap.coe_mk, hfrac, brownianBridgeResidual,
    elapsedAffine, min_eq_left t.property.2]
  change x + ((t.val : ℝ) / ((b-a : Time) : ℝ)) * (y-x) + B ω (a + t.val - a) -
      ((t.val : ℝ) / ((b-a : Time) : ℝ)) * B ω (b-a) = _
  rw [ht]
  ring

/-- A Brownian bridge of arbitrary positive duration assigns positive
mass to every uniformly open tube about a continuous path with the
prescribed endpoints. -/
theorem brownianBridge_shiftedSmallBall_pos {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B)
    {a b : Time} (hab : a < b) (x y : ℝ) (f : C(Window a b, ℝ))
    (hx : f ⟨a, le_rfl, hab.le⟩ = x) (hy : f ⟨b, hab.le, le_rfl⟩ = y)
    {ε : ℝ} (hε : 0 < ε) :
    0 < P {ω | ∀ t : Window a b, |brownianBridge a b x y (B ω) t - f t| < ε} := by
  let T : Time := b-a
  have hT : 0 < T := tsub_pos_of_lt hab
  let E : C(Window 0 T, Window a b) :=
    ⟨bridgeElapsedToWindow hab.le, continuous_bridgeElapsedToWindow hab.le⟩
  let g := f.comp E - elapsedAffine T x y
  have hEl : E ⟨0, bot_le, hT.le⟩ = ⟨a, le_rfl, hab.le⟩ :=
    Subtype.ext (add_zero a)
  have hEr : E ⟨T, bot_le, le_rfl⟩ = ⟨b, hab.le, le_rfl⟩ :=
    Subtype.ext (add_tsub_cancel_of_le hab.le)
  have h0 : g ⟨0, bot_le, hT.le⟩ = 0 := by
    change f (E _) - (x + (0 : ℝ) / (T : ℝ) * (y - x)) = 0
    simp [hEl, hx]
  have h1 : g ⟨T, bot_le, le_rfl⟩ = 0 := by
    have hT' : (T : ℝ) ≠ 0 := (show 0 < (T : ℝ) from hT).ne'
    change f (E _) - (x + (T : ℝ) / (T : ℝ) * (y - x)) = 0
    rw [hEr, hy, div_self hT']
    ring
  have h := brownianBridgeResidual_shiftedSmallBall_pos hB hBm hT g h0 h1 hε
  refine h.trans_le (measure_mono ?_)
  intro ω hω t
  obtain ⟨u, rfl⟩ := surjective_bridgeElapsedToWindow hab.le t
  rw [brownianBridge_elapsed_eq hab x y]
  change |elapsedAffine T x y u + brownianBridgeResidual T B u.val ω - f (E u)| < ε
  have hg : g u = f (E u) - elapsedAffine T x y u := rfl
  rw [show elapsedAffine T x y u + brownianBridgeResidual T B u.val ω - f (E u) =
      brownianBridgeResidual T B u.val ω - g u by rw [hg]; ring]
  exact hω u

/-- Every open neighborhood of a continuous block with the prescribed
endpoints has positive probability under the exact product bridge law. -/
theorem bridges_isOpen_pos
    (W : ProbabilityMeasure (Path ℝ)) (hW : IsBrownianReal (fun t p => p t) (W : Measure (Path ℝ)))
    {a b : Time} (hab : a < b) {k : ℕ} (x y : Fin k → ℝ) (q : BridgePaths a b k)
    (hx : ∀ i, q i ⟨a, le_rfl, hab.le⟩ = x i) (hy : ∀ i, q i ⟨b, hab.le, le_rfl⟩ = y i)
    {A : Set (BridgePaths a b k)} (hA : IsOpen A) (hq : q ∈ A) :
    0 < bridges W a b x y A := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA q hq
  let F (p : Fin k → Path ℝ) : BridgePaths a b k :=
    fun i => brownianBridge a b (x i) (y i) (p i)
  let U (i : Fin k) : Set (Path ℝ) :=
    (brownianBridge a b (x i) (y i)) ⁻¹' Metric.ball (q i) ε
  have hU (i : Fin k) : 0 < (W : Measure (Path ℝ)) (U i) := by
    have h := brownianBridge_shiftedSmallBall_pos (B := id) hW measurable_id hab
      (x i) (y i) (q i) (hx i) (hy i) (show 0 < ε/2 by positivity)
    refine h.trans_le (measure_mono ?_)
    intro p hp
    change dist (brownianBridge a b (x i) (y i) p) (q i) < ε
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (show ε/2 < ε by linarith only [hε])
    apply (ContinuousMap.norm_le _ (show 0 ≤ ε/2 by positivity)).mpr
    intro t
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    exact (hp t).le
  have hFm : Measurable F :=
    Measurable.of_eval fun i =>
      (continuous_brownianBridge_path a b (x i) (y i)).measurable.comp (measurable_pi_apply i)
  have hSub : univ.pi U ⊆ F ⁻¹' A := by
    intro p hp
    apply hball
    change dist (F p) q < ε
    exact (dist_pi_lt_iff hε).mpr fun i => hp i (mem_univ i)
  unfold bridges
  change 0 < (Measure.pi (fun _ : Fin k => (W : Measure (Path ℝ)))).map F A
  rw [Measure.map_apply hFm hA.measurableSet]
  apply lt_of_lt_of_le _ (measure_mono hSub)
  rw [Measure.pi_pi]
  exact CanonicallyOrderedAdd.prod_pos.mpr (fun i _ => hU i)

end GLNSpde
