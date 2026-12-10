import ISDE.Finite.ParticleDriftMonotonicity
import ISDE.Finite.FiniteParticleFromMatrix
import LaguerreEvolution.Internal.ScalarItoFormula
import MatrixBougerol.FiniteDriverDifferenceEnergy
import LaguerreEvolution.Internal.LaguerreTraceExit
import LaguerreEvolution.Internal.ClosedExitStoppedProcessControl
import LaguerreEvolution.Internal.IntegralGronwallBound

/-! The actual squared distance for two solutions of (4) on the same
Brownian basis. Interval integrability of each drift suffices for the
Itô step. The subsequent comparison allows ties at time zero. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.FiniteDriverDifferenceEnergy (continuousLocalIto_sub)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The literal squared Euclidean distance of two unscaled particle rows. -/
noncomputable def unscaledParticleSquareDistance (x y : Fin N → ℝ) : ℝ :=
  ∑ i, (x i-y i)^2

theorem unscaledParticleSquareDistance_nonneg (x y : Fin N → ℝ) :
    0 ≤ unscaledParticleSquareDistance x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem unscaledParticleSquareDistance_eq_zero_iff (x y : Fin N → ℝ) :
    unscaledParticleSquareDistance x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : (x i-y i)^2 ≤ unscaledParticleSquareDistance x y :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j-y j)) (mem_univ i)
    rw [h] at hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
  · rintro rfl
    simp [unscaledParticleSquareDistance]

theorem continuous_unscaledParticleSquareDistance :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
      unscaledParticleSquareDistance p.1 p.2) := by
  unfold unscaledParticleSquareDistance
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp continuous_fst).sub ((continuous_apply i).comp continuous_snd)).pow 2

/-- The absolute coordinate drift is locally time-integrable along the
path, including at zero. -/
def AEUnscaledParticleDriftIntegrable (η : ℝ) (X : ℝ≥0 → Ω → Fin N → ℝ) : Prop :=
  ∀ᵐ w ∂P, ∀ i s t, IntervalIntegrable
    (fun r : ℝ => unscaledInteractingDrift η (X r.toNNReal w) i) volume s t

/-- The literal coordinate equation with its own initial value. -/
def AEUnscaledParticleEquation (D : SourceBrownianBasis N Ω P) (η : ℝ)
    (X : ℝ≥0 → Ω → Fin N → ℝ) (hXa : StronglyAdapted D.filtration X)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w)) : Prop :=
  ∀ᵐ w ∂P, ∀ t i, X t w i = X 0 w i +
    (∫ r in Ioc (0:ℝ) (t:ℝ), unscaledInteractingDrift η (X r.toNNReal w) i) +
      unscaledParticleLocalIto D X hXa hXc i t w

section SquareIto

omit [IsProbabilityMeasure P] in
private theorem stronglyAdapted_double_sq {D : SourceBrownianBasis N Ω P}
    {Z : ℝ≥0 → Ω → ℝ} (hZa : StronglyAdapted D.filtration Z) :
    StronglyAdapted D.filtration (fun t w => (2:ℝ) * (Z t w)^2) :=
  fun t => stronglyMeasurable_const.mul ((hZa t).pow 2)

omit [IsProbabilityMeasure P] in
private theorem ae_continuous_double_sq {Z : ℝ≥0 → Ω → ℝ}
    (hZc : ∀ᵐ w ∂P, Continuous (fun t => Z t w)) :
    ∀ᵐ w ∂P, Continuous (fun t => (2:ℝ) * (Z t w)^2) :=
  hZc.mono fun _ hw => (hw.pow 2).const_mul 2

set_option maxHeartbeats 1000000 in
private theorem scalar_sq_equation (D : SourceBrownianBasis N Ω P) (i : Fin N)
    (Z a : ℝ≥0 → Ω → ℝ) (hZa : StronglyAdapted D.filtration Z)
    (hZc : ∀ᵐ w ∂P, Continuous (fun t => Z t w))
    (ha : ∀ᵐ w ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal w) volume s t)
    (hEq : ∀ t, (fun w => Z t w - Z 0 w - ∫ r in Ioc (0:ℝ) (t:ℝ), a r.toNNReal w) =ᵐ[P]
      continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i) Z hZa hZc t) :
    ∀ᵐ w ∂P, ∀ t, Z t w ^ 2 = Z 0 w ^ 2 +
      (∫ r in Ioc (0:ℝ) (t:ℝ), 2*Z r.toNNReal w*a r.toNNReal w + Z r.toNNReal w ^ 2) +
      continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
        (fun s ω => 2*Z s ω ^ 2) (stronglyAdapted_double_sq hZa) (ae_continuous_double_sq hZc) t w := by
  obtain ⟨J,_,_,⟨G,hG,hJG⟩,hFormula⟩ :=
    scalar_ito_C2_continuous (D.brownian i) D.filtration (D.adapted i) (D.independent i)
      Z a Z hZa hZc ha hZa hZc hEq (fun u => u^2) (contDiff_id.pow 2)
  have hder : deriv (fun u : ℝ => u^2) = fun u => 2*u := by
    funext u
    simp
  have hder₂ : iteratedDeriv 2 (fun u : ℝ => u^2) = fun _ => 2 := by
    rw [show (2:ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hder]
    funext u
    simp
  let K (t : ℝ≥0) (w : Ω) := 2*Z t w ^ 2
  have hK (t : ℝ≥0) (w : Ω) : deriv (fun u : ℝ => u^2) (Z t w) * Z t w = K t w := by
    rw [hder]
    dsimp [K]
    ring
  let I := continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
    K (stronglyAdapted_double_sq hZa) (ae_continuous_double_sq hZc)
  obtain ⟨_,_,G',hG',hIG'⟩ := continuousLocalIto_spec
    (D.brownian i) D.filtration (D.adapted i) (D.independent i)
    K (stronglyAdapted_double_sq hZa) (ae_continuous_double_sq hZc)
  have hJG₁ : ∀ᵐ w ∂P, ∀ T (k : ℕ), (∀ s ≤ T, ‖K s w‖ ≤ (k:ℝ)) →
      ∀ t ≤ T, J t w = G k t w := by
    simpa only [hK] using hJG
  have hG₁ k : ∀ T, ∃ H : predictableL2Closure D.filtration P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t w => realAmplitudeClip k (K t w)) T ∧
      G k T =ᵐ[P] itoTerminalIsometry (D.brownian i).toIsPreBrownianReal D.filtration
        (D.adapted i) (D.independent i) H := by
    simpa only [hK] using (hG k).2.2.2.2
  have hJI := continuous_local_ito_unique (D.brownian i).toIsPreBrownianReal D.filtration
    (D.adapted i) (D.independent i) K (ae_continuous_double_sq hZc) J I G G'
    (fun k => (hG k).2.2.1) (fun k => (hG' k).2.2.1) hG₁
    (fun k => (hG' k).2.2.2.2) hJG₁ hIG'
  filter_upwards [hFormula,hJI,ha,hZc] with w hF hJ hA hZ t
  have he := hF t
  rw [hder, hder₂, hJ t, integral_const_mul] at he
  have hInt₁ : IntegrableOn (fun r : ℝ => 2*Z r.toNNReal w*a r.toNNReal w) (Ioc 0 (t:ℝ)) :=
    ((hA 0 t).continuousOn_mul ((hZ.comp continuous_real_toNNReal).const_mul 2).continuousOn).1
  have hInt₂ : IntegrableOn (fun r : ℝ => Z r.toNNReal w^2) (Ioc 0 (t:ℝ)) :=
    (((hZ.comp continuous_real_toNNReal).pow 2).intervalIntegrable 0 t).1
  rw [integral_add hInt₁ hInt₂]
  linarith only [he]

end SquareIto

section Relative

variable (D : SourceBrownianBasis N Ω P)
variable (X Y : ℝ≥0 → Ω → Fin N → ℝ)
variable (hXa : StronglyAdapted D.filtration X) (hYa : StronglyAdapted D.filtration Y)
variable (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
variable (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w))

include hXa hYa in
private theorem stronglyAdapted_difference_coordinate (i : Fin N) :
    StronglyAdapted D.filtration (fun t w => X t w i - Y t w i) :=
  fun t => (continuous_apply i).comp_stronglyMeasurable ((hXa t).sub (hYa t))

include hXc hYc in
private theorem ae_continuous_difference_coordinate (i : Fin N) :
    ∀ᵐ w ∂P, Continuous (fun t => X t w i - Y t w i) := by
  filter_upwards [hXc, hYc] with w hx hy
  exact (continuous_apply i).comp (hx.sub hy)

private noncomputable def squareDistanceNoise (i : Fin N) : ℝ≥0 → Ω → ℝ :=
  fun t w => 2 * (X t w i - Y t w i)^2

include hXa hYa hXc hYc in
private noncomputable def squareDistanceLocalIto (i : Fin N) : ℝ≥0 → Ω → ℝ :=
  continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
    (squareDistanceNoise X Y i)
    (stronglyAdapted_double_sq (stronglyAdapted_difference_coordinate D X Y hXa hYa i))
    (ae_continuous_double_sq (ae_continuous_difference_coordinate X Y hXc hYc i))

private noncomputable def squareDistanceDrift (η : ℝ) (x y : Fin N → ℝ) : ℝ :=
  ∑ i, (2*(x i-y i)*(unscaledInteractingDrift η x i-unscaledInteractingDrift η y i) +
    (x i-y i)^2)

include hXc hYc in
private theorem ae_intervalIntegrable_squareDistanceDrift (η : ℝ)
    (hX : AEUnscaledParticleDriftIntegrable (P := P) η X)
    (hY : AEUnscaledParticleDriftIntegrable (P := P) η Y) :
    ∀ᵐ w ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => squareDistanceDrift η (X r.toNNReal w) (Y r.toNNReal w)) volume s t := by
  filter_upwards [hX,hY,hXc,hYc] with w hx hy hxc hyc s t
  let a (i : Fin N) (r : ℝ) := 2 * (X r.toNNReal w i - Y r.toNNReal w i) *
    (unscaledInteractingDrift η (X r.toNNReal w) i -
      unscaledInteractingDrift η (Y r.toNNReal w) i) + (X r.toNNReal w i - Y r.toNNReal w i)^2
  have ha (i : Fin N) : IntervalIntegrable (a i) volume s t := by
    have hc : Continuous (fun r : ℝ => X r.toNNReal w i - Y r.toNNReal w i) :=
      ((continuous_apply i).comp (hxc.sub hyc)).comp continuous_real_toNNReal
    exact (((hx i s t).sub (hy i s t)).continuousOn_mul (hc.const_mul 2).continuousOn).add
      ((hc.pow 2).intervalIntegrable s t)
  have he : (∑ i, a i) =
      (fun r : ℝ => squareDistanceDrift η (X r.toNNReal w) (Y r.toNNReal w)) := by
    funext r
    simp only [Finset.sum_apply, a, squareDistanceDrift]
  rw [← he]
  exact IntervalIntegrable.sum (f := a) Finset.univ (fun i _ => ha i)

set_option maxHeartbeats 1500000 in
private theorem ae_squareDistance_equation (η : ℝ)
    (hX : AEUnscaledParticleDriftIntegrable (P := P) η X)
    (hY : AEUnscaledParticleDriftIntegrable (P := P) η Y)
    (hEX : AEUnscaledParticleEquation D η X hXa hXc)
    (hEY : AEUnscaledParticleEquation D η Y hYa hYc) :
    ∀ᵐ w ∂P, ∀ t, unscaledParticleSquareDistance (X t w) (Y t w) =
      unscaledParticleSquareDistance (X 0 w) (Y 0 w) +
      (∫ r in Ioc (0:ℝ) (t:ℝ), squareDistanceDrift η (X r.toNNReal w) (Y r.toNNReal w)) +
      ∑ i, squareDistanceLocalIto D X Y hXa hYa hXc hYc i t w := by
  let d (i : Fin N) (s : ℝ≥0) (w : Ω) := X s w i - Y s w i
  let a (i : Fin N) (s : ℝ≥0) (w : Ω) :=
    unscaledInteractingDrift η (X s w) i - unscaledInteractingDrift η (Y s w) i
  let dhA (i : Fin N) := stronglyAdapted_difference_coordinate D X Y hXa hYa i
  let dhC (i : Fin N) := ae_continuous_difference_coordinate X Y hXc hYc i
  have ha (i : Fin N) : ∀ᵐ w ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a i r.toNNReal w) volume s t := by
    filter_upwards [hX,hY] with w hx hy s t
    exact (hx i s t).sub (hy i s t)
  have heq (i : Fin N) (t : ℝ≥0) :
      (fun w => d i t w - d i 0 w - ∫ r in Ioc (0:ℝ) (t:ℝ), a i r.toNNReal w) =ᵐ[P]
        continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
          (d i) (dhA i) (dhC i) t := by
    have hsub := continuousLocalIto_sub (D.brownian i) D.filtration (D.adapted i) (D.independent i)
      (fun t w => X t w i) (fun t w => Y t w i)
      (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
      (fun t => (continuous_apply i).comp_stronglyMeasurable (hYa t))
      (hXc.mono fun _ h => (continuous_apply i).comp h)
      (hYc.mono fun _ h => (continuous_apply i).comp h)
    filter_upwards [hEX,hEY,hsub,hX,hY] with w hx hy hi hXi hYi
    have hOrd :
        (∫ r in Ioc (0:ℝ) (t:ℝ), a i r.toNNReal w) =
          (∫ r in Ioc (0:ℝ) (t:ℝ), unscaledInteractingDrift η (X r.toNNReal w) i) -
          (∫ r in Ioc (0:ℝ) (t:ℝ), unscaledInteractingDrift η (Y r.toNNReal w) i) :=
      integral_sub (hXi i 0 t).1 (hYi i 0 t).1
    have hz : continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
          (d i) (dhA i) (dhC i) t w =
        unscaledParticleLocalIto D X hXa hXc i t w - unscaledParticleLocalIto D Y hYa hYc i t w := hi t
    change d i t w - d i 0 w - _ = _
    rw [hz, hOrd]
    dsimp only [d]
    linarith only [hx t i, hy t i]
  have hSquares (i : Fin N) := scalar_sq_equation D i (d i) (a i) (dhA i) (dhC i) (ha i) (heq i)
  filter_upwards [ae_all_iff.mpr hSquares, hXc,hYc,hX,hY] with w hs hcx hcy hix hiy t
  have hδ (i : Fin N) : Continuous (fun r : ℝ => d i r.toNNReal w) :=
    ((continuous_apply i).comp (hcx.sub hcy)).comp continuous_real_toNNReal
  have hi (i : Fin N) : IntegrableOn (fun r : ℝ =>
      2*d i r.toNNReal w*a i r.toNNReal w + d i r.toNNReal w^2) (Ioc 0 (t:ℝ)) :=
    ((((hix i 0 t).sub (hiy i 0 t)).continuousOn_mul ((hδ i).const_mul 2).continuousOn).add
      (((hδ i).pow 2).intervalIntegrable 0 t)).1
  have he : (∫ r in Ioc (0:ℝ) (t:ℝ), squareDistanceDrift η (X r.toNNReal w) (Y r.toNNReal w)) =
      ∑ i, ∫ r in Ioc (0:ℝ) (t:ℝ), 2*d i r.toNNReal w*a i r.toNNReal w + d i r.toNNReal w^2 :=
    integral_finsetSum _ (fun i _ => hi i)
  rw [he]
  unfold unscaledParticleSquareDistance
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact hs i t


/-- The square distance monitored up to an exact bounded closed exit. -/
noncomputable def stoppedParticleSquareDistance (R T : ℝ≥0) (t : ℝ≥0) (w : Ω) : ℝ :=
  let V (s : ℝ≥0) (ω : Ω) := unscaledParticleSquareDistance (X s ω) (Y s ω)
  let ρ := boundedClosedExitTime (fun s ω => (R:ℝ) - V s ω) T w
  V (min t ρ) w

set_option maxHeartbeats 1600000 in
/-- Quantitative common-driver comparison under compact energy stopping.
Ties at time zero are allowed. Positive-time strict ordering and pathwise
integrability of the actual singular drifts are the substantive hypotheses. -/
theorem stoppedParticleSquareDistance_expectation_le (η : ℝ)
    (hX : AEUnscaledParticleDriftIntegrable (P := P) η X)
    (hY : AEUnscaledParticleDriftIntegrable (P := P) η Y)
    (hEX : AEUnscaledParticleEquation D η X hXa hXc)
    (hEY : AEUnscaledParticleEquation D η Y hYa hYc)
    (hStrict : ∀ᵐ w ∂P, ∀ u > 0, StrictAnti (X u w) ∧ StrictAnti (Y u w))
    (A : ℝ) (hA₀ : 0 ≤ A)
    (hInitial : (fun w => unscaledParticleSquareDistance (X 0 w) (Y 0 w)) =ᵐ[P] fun _ => A)
    (R T t : ℝ≥0) (hR : A ≤ (R:ℝ)) (ht : t ≤ T) :
    Integrable (stoppedParticleSquareDistance X Y R T t) P ∧
      (∫ w, stoppedParticleSquareDistance X Y R T t w ∂P) ≤
        A * Real.exp (max 0 ((N:ℝ)-η) * (t:ℝ)) := by
  let V (u : ℝ≥0) (w : Ω) := unscaledParticleSquareDistance (X u w) (Y u w)
  let f (u : ℝ≥0) (w : Ω) := (R:ℝ) - V u w
  let ρ := boundedClosedExitTime f T
  let Z := stoppedParticleSquareDistance X Y R T
  let c := max 0 ((N:ℝ)-η)
  have hVn (u : ℝ≥0) (w : Ω) : 0 ≤ V u w :=
    unscaledParticleSquareDistance_nonneg _ _
  have hVa : StronglyAdapted D.filtration V := fun u =>
    continuous_unscaledParticleSquareDistance.comp_stronglyMeasurable
      ((hXa u).prodMk (hYa u))
  have hVc : ∀ᵐ w ∂P, Continuous (fun u => V u w) := by
    filter_upwards [hXc, hYc] with w hx hy
    exact continuous_unscaledParticleSquareDistance.comp (hx.prodMk hy)
  have hfa : StronglyAdapted D.filtration f := fun u => stronglyMeasurable_const.sub (hVa u)
  have hfc : ∀ᵐ w ∂P, Continuous (fun u => f u w) := hVc.mono fun _ h => continuous_const.sub h
  have hCap : ∀ᵐ w ∂P, ∀ s ≤ ρ w, V s w ≤ (R:ℝ) := by
    filter_upwards [hfc,hInitial] with w hc hinit s hs
    have hzero : 0 ≤ f 0 w := sub_nonneg.mpr (hinit.trans_le hR)
    exact sub_nonneg.mp (boundedClosedExitTime_nonneg_through f T w hc hzero s hs)
  have hZc : ∀ᵐ w ∂P, Continuous (fun u => Z u w) :=
    hVc.mono fun _ h => h.comp (continuous_id.min continuous_const)
  have hZm (u : ℝ≥0) : AEStronglyMeasurable (Z u) P := by
    have hx := closed_exit_stopped_vector_aestronglyMeasurable D.filtration f hfa hfc N X hXa hXc T u
    have hy := closed_exit_stopped_vector_aestronglyMeasurable D.filtration f hfa hfc N Y hYa hYc T u
    exact continuous_unscaledParticleSquareDistance.comp_aestronglyMeasurable (hx.prodMk hy)
  have hZn (u : ℝ≥0) (w : Ω) : 0 ≤ Z u w := hVn _ _
  have hZb : ∀ᵐ w ∂P, ∀ u, ‖Z u w‖ ≤ (R:ℝ) := by
    filter_upwards [hCap] with w hw u
    rw [Real.norm_eq_abs, abs_of_nonneg (hZn u w)]
    exact hw _ (min_le_right _ _)
  have hZi (u : ℝ≥0) : Integrable (Z u) P :=
    (integrable_const (R:ℝ)).mono' (hZm u) (hZb.mono fun _ hw => hw u)
  have hMean (u : ℝ≥0) (hu : u ≤ T) (i : Fin N) :
      Integrable (fun w => squareDistanceLocalIto D X Y hXa hYa hXc hYc i (min u (ρ w)) w) P ∧
      (∫ w, squareDistanceLocalIto D X Y hXa hYa hXc hYc i (min u (ρ w)) w ∂P) = 0 := by
    have hNb : ∀ᵐ w ∂P, ∀ s ≤ boundedClosedExitTime f u w,
        ‖squareDistanceNoise X Y i s w‖ ≤ (⌈2*(R:ℝ)⌉₊:ℝ) := by
      filter_upwards [hCap] with w hw s hs
      have hle : s ≤ ρ w := hs.trans (boundedClosedExitTime_mono f u T hu w)
      have hi : (X s w i-Y s w i)^2 ≤ V s w :=
        Finset.single_le_sum (fun j _ => sq_nonneg (X s w j-Y s w j)) (mem_univ i)
      change ‖2*(X s w i-Y s w i)^2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hi.trans (hw s hle)) (by norm_num)).trans (Nat.le_ceil _)
    have h := continuousLocalIto_closed_exit_mean_of_prefix_bound
      (D.brownian i) D.filtration (D.adapted i) (D.independent i) (squareDistanceNoise X Y i)
      (stronglyAdapted_double_sq (stronglyAdapted_difference_coordinate D X Y hXa hYa i))
      (ae_continuous_double_sq (ae_continuous_difference_coordinate X Y hXc hYc i))
      f hfa hfc u ⌈2*(R:ℝ)⌉₊ hNb
    simpa only [squareDistanceLocalIto, ρ, boundedClosedExitTime_prefix f u T hu] using h
  have hUpper (u : ℝ≥0) :
      ∀ᵐ w ∂P,
      (∫ r in Ioc (0:ℝ) ((min u (ρ w) : ℝ≥0):ℝ),
        squareDistanceDrift η (X r.toNNReal w) (Y r.toNNReal w)) ≤
        c * ∫ r in Ioc (0:ℝ) (u:ℝ), Z r.toNNReal w := by
    filter_upwards [hStrict,hZc,ae_intervalIntegrable_squareDistanceDrift X Y hXc hYc η hX hY]
      with w hstrict hcz hi
    let v := min u (ρ w)
    let G (r : ℝ) := c * Z r.toNNReal w
    have hGc : Continuous G := (hcz.comp continuous_real_toNNReal).const_mul c
    have hG0 (r : ℝ) : 0 ≤ G r := mul_nonneg (le_max_left _ _) (hZn _ _)
    have hvu : (v:ℝ) ≤ (u:ℝ) := NNReal.coe_le_coe.mpr (min_le_left _ _)
    calc
      _ ≤ ∫ r in Ioc (0:ℝ) (v:ℝ), G r := by
        apply setIntegral_mono_on (hi 0 v).1 (hGc.intervalIntegrable 0 v).1 measurableSet_Ioc
        intro r hr
        have hrρ : r.toNNReal ≤ ρ w :=
          ((Real.toNNReal_le_iff_le_coe).mpr hr.2).trans (min_le_right _ _)
        have hr0 : 0 < r.toNNReal := Real.toNNReal_pos.mpr hr.1
        have hd := unscaledInteractingDrift_squareDistance_drift_le η _ _
          (hstrict _ hr0).1 (hstrict _ hr0).2
        change squareDistanceDrift η _ _ ≤ c * V (min r.toNNReal (ρ w)) w
        rw [min_eq_left hrρ]
        exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hVn _ _))
      _ ≤ ∫ r in Ioc (0:ℝ) (u:ℝ), G r :=
        setIntegral_mono_set (hGc.intervalIntegrable 0 u).1
          (Eventually.of_forall hG0) (Eventually.of_forall (Ioc_subset_Ioc_right hvu))
      _ = _ := integral_const_mul c _
  let m (r : ℝ) := ∫ w, Z r.toNNReal w ∂P
  have hmc : Continuous m :=
    (bounded_process_expectation_continuous Z hZm hZc R hZb).comp continuous_real_toNNReal
  have hm₀ (r : ℝ) : 0 ≤ m r := integral_nonneg (hZn r.toNNReal)
  have hMoment (u : ℝ≥0) (hu : u ≤ T) :
      (∫ w, Z u w ∂P) ≤ A + c * (∫ r in Ioc (0:ℝ) (u:ℝ), m r) := by
    let L (w : Ω) := ∫ r in Ioc (0:ℝ) (u:ℝ), Z r.toNNReal w
    let J (w : Ω) := ∑ i, squareDistanceLocalIto D X Y hXa hYa hXc hYc i (min u (ρ w)) w
    have hL := bounded_process_time_expectation Z hZm hZc R hZb u
    have hLi : Integrable L P := hL.1
    have hCL : Integrable (fun w => c * L w) P := hLi.const_mul c
    have hAi : Integrable (fun _ : Ω => A) P := integrable_const A
    have hJi : Integrable J P := integrable_finsetSum _ fun i _ => (hMean u hu i).1
    have hJ0 : (∫ w, J w ∂P) = 0 := by
      dsimp only [J]
      rw [integral_finsetSum _ (fun i _ => (hMean u hu i).1)]
      simp only [(hMean u hu _).2, Finset.sum_const_zero]
    have hpt : ∀ᵐ w ∂P, Z u w ≤ A + c * L w + J w := by
      filter_upwards [ae_squareDistance_equation D X Y hXa hYa hXc hYc η hX hY hEX hEY,
        hUpper u,hInitial] with w he hu0 hinit
      have hs := he (min u (ρ w))
      change Z u w = _ + _ + J w at hs
      rw [hs, hinit]
      gcongr
    calc
      _ ≤ ∫ w, A + c * L w + J w ∂P := integral_mono_ae (hZi u) ((hAi.add hCL).add hJi) hpt
      _ = (∫ w : Ω, A + c * L w ∂P) + ∫ w, J w ∂P := integral_add (hAi.add hCL) hJi
      _ = (∫ _ : Ω, A ∂P) + (∫ w : Ω, c * L w ∂P) := by
        rw [hJ0, add_zero]
        exact integral_add hAi hCL
      _ = _ := by
        rw [integral_const, probReal_univ, one_smul, integral_const_mul,
          show (∫ w, L w ∂P) = ∫ r in Ioc (0:ℝ) (u:ℝ), m r from hL.2]
  have hvol (r : ℝ) (hr : r ∈ Icc (0:ℝ) (T:ℝ)) :
      m r ≤ A + c * ∫ s in (0:ℝ)..r, m s := by
    rw [intervalIntegral.integral_of_le hr.1]
    have ht' : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).mpr hr.2
    simpa only [m, Real.coe_toNNReal r hr.1] using hMoment r.toNNReal ht'
  refine ⟨hZi t, ?_⟩
  simpa only [m, Real.toNNReal_coe, c] using
    continuous_volterra_le_exp m hmc A c T hA₀ (le_max_left _ _) (fun r _ => hm₀ r) hvol
      (t:ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩

set_option maxHeartbeats 1200000 in
/-- Pathwise uniqueness on a common Brownian basis holds even for a tied
initial row, provided each candidate has a locally time-integrable literal
singular drift and is strictly ordered for all positive times. -/
theorem particle_pathwise_unique_of_strict_positive_times (η : ℝ)
    (hX : AEUnscaledParticleDriftIntegrable (P := P) η X)
    (hY : AEUnscaledParticleDriftIntegrable (P := P) η Y)
    (hEX : AEUnscaledParticleEquation D η X hXa hXc)
    (hEY : AEUnscaledParticleEquation D η Y hYa hYc)
    (hStrict : ∀ᵐ w ∂P, ∀ u > 0, StrictAnti (X u w) ∧ StrictAnti (Y u w))
    (hInitial : X 0 =ᵐ[P] Y 0) :
    ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
  have hV0 : (fun w => unscaledParticleSquareDistance (X 0 w) (Y 0 w)) =ᵐ[P] fun _ => 0 :=
    hInitial.mono fun _ hw => (unscaledParticleSquareDistance_eq_zero_iff _ _).mpr hw
  have hFixed (T : ℝ≥0) : X T =ᵐ[P] Y T := by
    have hzero (n : ℕ) : ∀ᵐ w ∂P, stoppedParticleSquareDistance X Y (n:ℝ≥0) T T w = 0 := by
      obtain ⟨hi, hle⟩ := stoppedParticleSquareDistance_expectation_le D X Y hXa hYa hXc hYc
        η hX hY hEX hEY hStrict 0 le_rfl hV0 (n:ℝ≥0) T T (by positivity) le_rfl
      have hn : ∀ᵐ w ∂P, 0 ≤ stoppedParticleSquareDistance X Y (n:ℝ≥0) T T w :=
        Eventually.of_forall fun _ => unscaledParticleSquareDistance_nonneg _ _
      have he : (∫ w, stoppedParticleSquareDistance X Y (n:ℝ≥0) T T w ∂P) = 0 :=
        le_antisymm (by simpa only [zero_mul] using hle) (integral_nonneg_of_ae hn)
      exact (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he
    filter_upwards [ae_all_iff.mpr hzero,hXc,hYc] with w hz hxc hyc
    let V (u : ℝ≥0) := unscaledParticleSquareDistance (X u w) (Y u w)
    have hVc : Continuous V := continuous_unscaledParticleSquareDistance.comp (hxc.prodMk hyc)
    obtain ⟨B,hB⟩ := (isCompact_Icc.image hVc (s := Icc (0:ℝ≥0) T)).bddAbove
    obtain ⟨n,hn⟩ := exists_nat_gt B
    let f (u : ℝ≥0) (ω : Ω) := (n:ℝ) - unscaledParticleSquareDistance (X u ω) (Y u ω)
    have hNo : {u | u ≤ T ∧ f u w ≤ 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro u ⟨hu,hf⟩
      have hv : V u ≤ B := hB (mem_image_of_mem V ⟨zero_le,hu⟩)
      exact not_le_of_gt (sub_pos.mpr (hv.trans_lt hn)) hf
    have hρ : boundedClosedExitTime f T w = T := by simp [boundedClosedExitTime,hNo]
    have he := hz n
    change V (min T (boundedClosedExitTime f T w)) = 0 at he
    rw [hρ, min_self] at he
    exact (unscaledParticleSquareDistance_eq_zero_iff _ _).mp he
  let u := TopologicalSpace.denseSeq ℝ≥0
  have hd : DenseRange u := TopologicalSpace.denseRange_denseSeq ℝ≥0
  filter_upwards [hXc, hYc, ae_all_iff.mpr (fun n => hFixed (u n))] with w hx hy hEq
  exact fun t => congrFun (hd.equalizer hx hy (funext hEq)) t

set_option maxHeartbeats 1000000 in
/-- The probability that the square distance reaches a prescribed threshold
within a compact time window, for two solutions on the same Brownian basis. -/
theorem particleSquareDistance_maximal_bound (η : ℝ)
    (hX : AEUnscaledParticleDriftIntegrable (P := P) η X)
    (hY : AEUnscaledParticleDriftIntegrable (P := P) η Y)
    (hEX : AEUnscaledParticleEquation D η X hXa hXc)
    (hEY : AEUnscaledParticleEquation D η Y hYa hYc)
    (hStrict : ∀ᵐ w ∂P, ∀ u > 0, StrictAnti (X u w) ∧ StrictAnti (Y u w))
    (A : ℝ) (hA₀ : 0 ≤ A)
    (hInitial : (fun w => unscaledParticleSquareDistance (X 0 w) (Y 0 w)) =ᵐ[P] fun _ => A)
    (R T : ℝ≥0) (hR : A ≤ (R:ℝ)) :
    (R : ℝ≥0∞) * P {w | ∃ u ≤ T, (R:ℝ) ≤ unscaledParticleSquareDistance (X u w) (Y u w)} ≤
      ENNReal.ofReal (A * Real.exp (max 0 ((N:ℝ)-η) * (T:ℝ))) := by
  let V (u : ℝ≥0) (w : Ω) := unscaledParticleSquareDistance (X u w) (Y u w)
  let f (u : ℝ≥0) (w : Ω) := (R:ℝ) - V u w
  let ρ := boundedClosedExitTime f T
  let Z := stoppedParticleSquareDistance X Y R T T
  obtain ⟨hZi, hMean⟩ := stoppedParticleSquareDistance_expectation_le D X Y hXa hYa hXc hYc
    η hX hY hEX hEY hStrict A hA₀ hInitial R T T hR le_rfl
  have hZn : ∀ᵐ w ∂P, 0 ≤ Z w := Eventually.of_forall fun _ => unscaledParticleSquareDistance_nonneg _ _
  have hCross : {w | ∃ u ≤ T, (R:ℝ) ≤ V u w} ≤ᵐ[P] {w | (R:ℝ≥0∞) ≤ ENNReal.ofReal (Z w)} := by
    filter_upwards [hXc, hYc] with w hxc hyc
    rintro ⟨u, hu, hRu⟩
    have hVc : Continuous (fun s => V s w) :=
      continuous_unscaledParticleSquareDistance.comp (hxc.prodMk hyc)
    have hZ : Z w = V (ρ w) w := by
      change V (min T (ρ w)) w = _
      rw [min_eq_right (boundedClosedExitTime_le f T w)]
    have hRZ : (R:ℝ) ≤ Z w := by
      rw [hZ]
      by_cases hρ : ρ w < T
      · exact sub_nonpos.mp (boundedClosedExitTime_touch f T w (continuous_const.sub hVc) hρ)
      · have hρ' : ρ w = T := le_antisymm (boundedClosedExitTime_le f T w) (le_of_not_gt hρ)
        have hmem : u ∈ ({s : ℝ≥0 | s ≤ T ∧ f s w ≤ 0} ∪ {T}) := Or.inl ⟨hu, sub_nonpos.mpr hRu⟩
        have hρu : ρ w ≤ u := csInf_le ⟨0, fun _ _ => zero_le⟩ hmem
        have hu' : u = T := le_antisymm hu (hρ' ▸ hρu)
        simpa only [hρ', hu'] using hRu
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hRZ
  calc
    _ ≤ (R:ℝ≥0∞) * P {w | (R:ℝ≥0∞) ≤ ENNReal.ofReal (Z w)} :=
      mul_le_mul_right (measure_mono_ae hCross) _
    _ ≤ ∫⁻ w, ENNReal.ofReal (Z w) ∂P :=
      mul_meas_ge_le_lintegral₀ (hZi.aemeasurable.ennreal_ofReal) R
    _ = ENNReal.ofReal (∫ w, Z w ∂P) := (ofReal_integral_eq_lintegral_ofReal hZi hZn).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hMean

end Relative

end ISDE.Finite
