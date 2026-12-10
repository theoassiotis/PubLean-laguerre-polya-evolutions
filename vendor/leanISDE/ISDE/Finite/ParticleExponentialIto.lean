import ISDE.Finite.StrictDoobLogCoordinates

/-! The inverse logarithmic change for the strict Doob martingale problem. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousAdaptedPrimitive (adaptedTimePrimitive_joint_spec)
open MatrixBougerol.ContinuousLocalItoLocality (continuousLocalIto_prefix_locality)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def addDriftDriver (D : SourceBrownianBasis N Ω P)
    (i : Fin N) (z₀ : ℝ) (a : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (w : Ω) : ℝ :=
  z₀ + D.B i t w + adaptedTimePrimitive a t w

private theorem stronglyAdapted_addDriftDriver (D : SourceBrownianBasis N Ω P)
    (i : Fin N) (z₀ : ℝ) (a : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted D.filtration a) :
    StronglyAdapted D.filtration (addDriftDriver D i z₀ a) :=
  fun t => (stronglyMeasurable_const.add (D.adapted i t)).add
    (adaptedTimePrimitive_stronglyAdapted _ a ha t)

private theorem ae_continuous_addDriftDriver (D : SourceBrownianBasis N Ω P)
    (i : Fin N) (z₀ : ℝ) (a : ℝ≥0 → Ω → ℝ)
    (ha : ∀ᵐ w ∂P, Continuous (fun t => a t w)) :
    ∀ᵐ w ∂P, Continuous (fun t => addDriftDriver D i z₀ a t w) := by
  filter_upwards [(D.brownian i).cont, (adaptedTimePrimitive_spec P a ha).2] with w hB hA
  exact (continuous_const.add hB).add hA

/-- Exponentiating an additive Brownian coordinate with a continuous
adapted drift gives its precise multiplicative equation with the +1/2
Itô drift correction, on one event for all times. -/
theorem exp_additiveDriver_sde (D : SourceBrownianBasis N Ω P) (i : Fin N) (z₀ : ℝ)
    (a : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted D.filtration a)
    (hc : ∀ᵐ w ∂P, Continuous (fun t => a t w)) :
    let Z := addDriftDriver D i z₀ a
    let hZa := stronglyAdapted_addDriftDriver D i z₀ a ha
    let hZc := ae_continuous_addDriftDriver D i z₀ a hc
    let Y := fun t w => Real.exp (Z t w)
    let hYa : StronglyAdapted D.filtration Y := fun t =>
      Real.continuous_exp.comp_stronglyMeasurable (hZa t)
    let hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w) :=
      hZc.mono fun _ hw => Real.continuous_exp.comp hw
    ∀ᵐ w ∂P, ∀ t, Y t w = Real.exp z₀ +
      (∫ r in Ioc (0 : ℝ) (t:ℝ), Y r.toNNReal w * (a r.toNNReal w + 1/2)) +
      continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i) Y hYa hYc t w := by
  dsimp only
  let Z := addDriftDriver D i z₀ a
  let hZa := stronglyAdapted_addDriftDriver D i z₀ a ha
  let hZc := ae_continuous_addDriftDriver D i z₀ a hc
  let Y := fun t w => Real.exp (Z t w)
  let hYa : StronglyAdapted D.filtration Y := fun t =>
    Real.continuous_exp.comp_stronglyMeasurable (hZa t)
  let hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w) := hZc.mono fun _ hw => Real.continuous_exp.comp hw
  have hB0 := (D.brownian i).eval_zero_ae_eq_zero
  have hA := adaptedTimePrimitive_joint_spec P D.filtration a ha hc
  have hZ0 : Z 0 =ᵐ[P] fun _ => z₀ := by
    filter_upwards [hB0] with w hw
    change D.B i 0 w = 0 at hw
    simp [Z, addDriftDriver, hw, congrFun hA.2.1 w]
  have hZeq (t : ℝ≥0) :
      (fun w => Z t w - Z 0 w - ∫ r in Ioc (0 : ℝ) (t:ℝ), a r.toNNReal w) =ᵐ[P]
        continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i)
          (fun _ _ => 1) (fun _ => stronglyMeasurable_const)
          (Eventually.of_forall fun _ => continuous_const) t := by
    filter_upwards [hZ0,hA.2.2,one_integral_eq_driver D i t] with w h0 hAw hI
    change Z t w - Z 0 w - _ = _
    rw [h0,hI]
    change z₀ + D.B i t w + adaptedTimePrimitive a t w - z₀ - _ = _
    rw [hAw.2.1 t]
    ring
  obtain ⟨J, _, _, ⟨G,hG,hJG⟩, hFormula⟩ :=
    scalar_ito_C2_continuous (D.brownian i) D.filtration (D.adapted i) (D.independent i)
      Z a (fun _ _ => 1) hZa hZc (hA.2.2.mono fun _ hw => hw.2.2)
      (fun _ => stronglyMeasurable_const) (Eventually.of_forall fun _ => continuous_const)
      hZeq Real.exp Real.contDiff_exp
  have hJG' : ∀ᵐ w ∂P, ∀ T (k : ℕ), (∀ s ≤ T, ‖Y s w‖ ≤ (k:ℝ)) →
      ∀ t ≤ T, J t w = G k t w := by
    simpa only [Y,Real.deriv_exp,mul_one] using hJG
  let I := continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.independent i) Y hYa hYc
  obtain ⟨_,_,L,hL,hIL⟩ :=
    continuousLocalIto_spec (D.brownian i) D.filtration (D.adapted i) (D.independent i) Y hYa hYc
  have hG' k : ∀ T, ∃ H : predictableL2Closure D.filtration P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t w => realAmplitudeClip k (Y t w)) T ∧
      G k T =ᵐ[P] itoTerminalIsometry (D.brownian i).toIsPreBrownianReal D.filtration
        (D.adapted i) (D.independent i) H := by
    simpa only [Y,Real.deriv_exp,mul_one] using (hG k).2.2.2.2
  have hJI := continuous_local_ito_unique (D.brownian i).toIsPreBrownianReal D.filtration
    (D.adapted i) (D.independent i) Y hYc J I G L
    (fun n => (hG n).2.2.1) (fun n => (hL n).2.2.1) hG'
    (fun n => (hL n).2.2.2.2) hJG' hIL
  have h2 : iteratedDeriv 2 Real.exp = Real.exp := by
    rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
  change ∀ᵐ w ∂P, ∀ t, Y t w = Real.exp z₀ +
    (∫ r in Ioc (0 : ℝ) (t:ℝ), Y r.toNNReal w * (a r.toNNReal w + 1/2)) + I t w
  filter_upwards [hFormula,hZ0,hJI,hYc,hc] with w hF h0 hI hY hAw
  intro t
  have he := hF t
  rw [h0,hI t, h2] at he
  simp only [Real.deriv_exp,one_pow,mul_one] at he
  have hProd (r : ℝ) : Y r.toNNReal w * (a r.toNNReal w + 1/2) =
      Y r.toNNReal w * a r.toNNReal w + (1/2:ℝ) * Y r.toNNReal w := by ring
  have hya : IntegrableOn (fun r : ℝ => Y r.toNNReal w * a r.toNNReal w) (Ioc 0 (t:ℝ)) :=
    (((hY.mul hAw).comp continuous_real_toNNReal).intervalIntegrable 0 t).1
  have hIHalf : IntegrableOn (fun r : ℝ => (1/2:ℝ) * Y r.toNNReal w) (Ioc 0 (t:ℝ)) :=
    ((((hY.comp continuous_real_toNNReal).const_mul (1/2:ℝ)).intervalIntegrable 0 t).1)
  simp_rw [hProd]
  rw [integral_add hya hIHalf,integral_const_mul]
  exact (sub_eq_iff_eq_add.mp he).trans (by ring)

end ISDE.Finite
