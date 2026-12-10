import GLNSpde.Finite.GLMassDrift
import GLNSpde.Entire.RiderValkoISDESDE
import ISDE.Characteristic.FiniteDriverStoppedCovariation

/-! The smoothed logarithmic mass on the actual Brownian realization
of the finite GL equation. -/

noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Interval NNReal
open LaguerreGeneral.Internal ISDE.Finite

namespace GLNSpde
open Draft

variable {N : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ}
  {B : Fin N → Ω → Path ℝ}

/-- Coordinate stochastic coefficient for the smoothed logarithmic mass. -/
def glSmoothedMassNoise (Y : Ω → Path (WPlus N)) (ε : ℝ) (i : Fin N) :
    Process Ω ℝ :=
  fun t ω => finiteSmoothedMassCoefficient ε (scaledRow (Y ω t).val) i

private theorem continuous_finiteSmoothedMassCoefficient_on_row (i : Fin N)
    {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun y : WPlus N => finiteSmoothedMassCoefficient ε (scaledRow y.val) i) := by
  have h : Continuous (fun y : WPlus N => scaledRow y.val i) :=
    ((continuous_apply i).comp continuous_subtype_val).div_const _
  exact (h.const_mul ε).div (continuous_const.add h)
    (fun y => (add_pos_of_pos_of_nonneg hε (scaledRow_nonneg y i)).ne')

theorem glSmoothedMassNoise_adapted (Y : Ω → Path (WPlus N))
    (hY : ∀ t, @Measurable Ω (WPlus N) (F t) (borel (WPlus N)) (fun ω => Y ω t))
    {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    StronglyAdapted F (glSmoothedMassNoise Y ε i) := by
  intro t
  have ht : Measurable[F t] (fun ω => Y ω t) := by
    rw [BorelSpace.measurable_eq (α := WPlus N)]
    exact hY t
  exact (continuous_finiteSmoothedMassCoefficient_on_row i hε).comp_stronglyMeasurable
    ht.stronglyMeasurable

omit [IsProbabilityMeasure P] in
theorem glSmoothedMassNoise_continuous (Y : Ω → Path (WPlus N))
    {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    ∀ᵐ ω ∂P, Continuous (fun t => glSmoothedMassNoise Y ε i t ω) :=
  ae_of_all _ fun ω =>
    (continuous_finiteSmoothedMassCoefficient_on_row i hε).comp (Y ω).continuous

set_option backward.isDefEq.respectTransparency false in
private theorem scalar_glSmoothedMass_ito (θ : ℝ)
    (Y : Ω → Path (WPlus N)) (hB : isBrownianFamily P F B)
    (hY : ∀ t, @Measurable Ω (WPlus N) (F t) (borel (WPlus N)) (fun ω => Y ω t))
    (hSDE : ∀ i t, TendstoInMeasure P
      (fun m => itoSum (fun r ω => (Y ω r).val i) (fun r ω => B i ω r) t m) atTop
      (fun ω => (Y ω t).val i - (Y ω 0).val i -
        timeIntegral (fun r => glFiniteDrift θ (Y ω r).val i) t))
    {ε : ℝ} (hε : 0 < ε) (i : Fin N)
    (ha : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (scaledRow (Y ω r.toNNReal).val) i)
        volume s t) :
    let U : Process Ω ℝ := fun t ω => scaledRow (Y ω t).val i
    ∀ᵐ w ∂P, ∀ T,
      finiteSmoothedMassProfile ε (U T w) - finiteSmoothedMassProfile ε (U 0 w) =
      driverIto hB i (glSmoothedMassNoise Y ε i) (glSmoothedMassNoise_adapted Y hY hε i)
        (glSmoothedMassNoise_continuous Y hε i) T w +
      (∫ r in Ioc (0:ℝ) (T:ℝ), deriv (finiteSmoothedMassProfile ε) (U r.toNNReal w) *
        glFiniteDrift θ (scaledRow (Y w r.toNNReal).val) i) +
      (1/2:ℝ) * ∫ r in Ioc (0:ℝ) (T:ℝ), iteratedDeriv 2 (finiteSmoothedMassProfile ε)
        (U r.toNNReal w) * (U r.toNNReal w)^2 := by
  dsimp only
  let D := riderValkoSourceBasis hB
  let U : Process Ω ℝ := fun t ω => scaledRow (Y ω t).val i
  let a : Process Ω ℝ := fun t ω => glFiniteDrift θ (scaledRow (Y ω t).val) i
  have hUa : StronglyAdapted F U := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (stronglyAdapted_scaledRow Y hY t)
  have hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := ae_of_all _ fun ω =>
    (continuous_apply i).comp (continuous_scaledRow_path Y ω)
  let f := finiteSmoothedMassProfile ε
  have hf := contDiff_finiteSmoothedMassProfile hε
  obtain ⟨J, _, _, ⟨G, hG, hJG⟩, hFormula⟩ :=
    scalar_ito_C2_continuous (D.brownian i) F (D.adapted i) (D.independent i)
      U a U hUa hUc ha hUa hUc (scaledGLSDE_diagonal_residual θ Y hB hY hSDE i) f hf
  let K := glSmoothedMassNoise Y ε i
  let hKa := glSmoothedMassNoise_adapted Y hY hε i
  let hKc := glSmoothedMassNoise_continuous (P := P) Y hε i
  let I := driverIto hB i K hKa hKc
  have hK : (fun t w => deriv f (U t w) * U t w) = K := by
    funext t w
    change deriv (finiteSmoothedMassProfile ε) (U t w) * U t w = _
    rw [(finiteSmoothedMassProfile_jets hε (scaledRow_nonneg (Y w t) i)).2.1]
    change ε / (ε + U t w) * U t w = ε * U t w / (ε + U t w)
    exact div_mul_eq_mul_div ..
  have hJG₁ : ∀ᵐ w ∂P, ∀ T (k : ℕ), (∀ s ≤ T, ‖K s w‖ ≤ (k:ℝ)) →
      ∀ t ≤ T, J t w = G k t w := by
    rw [← hK]
    exact hJG
  obtain ⟨_, _, G', hG', hIG'⟩ := continuousLocalIto_spec
    (D.brownian i) F (D.adapted i) (D.independent i) K hKa hKc
  have hG₁ k : ∀ T, ∃ H : predictableL2Closure F P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t w => realAmplitudeClip k (K t w)) T ∧
      G k T =ᵐ[P] itoTerminalIsometry (D.brownian i).toIsPreBrownianReal F
        (D.adapted i) (D.independent i) H := by
    rw [← hK]
    exact (hG k).2.2.2.2
  have hJI := continuous_local_ito_unique (D.brownian i).toIsPreBrownianReal F
    (D.adapted i) (D.independent i) K hKc J I G G' (fun k => (hG k).2.2.1)
    (fun k => (hG' k).2.2.1) hG₁ (fun k => (hG' k).2.2.2.2) hJG₁ hIG'
  filter_upwards [hFormula, hJI] with w hF hJ T
  simpa only [hJ T] using hF T

/-- The smoothed mass noise is the sum of the canonical integrals
against the actual independent finite GL particle drivers. -/
def glSmoothedMassMartingale (Y : Ω → Path (WPlus N)) (hB : isBrownianFamily P F B)
    (hY : ∀ t, @Measurable Ω (WPlus N) (F t) (borel (WPlus N)) (fun ω => Y ω t))
    {ε : ℝ} (hε : 0 < ε) : Process Ω ℝ :=
  fun t w => ∑ i, diagonalCoordinateIto (riderValkoSourceBasis hB) (glSmoothedMassNoise Y ε)
    (glSmoothedMassNoise_adapted Y hY hε) (glSmoothedMassNoise_continuous Y hε) i t w

set_option maxHeartbeats 1200000 in
/-- Finite GL logarithmic mass on one event at all times, with the
strict-row hypothesis supplied by the checked strict-start path law. -/
theorem ae_glFiniteSmoothedMass_equation (θ : ℝ) (hN : 0 < N)
    (Y : Ω → Path (WPlus N)) (hB : isBrownianFamily P F B)
    (hY : ∀ t, @Measurable Ω (WPlus N) (F t) (borel (WPlus N)) (fun ω => Y ω t))
    (hSDE : ∀ i t, TendstoInMeasure P
      (fun m => itoSum (fun r ω => (Y ω r).val i) (fun r ω => B i ω r) t m) atTop
      (fun ω => (Y ω t).val i - (Y ω 0).val i -
        timeIntegral (fun r => glFiniteDrift θ (Y ω r).val i) t))
    (hInt : ∀ᵐ ω ∂P, ∀ i (T : Time),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (Y ω r.toNNReal).val i) volume 0 (T : ℝ))
    (hStrict : ∀ᵐ ω ∂P, ∀ t : Time, StrictAnti (Y ω t).val) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ w ∂P, ∀ T : Time,
      finiteSmoothedMass ε (scaledRow (Y w T).val) =
        finiteSmoothedMass ε (scaledRow (Y w 0).val) +
        glSmoothedMassMartingale Y hB hY hε T w +
        ∫ r in Ioc (0:ℝ) (T:ℝ), glFiniteSmoothedMassDrift θ ε
          (finiteSmoothedMassTail ε (scaledRow (Y w r.toNNReal).val)) := by
  have hf := contDiff_finiteSmoothedMassProfile hε
  have ha : ∀ᵐ ω ∂P, ∀ i (s t : ℝ),
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (scaledRow (Y ω r.toNNReal).val) i)
        volume s t := by
    filter_upwards [hInt] with w hw i s t
    simp only [glFiniteDrift_scaledRow]
    exact (intervalIntegrable_timeExtension
      (g := fun r => glFiniteDrift θ (Y w r).val i) (hw i) s t).const_mul _
  have hF (i : Fin N) := scalar_glSmoothedMass_ito θ Y hB hY hSDE hε i (ha.mono fun _ h => h i)
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  filter_upwards [ae_all_iff.mpr hF, ha, hStrict] with w hEq hIntegrable hS T
  let U (t : Time) := scaledRow (Y w t).val
  have hUc (i : Fin N) : Continuous (fun t => U t i) :=
    (continuous_apply i).comp (continuous_scaledRow_path Y w)
  let a (r : ℝ) (i : Fin N) := glFiniteDrift θ (U r.toNNReal) i
  let q (r : ℝ) (i : Fin N) := deriv (finiteSmoothedMassProfile ε) (U r.toNNReal i) * a r i
  let v (r : ℝ) (i : Fin N) :=
    iteratedDeriv 2 (finiteSmoothedMassProfile ε) (U r.toNNReal i) * (U r.toNNReal i)^2
  have hqi (i : Fin N) : IntegrableOn (fun r => q r i) (Ioc 0 (T:ℝ)) := by
    have hC : Continuous (fun r : ℝ => deriv (finiteSmoothedMassProfile ε) (U r.toNNReal i)) :=
      ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv_one).comp
        ((hUc i).comp continuous_real_toNNReal)
    exact ((hIntegrable i 0 T).continuousOn_mul hC.continuousOn).1
  have hvi (i : Fin N) : IntegrableOn (fun r => v r i) (Ioc 0 (T:ℝ)) := by
    have hC : Continuous (fun r : ℝ => v r i) :=
      ((hf.continuous_iteratedDeriv 2 le_rfl).comp
        ((hUc i).comp continuous_real_toNNReal)).mul (((hUc i).comp continuous_real_toNNReal).pow 2)
    exact hC.integrableOn_Ioc
  let z (t : Time) : WPlus N := ⟨U t, fun i j hij =>
    div_le_div_of_nonneg_right ((Y w t).property.1 hij) hNR.le, scaledRow_nonneg (Y w t)⟩
  have hrate (r : ℝ) : (∑ i, (q r i + (1/2:ℝ) * v r i)) =
      glFiniteSmoothedMassDrift θ ε (finiteSmoothedMassTail ε (U r.toNNReal)) := by
    have hinj : Function.Injective (z r.toNNReal).val := by
      apply StrictAnti.injective
      intro i j hij
      exact div_lt_div_of_pos_right (hS r.toNNReal hij) hNR
    rw [← sum_glFiniteSmoothedMass_ito_drift θ hε hN (z r.toNNReal) hinj]
    apply sum_congr rfl
    intro i _
    have hn : 0 ≤ U r.toNNReal i := scaledRow_nonneg (Y w r.toNNReal) i
    have hjet := finiteSmoothedMassProfile_jets hε hn
    dsimp only [q, v, a]
    rw [hjet.2.1, hjet.2.2]
    change _ = ε / (ε + U r.toNNReal i) * a r i -
        ε * (U r.toNNReal i)^2 / (2 * (ε + U r.toNNReal i)^2)
    dsimp only [a]
    field_simp [(add_pos_of_pos_of_nonneg hε hn).ne']
    ring
  have hsum := sum_congr (s₁ := (univ : Finset (Fin N))) rfl (fun i _ => hEq i T)
  change (∑ i, (finiteSmoothedMassProfile ε (U T i) - finiteSmoothedMassProfile ε (U 0 i))) =
    (∑ i, (driverIto hB i (glSmoothedMassNoise Y ε i) (glSmoothedMassNoise_adapted Y hY hε i)
      (glSmoothedMassNoise_continuous Y hε i) T w + (∫ r in Ioc (0:ℝ) (T:ℝ), q r i) +
      (1/2:ℝ) * ∫ r in Ioc (0:ℝ) (T:ℝ), v r i)) at hsum
  have hvalue (t : Time) : (∑ i, finiteSmoothedMassProfile ε (U t i)) = finiteSmoothedMass ε (U t) :=
    sum_congr rfl fun i _ => (finiteSmoothedMassProfile_jets hε (scaledRow_nonneg (Y w t) i)).1
  rw [sum_sub_distrib, hvalue T, hvalue 0, sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  rw [← integral_finsetSum _ (fun i _ => hqi i), ← integral_finsetSum _ (fun i _ => hvi i),
    ← integral_const_mul] at hsum
  have hQ : IntegrableOn (fun r => ∑ i, q r i) (Ioc 0 (T:ℝ)) :=
    integrable_finsetSum _ fun i _ => hqi i
  have hV : IntegrableOn (fun r => (1/2:ℝ) * ∑ i, v r i) (Ioc 0 (T:ℝ)) :=
    (integrable_finsetSum _ fun i _ => hvi i).const_mul _
  rw [add_assoc, ← integral_add hQ hV] at hsum
  have hR : (∫ r in Ioc (0:ℝ) (T:ℝ), (∑ i, q r i) + (1/2:ℝ) * ∑ i, v r i) =
      ∫ r in Ioc (0:ℝ) (T:ℝ), glFiniteSmoothedMassDrift θ ε
        (finiteSmoothedMassTail ε (U r.toNNReal)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    change (∑ i, q r i) + (1/2:ℝ) * (∑ i, v r i) = _
    rw [mul_sum, ← sum_add_distrib]
    exact hrate r
  rw [hR] at hsum
  change _ = _ + glSmoothedMassMartingale Y hB hY hε T w + _
  dsimp only [glSmoothedMassMartingale, diagonalCoordinateIto, riderValkoSourceBasis, driverIto] at hsum ⊢
  linarith only [hsum]

end GLNSpde
