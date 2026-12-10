module

public import OrbitalBeta.Boundary.PositiveSpikeConditionalPrefix
public import OrbitalBeta.Boundary.OrbitalLimitExtremality
public import OrbitalBeta.Foundations.PositiveSpikeParameters

/-! The actual one-positive-spike Gamma process is extremal for every
positive finite theta. This proves a restricted boundary family only. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace OrbitalBeta
open Draft Foundations

def positiveSpikeAmplitudeAt (c : ℝ) (a : Draft.Array) (N : ℕ) : ℝ≥0 :=
  Real.toNNReal ((a N).val 0-c)

theorem measurable_positiveSpikeAmplitudeAt (c : ℝ) (N : ℕ) :
    Measurable (fun a : Draft.Array => positiveSpikeAmplitudeAt c a N) := by
  have hr : Measurable (fun a : Draft.Array => (a N).val) :=
    measurable_subtype_coe.comp (measurable_pi_apply N)
  have hv : Measurable (fun a : Draft.Array => (a N).val 0) :=
    (measurable_pi_apply 0).comp hr
  exact measurable_real_toNNReal.comp (hv.sub_const c)

theorem positiveSpikeProcess_ae_row_shape (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) :
    ∀ᵐ a ∂(positiveSpikeProcess t scale c : Measure Draft.Array),
      ∀ N, a N = positiveSpikeRow N c (positiveSpikeAmplitudeAt c a N) := by
  have hset : MeasurableSet {a : Draft.Array | ∀ N,
      a N = positiveSpikeRow N c (positiveSpikeAmplitudeAt c a N)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun N => measurableSet_eq_fun (measurable_pi_apply N)
      ((continuous_positiveSpikeRow N c).measurable.comp (measurable_positiveSpikeAmplitudeAt c N))
  change ∀ᵐ a ∂(positiveSpikeInput t).map (positiveSpikeArray scale c), _
  apply (ae_map_iff (measurable_positiveSpikeArray scale c).aemeasurable hset).mpr
  apply ae_of_all
  intro g N
  change positiveSpikeRow N c _ = positiveSpikeRow N c
    (Real.toNNReal ((positiveSpikeRow N c _).val 0-c))
  rw [positiveSpikeRow_zero,add_sub_cancel_left,Real.toNNReal_coe]

theorem positiveSpikeProcess_ae_amplitude_limit (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) :
    ∀ᵐ a ∂(positiveSpikeProcess t scale c : Measure Draft.Array),
      Tendsto (fun N => (positiveSpikeAmplitudeAt c a N : ℝ)/(N+1 : ℕ)) atTop
        (𝓝 ((scale : ℝ)*t.val)) := by
  filter_upwards [positiveSpikeProcess_ae_row_shape t scale c,
    positiveSpikeProcess_ae_ovLimit t scale c] with a hshape hOV
  have heq : (fun N => positiveSpikeRow N c (positiveSpikeAmplitudeAt c a N)) = a :=
    funext fun N => (hshape N).symm
  apply (ovLimit_positiveSpikeRow_iff c (positiveSpikeAmplitudeAt c a)
    (scale*positiveSpikeTheta t)).mp
  simpa only [heq,positiveSpikeTheta] using hOV

theorem positiveSpikeProcess_orbitalPrefixLaw_ae_tendsto
    (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) :
    ∀ᵐ a ∂(positiveSpikeProcess t scale c : Measure Draft.Array), ∀ k,
      Tendsto (fun n => orbitalPrefixLaw (.finite t) k n a) atTop
        (𝓝 (arrayPrefixLaw (positiveSpikeProcess t scale c) k)) := by
  have hθ : positiveSpikeTheta t ≠ 0 := positiveSpikeTheta_ne_zero t
  have hcancel : (scale*positiveSpikeTheta t)/positiveSpikeTheta t = scale :=
    mul_div_cancel_right₀ scale hθ
  filter_upwards [positiveSpikeProcess_ae_amplitude_limit t scale c,
    positiveSpikeProcess_orbitalPrefixLaw_eq_sampler_ae t scale c] with a ha hk
  intro k
  have hlim := tendsto_positiveSpikePrefixSamplerLaw t k c (positiveSpikeAmplitudeAt c a)
    (scale*positiveSpikeTheta t) ha
  dsimp only [positiveSpikeTheta] at hlim hcancel
  rw [hcancel] at hlim
  have hshift : Tendsto (fun n : ℕ => k+n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat k
  have h := hlim.comp hshift
  convert h using 1
  funext n
  exact hk k n

theorem positiveSpikeProcess_extremal (t : PositiveTheta) (scale : ℝ≥0) (c : ℝ) :
    Extremal (dixonAnderson (.finite t)) (positiveSpikeProcess t scale c) :=
  extremal_of_orbitalPrefixLaw_ae_tendsto (.finite t) _
    (positiveSpikeProcess_coherent t scale c)
    (positiveSpikeProcess_orbitalPrefixLaw_ae_tendsto t scale c)

end OrbitalBeta
