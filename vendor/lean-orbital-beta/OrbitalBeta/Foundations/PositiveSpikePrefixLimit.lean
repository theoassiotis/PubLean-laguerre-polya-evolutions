module

public import OrbitalBeta.Foundations.PositiveSpikeProcess
public import OrbitalBeta.Boundary.ExtremalOrbitalLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Weak prefix limits of the actual normalized-Gamma spike sampler. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators NNReal
namespace OrbitalBeta.Foundations
open Draft

def positiveSpikePrefixSample (k N : ℕ) (c : ℝ) (s : ℝ≥0) (g : ℕ → ℝ) : OrbitalPrefix (k+1) :=
  rowsPrefix (k+1) (fun i => positiveSpikeRow i.val c
    (Real.toNNReal ((s : ℝ)*(∑ j : Fin (i.val+1), g j)/(∑ j : Fin (N+1), g j))))

lemma measurable_positiveSpikePrefixSample_joint (k N : ℕ) (c : ℝ) :
    Measurable (fun p : ℝ≥0 × (ℕ → ℝ) => positiveSpikePrefixSample k N c p.1 p.2) := by
  apply (measurable_rowsPrefix (k+1)).comp
  apply Measurable.of_eval
  intro i
  apply (continuous_positiveSpikeRow i.val c).measurable.comp
  exact measurable_real_toNNReal.comp ((measurable_fst.coe_nnreal_real.mul
    (Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j.val).comp measurable_snd)).div
      (Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j.val).comp measurable_snd))

lemma measurable_positiveSpikePrefixSample (k N : ℕ) (c : ℝ) (s : ℝ≥0) :
    Measurable (positiveSpikePrefixSample k N c s) :=
  (measurable_positiveSpikePrefixSample_joint k N c).comp
    (f := fun g : ℕ → ℝ => (s, g)) (measurable_const.prodMk measurable_id)

def positiveSpikePrefixSamplerLaw (t : PositiveTheta) (k N : ℕ) (c : ℝ) (s : ℝ≥0) :
    ProbabilityMeasure (OrbitalPrefix (k+1)) :=
  ((positiveSpikeInput t).map (positiveSpikePrefixSample k N c s)).toProbabilityMeasure

lemma prefixProjection_positiveSpikePrefixSample (k L N : ℕ) (hkL : k ≤ L)
    (c : ℝ) (s : ℝ≥0) (g : ℕ → ℝ) :
    prefixProjection k L hkL (positiveSpikePrefixSample L N c s g) =
      positiveSpikePrefixSample k N c s g := by
  simp only [prefixProjection,positiveSpikePrefixSample,prefixRows_rowsPrefix,Fin.val_castLE]

lemma positiveSpikePrefixSample_top (k N : ℕ) (c : ℝ) (s : ℝ≥0) (g : ℕ → ℝ) :
    (positiveSpikePrefixSample k N c s g).2 = positiveSpikeRow k c
      (Real.toNNReal ((s : ℝ)*(∑ j : Fin (k+1), g j)/(∑ j : Fin (N+1), g j))) := rfl

lemma arrayPrefix_positiveSpikeArray (k : ℕ) (scale : ℝ≥0) (c : ℝ) (g : ℕ → ℝ) :
    arrayPrefix k (positiveSpikeArray scale c g) =
      rowsPrefix (k+1) (fun i => positiveSpikeRow i.val c
        (Real.toNNReal ((scale : ℝ)*∑ j : Fin (i.val+1), g j))) := by
  rw [← rowsPrefix_prefixRows (k+1) (arrayPrefix k (positiveSpikeArray scale c g))]
  congr 1
  funext i
  rw [arrayPrefix_row]
  rfl

/-- The sampler convergence is deterministic once the Gamma average has its actual limit. -/
theorem tendsto_positiveSpikePrefixSample (t : PositiveTheta) (k : ℕ) (c : ℝ)
    (s : ℕ → ℝ≥0) (a : ℝ≥0)
    (hs : Tendsto (fun N => (s N : ℝ)/(N+1 : ℕ)) atTop (𝓝 (a : ℝ)))
    (g : ℕ → ℝ)
    (hg : Tendsto (fun N => (∑ j : Fin (N+1), g j)/(N+1 : ℕ)) atTop (𝓝 t.val)) :
    Tendsto (fun N => positiveSpikePrefixSample k N c (s N) g) atTop
      (𝓝 (arrayPrefix k (positiveSpikeArray (a/⟨t.val,t.property.le⟩) c g))) := by
  have hratio : Tendsto (fun N => (s N : ℝ)/(∑ j : Fin (N+1), g j)) atTop
      (𝓝 ((a : ℝ)/t.val)) := by
    apply (hs.div hg t.property.ne').congr'
    filter_upwards [] with N
    exact div_div_div_cancel_right₀ (by positivity : ((N+1 : ℕ) : ℝ) ≠ 0) _ _
  rw [arrayPrefix_positiveSpikeArray]
  apply ((continuous_rowsPrefix (k+1)).tendsto _).comp
  apply tendsto_pi_nhds.mpr
  intro i
  have hrow := ((continuous_positiveSpikeRow i.val c).tendsto _).comp
    ((continuous_real_toNNReal.tendsto _).comp
      (hratio.mul_const (∑ j : Fin (i.val+1), g j)))
  convert hrow using 1
  · funext N
    congr 2
    ring
  · rfl

set_option maxHeartbeats 800000 in
/-- Weak convergence of normalized Gamma prefix samplers to the explicit iid-Gamma process.
No Dixon--Anderson identification is used or assumed. -/
theorem tendsto_positiveSpikePrefixSamplerLaw (t : PositiveTheta) (k : ℕ) (c : ℝ)
    (s : ℕ → ℝ≥0) (a : ℝ≥0)
    (hs : Tendsto (fun N => (s N : ℝ)/(N+1 : ℕ)) atTop (𝓝 (a : ℝ))) :
    Tendsto (fun N => positiveSpikePrefixSamplerLaw t k N c (s N)) atTop
      (𝓝 (arrayPrefixLaw (positiveSpikeProcess t (a/⟨t.val,t.property.le⟩) c) k)) := by
  have hae : ∀ᵐ g ∂positiveSpikeInput t,
      Tendsto (fun N => positiveSpikePrefixSample k N c (s N) g) atTop
        (𝓝 (arrayPrefix k (positiveSpikeArray (a/⟨t.val,t.property.le⟩) c g))) := by
    filter_upwards [positiveSpikeInput_ae_average t] with g hg
    exact tendsto_positiveSpikePrefixSample t k c s a hs g hg
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mpr
  intro f
  have hleft (N : ℕ) :
      (∫ p, f p ∂(positiveSpikePrefixSamplerLaw t k N c (s N) : Measure (OrbitalPrefix (k+1)))) =
        ∫ g, f (positiveSpikePrefixSample k N c (s N) g) ∂positiveSpikeInput t :=
    integral_map (measurable_positiveSpikePrefixSample k N c (s N)).aemeasurable
      f.continuous.measurable.aestronglyMeasurable
  have hright :
      (∫ p, f p ∂(arrayPrefixLaw (positiveSpikeProcess t (a/⟨t.val,t.property.le⟩) c) k :
        Measure (OrbitalPrefix (k+1)))) =
      ∫ g, f (arrayPrefix k (positiveSpikeArray (a/⟨t.val,t.property.le⟩) c g)) ∂positiveSpikeInput t := by
    rw [integral_arrayPrefixLaw _ _ f f.continuous.measurable]
    exact integral_map (measurable_positiveSpikeArray _ c).aemeasurable
      (f.continuous.measurable.comp (measurable_arrayPrefix k)).aestronglyMeasurable
  simp only [hleft,hright]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro N
    exact (f.continuous.measurable.comp
      (measurable_positiveSpikePrefixSample k N c (s N))).aestronglyMeasurable
  · exact integrable_const _
  · intro N
    exact ae_of_all _ fun g => f.norm_coe_le_norm _
  · filter_upwards [hae] with g hg
    exact f.continuous.tendsto _ |>.comp hg

lemma positiveSpikePrefixSample_self_top_ae (t : PositiveTheta) (N : ℕ) (c : ℝ) (s : ℝ≥0) :
    ∀ᵐ g ∂positiveSpikeInput t,
      (positiveSpikePrefixSample N N c s g).2 = positiveSpikeRow N c s := by
  filter_upwards [positiveSpikeInput_ae_pos t] with g hg
  have hS : 0 < ∑ j : Fin (N+1), g j :=
    Finset.sum_pos' (fun j _ => (hg j).le) ⟨0,Finset.mem_univ _,hg 0⟩
  rw [positiveSpikePrefixSample_top]
  have heq : (s : ℝ)*(∑ j : Fin (N+1), g j)/(∑ j : Fin (N+1), g j) = (s : ℝ) := by
    field_simp
  rw [heq,Real.toNNReal_coe]

end OrbitalBeta.Foundations
