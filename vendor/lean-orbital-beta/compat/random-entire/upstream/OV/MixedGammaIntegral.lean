module

public import OV.GammaRootIntegral

/-! # Normalized Gamma products with one distinguished shape -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

theorem integrable_gammaPDFReal_rate (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) (volume : Measure ℝ) := by
  constructor
  · exact (measurable_gammaPDFReal a r).aestronglyMeasurable
  · apply (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (gammaPDFReal_nonneg ha hr))).mpr
    change (∫⁻ u : ℝ, gammaPDF a r u) < ∞
    rw [lintegral_gammaPDF_eq_one ha hr]
    exact ENNReal.one_lt_top

theorem gammaMeasure_ae_pos_rate (a r : ℝ) : ∀ᵐ t ∂gammaMeasure a r, 0 < t := by
  have hn : gammaMeasure a r (Iio 0) = 0 := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have hz : gammaMeasure a r ({0} : Set ℝ) = 0 := by
    unfold gammaMeasure
    exact measure_singleton 0
  rw [ae_iff]
  have he : {t : ℝ | ¬0 < t} = Set.Iio 0 ∪ {0} := by
    ext t
    simp only [mem_ofPred_eq, not_lt, mem_union, Set.mem_Iio, mem_singleton_iff]
    exact le_iff_lt_or_eq
  rw [he]
  exact measure_union_null hn hz

def mixedGammaShape (N : ℕ) (σ θ : ℝ) : Fin (N + 1) → ℝ := Fin.lastCases σ (fun _ => θ)

noncomputable def mixedGammaPDFReal (N : ℕ) (σ θ ψ : ℝ) (u : Fin (N + 1) → ℝ) : ℝ :=
  ∏ j, gammaPDFReal (mixedGammaShape N σ θ j) ψ (u j)

theorem mixedGammaShape_pos (N : ℕ) (σ θ : ℝ) (hσ : 0 < σ) (hθ : 0 < θ) :
    ∀ j, 0 < mixedGammaShape N σ θ j := by
  intro j
  induction j using Fin.lastCases <;> simp [mixedGammaShape, hσ, hθ]

theorem lintegral_mixedGammaPDFReal (N : ℕ) (σ θ ψ : ℝ)
    (hσ : 0 < σ) (hθ : 0 < θ) (hψ : 0 < ψ) :
    ∫⁻ u in {u : Fin (N + 1) → ℝ | ∀ j, 0 < u j},
      ENNReal.ofReal (mixedGammaPDFReal N σ θ ψ u) = 1 := by
  let μ (j : Fin (N + 1)) := gammaMeasure (mixedGammaShape N σ θ j) ψ
  have : ∀ j, IsProbabilityMeasure (μ j) :=
    fun j => isProbabilityMeasure_gammaMeasure (mixedGammaShape_pos N σ θ hσ hθ j) hψ
  have hpos : MeasurableSet {u : Fin (N + 1) → ℝ | ∀ j, 0 < u j} := by
    simpa only [ofPred_forall] using MeasurableSet.iInter
      (fun j => measurableSet_lt measurable_const (measurable_pi_apply j))
  have hae : ∀ᵐ u ∂Measure.pi μ, ∀ j, 0 < u j := by
    apply ae_all_iff.mpr
    intro j
    exact (measurePreserving_eval μ j).quasiMeasurePreserving.ae
      (gammaMeasure_ae_pos_rate (mixedGammaShape N σ θ j) ψ)
  have he : (Measure.pi μ) {u | ∀ j, 0 < u j} = 1 := (mem_ae_iff_prob_eq_one hpos).mp hae
  have hd : Measure.pi μ = (volume : Measure (Fin (N + 1) → ℝ)).withDensity
      (fun u => ENNReal.ofReal (mixedGammaPDFReal N σ θ ψ u)) :=
    OV.finiteProduct_withDensity (fun j => gammaPDFReal (mixedGammaShape N σ θ j) ψ)
      (fun j => integrable_gammaPDFReal_rate _ ψ (mixedGammaShape_pos N σ θ hσ hθ j) hψ)
      (fun j => gammaPDFReal_nonneg (mixedGammaShape_pos N σ θ hσ hθ j) hψ)
  rw [hd, withDensity_apply _ hpos] at he
  exact he

noncomputable def mixedGammaPrefactor (N : ℕ) (σ θ ψ : ℝ) : ℝ :=
  (ψ ^ σ / Real.Gamma σ) * (ψ ^ θ / Real.Gamma θ) ^ N

theorem mixedGammaPrefactor_pos (N : ℕ) (σ θ ψ : ℝ)
    (hσ : 0 < σ) (hθ : 0 < θ) (hψ : 0 < ψ) : 0 < mixedGammaPrefactor N σ θ ψ := by
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hψ _) (Real.Gamma_pos_of_pos hσ))
    (pow_pos (div_pos (Real.rpow_pos_of_pos hψ _) (Real.Gamma_pos_of_pos hθ)) N)

theorem mixedGammaPDFReal_explicit (N : ℕ) (σ θ ψ : ℝ) (u : Fin (N + 1) → ℝ)
    (hu : ∀ j, 0 < u j) :
    mixedGammaPDFReal N σ θ ψ u = mixedGammaPrefactor N σ θ ψ *
      ((∏ i : Fin N, (u i.castSucc) ^ (θ - 1)) * (u (Fin.last N)) ^ (σ - 1)) *
        Real.exp (-ψ * ∑ j, u j) := by
  unfold mixedGammaPDFReal
  rw [Fin.prod_univ_castSucc]
  simp only [mixedGammaShape, Fin.lastCases_castSucc, Fin.lastCases_last]
  simp_rw [gammaPDFReal, ite_eq_left (hu _).le, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum, Fin.sum_univ_castSucc, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have he : -ψ * ((∑ i : Fin N, u i.castSucc) + u (Fin.last N)) =
      -(ψ * ∑ i : Fin N, u i.castSucc) + -(ψ * u (Fin.last N)) := by ring
  rw [mixedGammaPrefactor, he, Real.exp_add]
  ring

end OV.Orbital
