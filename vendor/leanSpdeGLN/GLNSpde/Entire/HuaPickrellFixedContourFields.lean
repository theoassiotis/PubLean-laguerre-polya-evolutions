import GLNSpde.Entire.HuaPickrellFixedContourMartingale
import GLNSpde.Entire.HuaPickrellSPDEJetBorel

/-! Jointly measurable versions of the exact bounded stopped spectral
fields used by the fixed-circle residue theorem. -/

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace GLNSpde
open Draft

def hpLogDriftDerivativeJet (s : ℂ) (f : Entire) (z : ℂ) : ℂ :=
  let L := deriv f.val z / f.val z
  let M := (deriv (deriv f.val) z * f.val z - (deriv f.val z)^2) / (f.val z)^2
  show ℂ from -2 * ((s.im : ℂ) + z) - 2 * (s.re : ℂ) * (L + z * M) -
    (2 * z * L^2 + z^2 * (2 * L * M))

theorem hpLogDriftDerivativeJet_eq (s : ℂ) (f : Entire) (z : ℂ) (hz : f.val z ≠ 0) :
    hpLogDriftDerivativeJet s f z = deriv (hpLogarithmicDrift s f) z := by
  let L := logDeriv f.val
  let M := (deriv (deriv f.val) z * f.val z - (deriv f.val z)^2) / (f.val z)^2
  have hL : HasDerivAt L M z := by
    rw [show L = (deriv f.val / f.val) from funext (logDeriv_apply f.val)]
    simpa only [M, pow_two] using
      ((differentiable_deriv_entire f z).hasDerivAt.div (f.prop z).hasDerivAt hz)
  have hZ : HasDerivAt (fun x : ℂ => x) 1 z := hasDerivAt_id z
  have h₁ : deriv (fun r => r * L r) z = L z + z * M := by
    simpa only [one_mul] using (hZ.fun_mul hL).deriv
  have h₂ : deriv (fun r => r^2 * (L r)^2) z = 2 * z * (L z)^2 + z^2 * (2 * L z * M) := by
    simpa only [Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ)-1 = 1 by decide, pow_one, mul_one] using
      ((hZ.pow 2).fun_mul (hL.pow 2)).deriv
  rw [deriv_hpLogarithmicDrift s f z hz]
  change hpLogDriftDerivativeJet s f z = -2 * ((s.im : ℂ) + z) -
    2 * (s.re : ℂ) * deriv (fun r => r * L r) z - deriv (fun r => r^2 * (L r)^2) z
  rw [h₁, h₂]
  rfl

theorem measurable_hpLogDriftDerivativeJet (s : ℂ) :
    Measurable (fun q : Entire × ℂ => hpLogDriftDerivativeJet s q.1 q.2) := by
  have h₀ := continuous_entire_eval.measurable
  have h₁ : Measurable (fun q : Entire × ℂ => deriv q.1.val q.2) :=
    (continuous_entire_eval.comp
      ((continuous_entireDeriv.comp continuous_fst).prodMk continuous_snd)).measurable
  have h₂ : Measurable (fun q : Entire × ℂ => deriv (deriv q.1.val) q.2) :=
    (continuous_entire_eval.comp
      (((continuous_entireDeriv.comp continuous_entireDeriv).comp continuous_fst).prodMk
        continuous_snd)).measurable
  let L (q : Entire × ℂ) := deriv q.1.val q.2 / q.1.val q.2
  let M (q : Entire × ℂ) :=
    (deriv (deriv q.1.val) q.2 * q.1.val q.2 - (deriv q.1.val q.2)^2) / (q.1.val q.2)^2
  have hL : Measurable L := h₁.div h₀
  have hM : Measurable M := ((h₂.mul h₀).sub (h₁.pow_const 2)).div (h₀.pow_const 2)
  change Measurable (fun q : Entire × ℂ => -2 * ((s.im : ℂ) + q.2) -
    2 * (s.re : ℂ) * (L q + q.2 * M q) - (2 * q.2 * (L q)^2 + q.2^2 * (2 * L q * M q)))
  fun_prop

def hpLogNoiseBracketJet (f : Entire) (z w : ℂ) : ℂ :=
  2 * ((deriv (fun a => deriv (covariationDensity f.val a) w) z * f.val w -
    deriv (fun a => covariationDensity f.val a w) z * deriv f.val w) * f.val z -
    (deriv (covariationDensity f.val z) w * f.val w -
      covariationDensity f.val z w * deriv f.val w) * deriv f.val z) /
    (f.val z ^ 2 * f.val w ^ 2)

theorem hpLogNoiseBracketJet_eq (f : LP (1/2)) (z w : ℂ)
    (hz : f.val.val z ≠ 0) (hw : f.val.val w ≠ 0) :
    hpLogNoiseBracketJet f.val z w = hpLogarithmicNoiseBracketDensity f z w :=
  (logarithmicCovariationMixedDeriv_eq_jets 2 f.val z w hz hw).symm

theorem measurable_hpLogNoiseBracketJet :
    Measurable (fun q : Entire × (ℂ × ℂ) => hpLogNoiseBracketJet q.1 q.2.1 q.2.2) := by
  let J₁ (q : Entire × (ℂ × ℂ)) : Entire × ℂ := (q.1, q.2.1)
  let J₂ (q : Entire × (ℂ × ℂ)) : Entire × ℂ := (q.1, q.2.2)
  have hJ₁ : Continuous J₁ := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hJ₂ : Continuous J₂ := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hF₁ := (continuous_entire_eval.comp hJ₁).measurable
  have hF₂ := (continuous_entire_eval.comp hJ₂).measurable
  have hd₁ : Measurable (fun q : Entire × (ℂ × ℂ) => deriv q.1.val q.2.1) :=
    (continuous_entire_eval.comp ((continuous_entireDeriv.comp hJ₁.fst).prodMk hJ₁.snd)).measurable
  have hd₂ : Measurable (fun q : Entire × (ℂ × ℂ) => deriv q.1.val q.2.2) :=
    (continuous_entire_eval.comp ((continuous_entireDeriv.comp hJ₂.fst).prodMk hJ₂.snd)).measurable
  have hC := continuous_covariationDensity_entire.measurable
  have hC₁ := continuous_covariationDensity_deriv_left.measurable
  have hC₂ := continuous_covariationDensity_deriv_right.measurable
  have hC₁₂ := continuous_covariationDensity_deriv_mixed.measurable
  exact (measurable_const.mul
    ((((hC₁₂.mul hF₂).sub (hC₁.mul hd₂)).mul hF₁).sub
      (((hC₂.mul hF₂).sub (hC.mul hd₂)).mul hd₁))).div ((hF₁.pow_const 2).mul (hF₂.pow_const 2))

/-- A globally measurable jet version of the exact differentiated log
increment. It equals the canonical residual at any spectral point whose
whole stopped prefix survives the nonvanishing localization. -/
def hpFixedContourLogResidualJet (s : ℂ) (τ : Path (LP (1/2)) → Time)
    (E : Set (Path (LP (1/2)))) (t : Time) (p : Path (LP (1/2))) (z : ℂ) : ℂ :=
  E.indicator (fun p =>
    logDeriv (p (min t (τ p))).val.val z - logDeriv (p 0).val.val z -
      ∫ q in (0 : ℝ)..((min t (τ p) : Time) : ℝ),
        hpLogDriftDerivativeJet s (p q.toNNReal).val z) p

/-- The corresponding globally measurable exact-bracket version. -/
def hpFixedContourLogCompensatorJet (τ : Path (LP (1/2)) → Time)
    (E : Set (Path (LP (1/2)))) (t : Time) (p : Path (LP (1/2))) (z w : ℂ) : ℂ :=
  E.indicator (fun p => ∫ q in (0 : ℝ)..((min t (τ p) : Time) : ℝ),
    hpLogNoiseBracketJet (p q.toNNReal).val z w) p

theorem hpFixedContourLogResidualJet_eq (s : ℂ) (τ : Path (LP (1/2)) → Time)
    (E : Set (Path (LP (1/2)))) (t : Time) (p : Path (LP (1/2))) (z : ℂ)
    (h : p ∈ E → ∀ u ≤ min t (τ p), (p u).val.val z ≠ 0) :
    hpFixedContourLogResidualJet s τ E t p z =
      hpFixedContourLogResidual s id (fun _ => 0) (fun t p => min t (τ p)) E t p z := by
  by_cases hp : p ∈ E
  · simp only [hpFixedContourLogResidualJet, hpFixedContourLogResidual, indicator_of_mem hp,
      id_eq, NNReal.coe_zero]
    congr 1
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le (NNReal.coe_nonneg _)] at hq
    exact hpLogDriftDerivativeJet_eq s (p q.toNNReal).val z
      (h hp q.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hq.2))
  · simp only [hpFixedContourLogResidualJet, hpFixedContourLogResidual, indicator_of_notMem hp]

theorem hpFixedContourLogCompensatorJet_eq (τ : Path (LP (1/2)) → Time)
    (E : Set (Path (LP (1/2)))) (t : Time) (p : Path (LP (1/2))) (z w : ℂ)
    (h₁ : p ∈ E → ∀ u ≤ min t (τ p), (p u).val.val z ≠ 0)
    (h₂ : p ∈ E → ∀ u ≤ min t (τ p), (p u).val.val w ≠ 0) :
    hpFixedContourLogCompensatorJet τ E t p z w =
      hpFixedContourLogCompensator id (fun _ => 0) (fun t p => min t (τ p)) E t p z w := by
  by_cases hp : p ∈ E
  · simp only [hpFixedContourLogCompensatorJet, hpFixedContourLogCompensator,
      indicator_of_mem hp, id_eq, NNReal.coe_zero]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le (NNReal.coe_nonneg _)] at hq
    have hqt := Real.toNNReal_le_iff_le_coe.mpr hq.2
    exact hpLogNoiseBracketJet_eq _ z w (h₁ hp _ hqt) (h₂ hp _ hqt)
  · simp only [hpFixedContourLogCompensatorJet, hpFixedContourLogCompensator, indicator_of_notMem hp]

def hpLogDriftJetBound (s : ℂ) (δ R Z : ℝ) : ℝ :=
  let L := R / δ
  let M := 2 * R^2 / δ^2
  show ℝ from 2 * (|s.im| + Z) + 2 * |s.re| * (L + Z * M) +
    (2 * Z * L^2 + Z^2 * (2 * L * M))

theorem norm_hpLogDeriv_le (f : Entire) (z : ℂ) {δ R : ℝ} (hδ : 0 < δ)
    (hf : δ ≤ ‖f.val z‖) (hD : ‖deriv f.val z‖ ≤ R) :
    ‖logDeriv f.val z‖ ≤ R / δ := by
  rw [logDeriv_apply, norm_div]
  exact div_le_div_of_nonneg_right hD (by positivity) |>.trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans hD) hδ hf)

theorem norm_hpLogDriftDerivativeJet_le (s : ℂ) (f : Entire) (z : ℂ) {δ R Z : ℝ}
    (hδ : 0 < δ) (hf : δ ≤ ‖f.val z‖) (hF : ‖f.val z‖ ≤ R)
    (hD : ‖deriv f.val z‖ ≤ R) (hD₂ : ‖deriv (deriv f.val) z‖ ≤ R) (hZ : ‖z‖ ≤ Z) :
    ‖hpLogDriftDerivativeJet s f z‖ ≤ hpLogDriftJetBound s δ R Z := by
  let L := deriv f.val z / f.val z
  let M := (deriv (deriv f.val) z * f.val z - (deriv f.val z)^2) / (f.val z)^2
  have hR : 0 ≤ R := (norm_nonneg _).trans hF
  have hZ₀ : 0 ≤ Z := (norm_nonneg _).trans hZ
  have hL : ‖L‖ ≤ R / δ := norm_hpLogDeriv_le f z hδ hf hD
  have hM : ‖M‖ ≤ 2 * R^2 / δ^2 := by
    have hN : ‖deriv (deriv f.val) z * f.val z - (deriv f.val z)^2‖ ≤ 2 * R^2 := by
      calc
        _ ≤ ‖deriv (deriv f.val) z * f.val z‖ + ‖(deriv f.val z)^2‖ := norm_sub_le _ _
        _ ≤ R * R + R^2 := by simp only [norm_mul, norm_pow]; gcongr
        _ = _ := by ring
    have hDen : δ^2 ≤ ‖f.val z‖^2 := by gcongr
    dsimp only [M]
    rw [norm_div, norm_pow]
    exact (div_le_div_of_nonneg_right hN (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hDen)
  have hA : ‖-2 * ((s.im : ℂ) + z)‖ ≤ 2 * (|s.im| + Z) := by
    simp only [norm_mul, norm_neg, norm_ofNat]
    apply mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    rw [Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have hB : ‖2 * (s.re : ℂ) * (L + z * M)‖ ≤ 2 * |s.re| * (R / δ + Z * (2 * R^2 / δ^2)) := by
    simp only [norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    simp only [norm_mul]
    gcongr
  have hC : ‖2 * z * L^2 + z^2 * (2 * L * M)‖ ≤
      2 * Z * (R / δ)^2 + Z^2 * (2 * (R / δ) * (2 * R^2 / δ^2)) := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul, norm_pow, norm_ofNat]
    gcongr
  change ‖-2 * ((s.im : ℂ) + z) - 2 * (s.re : ℂ) * (L + z * M) -
    (2 * z * L^2 + z^2 * (2 * L * M))‖ ≤ _
  exact (norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hA hB)) hC)

theorem norm_hpLogNoiseBracketJet_le (f : Entire) (z w : ℂ) {δ R : ℝ}
    (hδ : 0 < δ) (hz : δ ≤ ‖f.val z‖) (hw : δ ≤ ‖f.val w‖)
    (hFz : ‖f.val z‖ ≤ R) (hFw : ‖f.val w‖ ≤ R)
    (hDz : ‖deriv f.val z‖ ≤ R) (hDw : ‖deriv f.val w‖ ≤ R)
    (hC : ‖covariationDensity f.val z w‖ ≤ R)
    (hCz : ‖deriv (fun a => covariationDensity f.val a w) z‖ ≤ R)
    (hCw : ‖deriv (covariationDensity f.val z) w‖ ≤ R)
    (hCzw : ‖deriv (fun a => deriv (covariationDensity f.val a) w) z‖ ≤ R) :
    ‖hpLogNoiseBracketJet f z w‖ ≤ 8 * R^3 / δ^4 := by
  let A :=
    deriv (fun a => deriv (covariationDensity f.val a) w) z * f.val w -
    deriv (fun a => covariationDensity f.val a w) z * deriv f.val w
  let B := deriv (covariationDensity f.val z) w * f.val w -
    covariationDensity f.val z w * deriv f.val w
  have hR : 0 ≤ R := (norm_nonneg _).trans hFz
  have hA : ‖A‖ ≤ 2 * R^2 := by
    change ‖_ - _‖ ≤ _
    apply (norm_sub_le _ _).trans
    simp only [norm_mul]
    calc
      _ ≤ R * R + R * R := by gcongr
      _ = _ := by ring
  have hB : ‖B‖ ≤ 2 * R^2 := by
    change ‖_ - _‖ ≤ _
    apply (norm_sub_le _ _).trans
    simp only [norm_mul]
    calc
      _ ≤ R * R + R * R := by gcongr
      _ = _ := by ring
  have hAB : ‖A * f.val z - B * deriv f.val z‖ ≤ 4 * R^3 := by
    apply (norm_sub_le _ _).trans
    simp only [norm_mul]
    calc
      _ ≤ (2 * R^2) * R + (2 * R^2) * R := by gcongr
      _ = _ := by ring
  have hDen : δ^4 ≤ ‖f.val z‖^2 * ‖f.val w‖^2 := by
    calc
      δ^4 = δ^2 * δ^2 := by ring
      _ ≤ _ := by gcongr
  change ‖(2 : ℂ) * (A * f.val z - B * deriv f.val z) / (f.val z^2 * f.val w^2)‖ ≤ _
  simp only [norm_div, norm_mul, norm_pow, norm_ofNat]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAB (by positivity))
    (by positivity)).trans
  convert div_le_div_of_nonneg_left (a := 2 * (4 * R^3)) (by positivity) (by positivity) hDen using 1
  ring

private instance : TopologicalSpace.MetrizableSpace (LP (1/2)) :=
  ((Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).comp
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LP (1/2) → Entire))).metrizableSpace

private instance : SecondCountableTopology (LP (1/2)) :=
  ((Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : Entire → C(ℂ, ℂ))).comp
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : LP (1/2) → Entire))).secondCountableTopology

theorem measurable_hpLogDeriv_state :
    Measurable (fun q : LP (1/2) × ℂ => logDeriv q.1.val.val q.2) := by
  let J (q : LP (1/2) × ℂ) : Entire × ℂ := (q.1.val, q.2)
  have hJ : Continuous J := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have h₁ : Measurable (fun q : LP (1/2) × ℂ => deriv q.1.val.val q.2) :=
    (continuous_entire_eval.comp ((continuous_entireDeriv.comp hJ.fst).prodMk hJ.snd)).measurable
  exact h₁.div (continuous_entire_eval.comp hJ).measurable

/-- The stopped log residual admits a jointly measurable version on the
entire spectral plane in the raw chronological filtration. -/
theorem measurable_hpFixedContourLogResidualJet (s : ℂ) (τ : Path (LP (1/2)) → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (E : Set (Path (LP (1/2)))) (hE : MeasurableSet[pathFiltration 0] E) (t : Time) :
    @Measurable (Path (LP (1/2)) × ℂ) ℂ ((pathFiltration (S := LP (1/2)) t).prod inferInstance) _
      (fun q => hpFixedContourLogResidualJet s τ E t q.1 q.2) := by
  let J (q : LP (1/2) × ℂ) : Entire × ℂ := (q.1.val, q.2)
  let A := (fun q : Entire × ℂ => hpLogDriftDerivativeJet s q.1 q.2) ∘ J
  have hJ : Measurable J := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hA : Measurable A := (measurable_hpLogDriftDerivativeJet s).comp hJ
  have hI := measurable_stoppedTimeIntegral_prod (S := LP (1/2)) (Z := ℂ) (E := ℂ)
    (τ := τ) (A := A) hτ hA t
  let : MeasurableSpace (Path (LP (1/2))) := pathFiltration t
  have hb : Measurable (fun q : Path (LP (1/2)) × ℂ => min t (τ q.1)) :=
    (measurable_stoppedTime_pathFiltration hτ t).comp measurable_fst
  have hStop := measurable_pastPathEval t hb
  have hbt (p : Path (LP (1/2))) : min (min t (τ p)) t = min t (τ p) :=
    min_eq_left (min_le_left _ _)
  simp_rw [hbt] at hStop
  have hFirst := measurable_hpLogDeriv_state.comp (hStop.prodMk measurable_snd)
  have hInit := measurable_hpLogDeriv_state.comp
    (((pathFiltration_measurable_eval (S := LP (1/2)) 0 t bot_le).comp measurable_fst).prodMk
      measurable_snd)
  have he : MeasurableSet (Prod.fst ⁻¹' E : Set (Path (LP (1/2)) × ℂ)) :=
    (pathFiltration.mono (show (0 : Time) ≤ t from bot_le) E hE).preimage measurable_fst
  have hM := ((hFirst.sub hInit).sub hI).indicator he
  convert hM using 1
  funext q
  by_cases hq : q.1 ∈ E
  · simp only [hpFixedContourLogResidualJet, timeIntegral, A, J, Function.comp_apply, Pi.sub_apply,
      indicator_of_mem hq, indicator_of_mem (show q ∈ Prod.fst ⁻¹' E from hq)]
  · simp only [hpFixedContourLogResidualJet, indicator_of_notMem hq,
      indicator_of_notMem (show q ∉ Prod.fst ⁻¹' E from hq)]

/-- Joint raw-past measurability of the bilinear bracket version. -/
theorem measurable_hpFixedContourLogCompensatorJet (τ : Path (LP (1/2)) → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (E : Set (Path (LP (1/2)))) (hE : MeasurableSet[pathFiltration 0] E) (t : Time) :
    @Measurable (Path (LP (1/2)) × (ℂ × ℂ)) ℂ
      ((pathFiltration (S := LP (1/2)) t).prod inferInstance) _
      (fun q => hpFixedContourLogCompensatorJet τ E t q.1 q.2.1 q.2.2) := by
  let J (q : LP (1/2) × (ℂ × ℂ)) : Entire × (ℂ × ℂ) := (q.1.val, q.2)
  let A := (fun q : Entire × (ℂ × ℂ) => hpLogNoiseBracketJet q.1 q.2.1 q.2.2) ∘ J
  have hJ : Measurable J := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hA : Measurable A := measurable_hpLogNoiseBracketJet.comp hJ
  have hI := measurable_stoppedTimeIntegral_prod (S := LP (1/2)) (Z := ℂ × ℂ) (E := ℂ)
    (τ := τ) (A := A) hτ hA t
  let : MeasurableSpace (Path (LP (1/2))) := pathFiltration t
  have he : MeasurableSet (Prod.fst ⁻¹' E : Set (Path (LP (1/2)) × (ℂ × ℂ))) :=
    (pathFiltration.mono (show (0 : Time) ≤ t from bot_le) E hE).preimage measurable_fst
  convert hI.indicator he using 1
  funext q
  by_cases hq : q.1 ∈ E
  · simp only [hpFixedContourLogCompensatorJet, timeIntegral, A, J, Function.comp_apply,
      indicator_of_mem hq, indicator_of_mem (show q ∈ Prod.fst ⁻¹' E from hq)]
  · simp only [hpFixedContourLogCompensatorJet, indicator_of_notMem hq,
      indicator_of_notMem (show q ∉ Prod.fst ⁻¹' E from hq)]

private theorem norm_hpFixedContourLogResidualJet_le (s : ℂ) (τ : Path (LP (1/2)) → Time)
    (E : Set (Path (LP (1/2)))) (t : Time) (p : Path (LP (1/2))) (z : ℂ)
    {δ R Z : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (hZ : ‖z‖ ≤ Z)
    (h : p ∈ E → ∀ u ≤ min t (τ p),
      δ ≤ ‖(p u).val.val z‖ ∧ ‖(p u).val.val z‖ ≤ R ∧
      ‖deriv (p u).val.val z‖ ≤ R ∧ ‖deriv (deriv (p u).val.val) z‖ ≤ R) :
    ‖hpFixedContourLogResidualJet s τ E t p z‖ ≤
      R / δ + R / δ + hpLogDriftJetBound s δ R Z * (t : ℝ) := by
  let D := hpLogDriftJetBound s δ R Z
  have hZ₀ : 0 ≤ Z := (norm_nonneg _).trans hZ
  have hD : 0 ≤ D := by unfold D hpLogDriftJetBound; positivity
  by_cases hp : p ∈ E
  · let v := min t (τ p)
    have hv (q : ℝ) (hq : q ∈ uIcc (0 : ℝ) (v : ℝ)) : q.toNNReal ≤ v := by
      rw [uIcc_of_le v.coe_nonneg] at hq
      exact Real.toNNReal_le_iff_le_coe.mpr hq.2
    have hNorm₀ := h hp 0 bot_le
    have hNorm₁ := h hp v le_rfl
    have hInt : ‖∫ q in (0 : ℝ)..(v : ℝ), hpLogDriftDerivativeJet s (p q.toNNReal).val z‖ ≤
        D * (t : ℝ) := by
      have hB : ∀ q ∈ uIoc (0 : ℝ) (v : ℝ),
          ‖hpLogDriftDerivativeJet s (p q.toNNReal).val z‖ ≤ D := by
        intro q hq
        obtain ⟨hFloor, hF, hF₁, hF₂⟩ := h hp _ (hv q (uIoc_subset_uIcc hq))
        exact norm_hpLogDriftDerivativeJet_le s (p q.toNNReal).val z hδ hFloor hF hF₁ hF₂ hZ
      apply (intervalIntegral.norm_integral_le_of_norm_le_const hB).trans
      rw [sub_zero, abs_of_nonneg v.coe_nonneg]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left t (τ p)) hD
    simp only [hpFixedContourLogResidualJet, indicator_of_mem hp]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        (norm_hpLogDeriv_le (p v).val z hδ hNorm₁.1 hNorm₁.2.2.1)
        (norm_hpLogDeriv_le (p 0).val z hδ hNorm₀.1 hNorm₀.2.2.1))) hInt)
  · simp only [hpFixedContourLogResidualJet, indicator_of_notMem hp, norm_zero]
    change 0 ≤ R / δ + R / δ + D * (t : ℝ)
    positivity

private theorem norm_hpFixedContourLogCompensatorJet_le (τ : Path (LP (1/2)) → Time)
    (E : Set (Path (LP (1/2)))) (t : Time) (p : Path (LP (1/2))) (z w : ℂ)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hF : p ∈ E → ∀ u ≤ min t (τ p),
      (δ ≤ ‖(p u).val.val z‖ ∧ ‖(p u).val.val z‖ ≤ R ∧ ‖deriv (p u).val.val z‖ ≤ R) ∧
      (δ ≤ ‖(p u).val.val w‖ ∧ ‖(p u).val.val w‖ ≤ R ∧ ‖deriv (p u).val.val w‖ ≤ R))
    (hC : p ∈ E → ∀ u : Time, 0 < u → u ≤ min t (τ p) →
      ‖covariationDensity (p u).val.val z w‖ ≤ R ∧
      ‖deriv (fun a => covariationDensity (p u).val.val a w) z‖ ≤ R ∧
      ‖deriv (covariationDensity (p u).val.val z) w‖ ≤ R ∧
      ‖deriv (fun a => deriv (covariationDensity (p u).val.val a) w) z‖ ≤ R) :
    ‖hpFixedContourLogCompensatorJet τ E t p z w‖ ≤ (8 * R^3 / δ^4) * (t : ℝ) := by
  by_cases hp : p ∈ E
  · let v := min t (τ p)
    have hv (q : ℝ) (hq : q ∈ uIoc (0 : ℝ) (v : ℝ)) :
        0 < q.toNNReal ∧ q.toNNReal ≤ v := by
      rw [uIoc_of_le v.coe_nonneg] at hq
      exact ⟨Real.toNNReal_pos.mpr hq.1, Real.toNNReal_le_iff_le_coe.mpr hq.2⟩
    simp only [hpFixedContourLogCompensatorJet, indicator_of_mem hp]
    have hB : ∀ q ∈ uIoc (0 : ℝ) (v : ℝ), ‖hpLogNoiseBracketJet (p q.toNNReal).val z w‖ ≤
        8 * R^3 / δ^4 := by
      intro q hq
      have hqt := hv q hq
      obtain ⟨⟨hFloor₁, hn₁, hD₁⟩, hFloor₂, hn₂, hD₂⟩ := hF hp _ hqt.2
      obtain ⟨h₀, h₁, h₂, h₁₂⟩ := hC hp _ hqt.1 hqt.2
      exact norm_hpLogNoiseBracketJet_le (p q.toNNReal).val z w hδ
        hFloor₁ hFloor₂ hn₁ hn₂ hD₁ hD₂ h₀ h₁ h₂ h₁₂
    apply (intervalIntegral.norm_integral_le_of_norm_le_const hB).trans
    rw [sub_zero, abs_of_nonneg v.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left t (τ p)) (by positivity)
  · simp only [hpFixedContourLogCompensatorJet, indicator_of_notMem hp, norm_zero]
    positivity

def hpTruncateContourField (C : ℝ) (z : ℂ) : ℂ :=
  {z : ℂ | ‖z‖ ≤ C}.indicator id z

theorem measurable_hpTruncateContourField (C : ℝ) :
    Measurable (hpTruncateContourField C) :=
  measurable_id.indicator (measurableSet_le continuous_norm.measurable measurable_const)

theorem norm_hpTruncateContourField_le {C : ℝ} (hC : 0 ≤ C) (z : ℂ) :
    ‖hpTruncateContourField C z‖ ≤ C := by
  by_cases h : z ∈ {z : ℂ | ‖z‖ ≤ C}
  · rw [hpTruncateContourField, indicator_of_mem h]
    exact h
  · rw [hpTruncateContourField, indicator_of_notMem h, norm_zero]
    exact hC

theorem hpTruncateContourField_eq {C : ℝ} {z : ℂ} (h : ‖z‖ ≤ C) :
    hpTruncateContourField C z = z :=
  indicator_of_mem (show z ∈ {z : ℂ | ‖z‖ ≤ C} from h) id

theorem norm_le_center_add_radius {c z : ℂ} {r : ℝ} (hz : z ∈ sphere c |r|) :
    ‖z‖ ≤ ‖c‖ + |r| := by
  calc
    ‖z‖ = ‖(z-c)+c‖ := by rw [sub_add_cancel]
    _ ≤ ‖z-c‖ + ‖c‖ := norm_add_le _ _
    _ = ‖c‖ + |r| := by rw [← dist_eq_norm, mem_sphere.mp hz, add_comm]

set_option maxHeartbeats 850000 in
/-- Fixed spectral circles can share a single jointly measurable,
uniformly bounded pair of fields. Exact agreement holds for both circles
at all times on one full-measure event, even if the chart only holds a.e. -/
theorem exists_hpFixedContour_boundedJetVersions (s : ℂ) (μ : PathLaw (LP (1/2)))
    (τ : Path (LP (1/2)) → Time) (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (E : Set (Path (LP (1/2)))) (hE : MeasurableSet[pathFiltration 0] E)
    (c₁ c₂ : ℂ) (r₁ r₂ δ : ℝ) (R : ℝ≥0) (hδ : 0 < δ)
    (hChart : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ u ≤ τ p,
      ∀ z ∈ sphere c₁ |r₁| ∪ sphere c₂ |r₂|,
      δ ≤ ‖(p u).val.val z‖ ∧ ‖(p u).val.val z‖ ≤ R ∧
      ‖deriv (p u).val.val z‖ ≤ R ∧ ‖deriv (deriv (p u).val.val) z‖ ≤ R)
    (hCov : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ u : Time, 0 < u → u ≤ τ p →
      ∀ z ∈ sphere c₁ |r₁|, ∀ w ∈ sphere c₂ |r₂|,
      ‖covariationDensity (p u).val.val z w‖ ≤ R ∧
      ‖deriv (fun a => covariationDensity (p u).val.val a w) z‖ ≤ R ∧
      ‖deriv (covariationDensity (p u).val.val z) w‖ ≤ R ∧
      ‖deriv (fun a => deriv (covariationDensity (p u).val.val a) w) z‖ ≤ R) :
    ∃ (H : Time → Path (LP (1/2)) → ℂ → ℂ) (B : Time → Path (LP (1/2)) → ℂ → ℂ → ℂ),
      (∀ t, @Measurable (Path (LP (1/2)) × ℂ) ℂ ((pathFiltration (S := LP (1/2)) t).prod inferInstance)
        _ (fun q => H t q.1 q.2)) ∧
      (∀ t, @Measurable (Path (LP (1/2)) × (ℂ × ℂ)) ℂ
        ((pathFiltration (S := LP (1/2)) t).prod inferInstance) _ (fun q => B t q.1 q.2.1 q.2.2)) ∧
      (∀ t, ∃ D : ℝ, ∀ p z, ‖H t p z‖ ≤ D) ∧
      (∀ t, ∃ D : ℝ, ∀ p z w, ‖B t p z w‖ ≤ D) ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ t,
        EqOn (H t p) (hpFixedContourLogResidual s id (fun _ => 0) (fun t p => min t (τ p)) E t p)
          (sphere c₁ |r₁| ∪ sphere c₂ |r₂|) ∧
        ∀ z ∈ sphere c₁ |r₁|, ∀ w ∈ sphere c₂ |r₂|,
          B t p z w = hpFixedContourLogCompensator id (fun _ => 0) (fun t p => min t (τ p)) E t p z w := by
  let Z := (‖c₁‖ + |r₁|) + (‖c₂‖ + |r₂|)
  let D (t : Time) := (R : ℝ) / δ + (R : ℝ) / δ + hpLogDriftJetBound s δ R Z * (t : ℝ)
  let C (t : Time) := (8 * (R : ℝ)^3 / δ^4) * (t : ℝ)
  have hD (t : Time) : 0 ≤ D t := by unfold D hpLogDriftJetBound Z; positivity
  have hC (t : Time) : 0 ≤ C t := by unfold C; positivity
  let H (t : Time) (p : Path (LP (1/2))) (z : ℂ) :=
    hpTruncateContourField (D t) (hpFixedContourLogResidualJet s τ E t p z)
  let B (t : Time) (p : Path (LP (1/2))) (z w : ℂ) :=
    hpTruncateContourField (C t) (hpFixedContourLogCompensatorJet τ E t p z w)
  refine ⟨H,B,?_,?_,fun t => ⟨D t,fun p z => norm_hpTruncateContourField_le (hD t) _⟩,
    fun t => ⟨C t,fun p z w => norm_hpTruncateContourField_le (hC t) _⟩,?_⟩
  · intro t
    exact (measurable_hpTruncateContourField (D t)).comp
      (measurable_hpFixedContourLogResidualJet s τ hτ E hE t)
  · intro t
    exact (measurable_hpTruncateContourField (C t)).comp
      (measurable_hpFixedContourLogCompensatorJet τ hτ E hE t)
  · filter_upwards [hChart, hCov] with p hp hc t
    have hZ {z : ℂ} (hz : z ∈ sphere c₁ |r₁| ∪ sphere c₂ |r₂|) : ‖z‖ ≤ Z := by
      rcases hz with hz | hz
      · exact (norm_le_center_add_radius hz).trans (le_add_of_nonneg_right (by positivity))
      · exact (norm_le_center_add_radius hz).trans (le_add_of_nonneg_left (by positivity))
    have hZf {z : ℂ} (hz : z ∈ sphere c₁ |r₁| ∪ sphere c₂ |r₂|)
        (he : p ∈ E) (u : Time) (hu : u ≤ min t (τ p)) := hp he u (hu.trans (min_le_right _ _)) z hz
    have hne {z : ℂ} (hz : z ∈ sphere c₁ |r₁| ∪ sphere c₂ |r₂|)
        (he : p ∈ E) (u : Time) (hu : u ≤ min t (τ p)) : (p u).val.val z ≠ 0 :=
      norm_pos_iff.mp (hδ.trans_le (hZf hz he u hu).1)
    constructor
    · intro z hz
      change hpTruncateContourField (D t) _ = _
      rw [hpTruncateContourField_eq
        (norm_hpFixedContourLogResidualJet_le s τ E t p z hδ R.coe_nonneg (hZ hz) (hZf hz))]
      exact hpFixedContourLogResidualJet_eq s τ E t p z (hne hz)
    · intro z hz w hw
      change hpTruncateContourField (C t) _ = _
      have hF (he : p ∈ E) (u : Time) (hu : u ≤ min t (τ p)) :
          (δ ≤ ‖(p u).val.val z‖ ∧ ‖(p u).val.val z‖ ≤ R ∧ ‖deriv (p u).val.val z‖ ≤ R) ∧
          (δ ≤ ‖(p u).val.val w‖ ∧ ‖(p u).val.val w‖ ≤ R ∧ ‖deriv (p u).val.val w‖ ≤ R) := by
        obtain ⟨hz₀, hz₁, hz₂, _⟩ := hZf (Or.inl hz) he u hu
        obtain ⟨hw₀, hw₁, hw₂, _⟩ := hZf (Or.inr hw) he u hu
        exact ⟨⟨hz₀,hz₁,hz₂⟩,hw₀,hw₁,hw₂⟩
      rw [hpTruncateContourField_eq
        (norm_hpFixedContourLogCompensatorJet_le τ E t p z w hδ R.coe_nonneg hF
          (fun he u huPos hu => hc he u huPos (hu.trans (min_le_right _ _)) z hz w hw))]
      exact hpFixedContourLogCompensatorJet_eq τ E t p z w (hne (Or.inl hz)) (hne (Or.inr hw))

end GLNSpde
