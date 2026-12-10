module

public import OrbitalBeta.Foundations.DiagonalCharacteristic
public import OrbitalBeta.Foundations.IndependentSeriesL2



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal NNReal

namespace OrbitalBeta.Foundations
open Draft

theorem memLp_two_gaussianCoordinate (t : PositiveTheta) (ω : Omega) :
    MemLp (fun u : Option (Bool × ℕ) → ℝ => u none) 2 (seriesInputLaw t ω) := by
  have h : MemLp id 2 (Measure.map (fun u => u none) (seriesInputLaw t ω)) := by
    rw [seriesInputLaw_map_eval]
    exact memLp_id_gaussianReal' 2 (by norm_num)
  exact h.comp_of_map (measurable_pi_apply none).aemeasurable

theorem integral_gaussianCoordinate (t : PositiveTheta) (ω : Omega) :
    (∫ u, u none ∂seriesInputLaw t ω) = ω.gamma1 := by
  rw [← integral_map (μ := seriesInputLaw t ω)
    (φ := fun u : Option (Bool × ℕ) → ℝ => u none) (f := fun x : ℝ => x)
    (measurable_pi_apply none).aemeasurable measurable_id.aestronglyMeasurable,
    seriesInputLaw_map_eval]
  exact integral_id_gaussianReal

theorem variance_gaussianCoordinate (t : PositiveTheta) (ω : Omega) :
    variance (fun u : Option (Bool × ℕ) → ℝ => u none) (seriesInputLaw t ω) =
      ω.gamma2 / t.val := by
  have h := variance_map (μ := seriesInputLaw t ω) (X := fun x : ℝ => x)
    measurable_id.aemeasurable (measurable_pi_apply none).aemeasurable
  rw [seriesInputLaw_map_eval] at h
  have hv : variance (fun x : ℝ => x) (coordinateLaw t ω none) = ω.gamma2 / t.val := by
    change variance (fun x : ℝ => x)
      (gaussianReal ω.gamma1 ⟨ω.gamma2 / t.val, div_nonneg ω.gamma2_nonneg t.property.le⟩) = _
    exact variance_fun_id_gaussianReal
  exact h.symm.trans hv

theorem memLp_two_centeredNaturalSum (t : PositiveTheta) (ω : Omega) (sign : Bool) :
    MemLp (fun u => naturalSum (centeredTerm ω u sign)) 2 (seriesInputLaw t ω) :=
  memLp_two_naturalSum_of_independent_centered (measurable_centeredTerm ω sign)
    (memLp_two_centeredTerm t ω sign) (integral_centeredTerm t ω sign)
    (centeredTerm_iIndepFun t ω sign) (summable_integral_sq_centeredTerm t ω sign)

theorem integral_centeredNaturalSum (t : PositiveTheta) (ω : Omega) (sign : Bool) :
    (∫ u, naturalSum (centeredTerm ω u sign) ∂seriesInputLaw t ω) = 0 :=
  integral_naturalSum_of_independent_centered (measurable_centeredTerm ω sign)
    (memLp_two_centeredTerm t ω sign) (integral_centeredTerm t ω sign)
    (centeredTerm_iIndepFun t ω sign) (summable_integral_sq_centeredTerm t ω sign)

theorem memLp_two_seriesValue (t : PositiveTheta) (ω : Omega) :
    MemLp (seriesValue ω) 2 (seriesInputLaw t ω) :=
  ((memLp_two_gaussianCoordinate t ω).add (memLp_two_centeredNaturalSum t ω true)).sub
    (memLp_two_centeredNaturalSum t ω false)

theorem integral_seriesValue (t : PositiveTheta) (ω : Omega) :
    (∫ u, seriesValue ω u ∂seriesInputLaw t ω) = ω.gamma1 := by
  unfold seriesValue
  have hsub := integral_sub ((memLp_two_gaussianCoordinate t ω).integrable (by norm_num) |>.add
    ((memLp_two_centeredNaturalSum t ω true).integrable (by norm_num)))
    ((memLp_two_centeredNaturalSum t ω false).integrable (by norm_num))
  simp only [Pi.add_apply] at hsub
  rw [hsub,
    integral_add ((memLp_two_gaussianCoordinate t ω).integrable (by norm_num))
      ((memLp_two_centeredNaturalSum t ω true).integrable (by norm_num)),
    integral_gaussianCoordinate, integral_centeredNaturalSum, integral_centeredNaturalSum]
  ring

theorem memLp_two_pairedPartialSum (t : PositiveTheta) (ω : Omega) (n : ℕ) :
    MemLp (pairedPartialSum ω n) 2 (seriesInputLaw t ω) :=
  ((memLp_two_gaussianCoordinate t ω).add (memLp_finsetSum (Finset.range n)
    (fun k _ => memLp_two_centeredTerm t ω true k))).sub
    (memLp_finsetSum (Finset.range n) (fun k _ => memLp_two_centeredTerm t ω false k))

theorem integral_pairedPartialSum (t : PositiveTheta) (ω : Omega) (n : ℕ) :
    (∫ u, pairedPartialSum ω n u ∂seriesInputLaw t ω) = ω.gamma1 := by
  have hi (sign : Bool) : Integrable (fun u => ∑ k ∈ Finset.range n, centeredTerm ω u sign k)
      (seriesInputLaw t ω) :=
    (memLp_finsetSum _ fun k _ => memLp_two_centeredTerm t ω sign k).integrable (by norm_num)
  unfold pairedPartialSum
  have hsub := integral_sub (((memLp_two_gaussianCoordinate t ω).integrable (by norm_num)).add (hi true))
    (hi false)
  simp only [Pi.add_apply] at hsub
  rw [hsub, integral_add ((memLp_two_gaussianCoordinate t ω).integrable (by norm_num)) (hi true),
    integral_gaussianCoordinate,
    integral_finsetSum _ (fun k _ => (memLp_two_centeredTerm t ω true k).integrable (by norm_num)),
    integral_finsetSum _ (fun k _ => (memLp_two_centeredTerm t ω false k).integrable (by norm_num))]
  simp only [integral_centeredTerm, Finset.sum_const_zero, add_zero, sub_zero]

theorem tendsto_eLpNorm_two_pairedPartialSum (t : PositiveTheta) (ω : Omega) :
    Tendsto (fun n => eLpNorm (pairedPartialSum ω n - seriesValue ω) 2 (seriesInputLaw t ω))
      atTop (𝓝 0) := by
  have hs (sign : Bool) := tendsto_eLpNorm_two_naturalSum_of_independent_centered
    (measurable_centeredTerm ω sign) (memLp_two_centeredTerm t ω sign)
    (integral_centeredTerm t ω sign) (centeredTerm_iIndepFun t ω sign)
    (summable_integral_sq_centeredTerm t ω sign)
  have hb := (hs true).add (hs false)
  simp only [zero_add] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le)
  intro n
  have heq : pairedPartialSum ω n - seriesValue ω =
      ((fun u => ∑ k ∈ Finset.range n, centeredTerm ω u true k) -
        (fun u => naturalSum (centeredTerm ω u true))) -
      ((fun u => ∑ k ∈ Finset.range n, centeredTerm ω u false k) -
        (fun u => naturalSum (centeredTerm ω u false))) := by
    funext u
    simp only [Pi.sub_apply, pairedPartialSum, seriesValue]
    ring
  dsimp only
  rw [heq]
  exact eLpNorm_sub_le (by norm_num)

theorem memLp_two_signedSeriesTerm (t : PositiveTheta) (ω : Omega)
    (i : Option (Bool × ℕ)) : MemLp (signedSeriesTerm ω i) 2 (seriesInputLaw t ω) := by
  cases i with
  | none => exact memLp_two_gaussianCoordinate t ω
  | some p =>
    obtain ⟨b, k⟩ := p
    cases b
    · have heq : signedSeriesTerm ω (some (false, k)) =
          -(fun u => centeredTerm ω u false k) := by
        funext u
        simp only [signedSeriesTerm, signedSeriesMap, centeredTerm, Bool.false_eq_true,
          ite_false, neg_mul, Pi.neg_apply]
      rw [heq]
      exact (memLp_two_centeredTerm t ω false k).neg
    · exact memLp_two_centeredTerm t ω true k

theorem variance_signedSeriesTerm (t : PositiveTheta) (ω : Omega)
    (i : Option (Bool × ℕ)) : variance (signedSeriesTerm ω i) (seriesInputLaw t ω) =
      match i with
      | none => ω.gamma2 / t.val
      | some (b, k) => (if b then ω.alphaPlus k else ω.alphaMinus k)^2 / t.val := by
  cases i with
  | none => exact variance_gaussianCoordinate t ω
  | some p =>
    obtain ⟨b, k⟩ := p
    have hv : variance (fun u => centeredTerm ω u b k) (seriesInputLaw t ω) =
        (if b then ω.alphaPlus k else ω.alphaMinus k)^2 / t.val := by
      rw [variance_of_integral_eq_zero (measurable_centeredTerm ω b k).aemeasurable
        (integral_centeredTerm t ω b k), integral_sq_centeredTerm]
    cases b
    · have heq : signedSeriesTerm ω (some (false, k)) =
          -(fun u => centeredTerm ω u false k) := by
        funext u
        simp only [signedSeriesTerm, signedSeriesMap, centeredTerm, Bool.false_eq_true,
          ite_false, neg_mul, Pi.neg_apply]
      rw [heq, variance_neg]
      exact hv
    · exact hv

theorem variance_pairedPartialSum (t : PositiveTheta) (ω : Omega) (n : ℕ) :
    variance (pairedPartialSum ω n) (seriesInputLaw t ω) = ω.gamma2 / t.val +
      (∑ k ∈ Finset.range n, (ω.alphaPlus k)^2 / t.val) +
      ∑ k ∈ Finset.range n, (ω.alphaMinus k)^2 / t.val := by
  have hi := iIndepFun.precomp (partialSeriesIndex_injective n) (signedSeriesTerm_iIndepFun t ω)
  have hv := IndepFun.variance_sum (s := (Finset.univ : Finset (Option (Fin n ⊕ Fin n))))
    (fun i _ => memLp_two_signedSeriesTerm t ω (partialSeriesIndex n i))
    (fun _ _ _ _ hij => hi.indepFun hij)
  rw [show (∑ i : Option (Fin n ⊕ Fin n), signedSeriesTerm ω (partialSeriesIndex n i)) =
    pairedPartialSum ω n by funext u; simpa only [Finset.sum_apply] using (pairedPartialSum_eq_sum ω n u).symm] at hv
  simp only [variance_signedSeriesTerm, partialSeriesIndex, Fintype.sum_option,
    Fintype.sum_sum_type, ite_true, Bool.false_eq_true, ite_false] at hv
  rw [Fin.sum_univ_eq_sum_range (fun k => (ω.alphaPlus k)^2 / t.val) n,
    Fin.sum_univ_eq_sum_range (fun k => (ω.alphaMinus k)^2 / t.val) n] at hv
  linarith

theorem integral_sq_pairedPartialSum (t : PositiveTheta) (ω : Omega) (n : ℕ) :
    (∫ u, (pairedPartialSum ω n u)^2 ∂seriesInputLaw t ω) = ω.gamma1^2 +
      (ω.gamma2 / t.val + (∑ k ∈ Finset.range n, (ω.alphaPlus k)^2 / t.val) +
        ∑ k ∈ Finset.range n, (ω.alphaMinus k)^2 / t.val) := by
  have h := variance_pairedPartialSum t ω n
  rw [variance_eq_sub (memLp_two_pairedPartialSum t ω n), integral_pairedPartialSum] at h
  change (∫ u, (pairedPartialSum ω n u)^2 ∂seriesInputLaw t ω) - ω.gamma1^2 = _ at h
  linarith

theorem integral_sq_seriesValue (t : PositiveTheta) (ω : Omega) :
    (∫ u, (seriesValue ω u)^2 ∂seriesInputLaw t ω) = ω.gamma1^2 + ω.delta / t.val := by
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (pairedPartialSum ω)
    (memLp_two_pairedPartialSum t ω) (seriesValue ω) (memLp_two_seriesValue t ω)).mpr
    (tendsto_eLpNorm_two_pairedPartialSum t ω)
  have hsq : Tendsto (fun n => ∫ u, (pairedPartialSum ω n u)^2 ∂seriesInputLaw t ω)
      atTop (𝓝 (∫ u, (seriesValue ω u)^2 ∂seriesInputLaw t ω)) := by
    simpa only [norm_toLp_two_sq] using ht.norm.pow 2
  have hp := ω.plus_sq_summable.hasSum.tendsto_sum_nat.div_const t.val
  have hm := ω.minus_sq_summable.hasSum.tendsto_sum_nat.div_const t.val
  have hlimit := ((hp.const_add (ω.gamma2 / t.val)).add hm).const_add (ω.gamma1^2)
  have hlimit' : Tendsto (fun n => ∫ u, (pairedPartialSum ω n u)^2 ∂seriesInputLaw t ω)
      atTop (𝓝 (ω.gamma1^2 + ω.delta / t.val)) := by
    convert hlimit using 1
    · funext n
      rw [integral_sq_pairedPartialSum]
      simp only [Finset.sum_div]
    · simp only [Omega.delta]
      ring_nf
  exact tendsto_nhds_unique hsq hlimit'

theorem variance_seriesValue (t : PositiveTheta) (ω : Omega) :
    variance (seriesValue ω) (seriesInputLaw t ω) = ω.delta / t.val := by
  rw [variance_eq_sub (memLp_two_seriesValue t ω), integral_seriesValue]
  change (∫ u, (seriesValue ω u)^2 ∂seriesInputLaw t ω) - ω.gamma1^2 = _
  rw [integral_sq_seriesValue]
  ring

theorem memLp_two_id_finiteDiagonalLaw (t : PositiveTheta) (ω : Omega) :
    MemLp id 2 (finiteDiagonalLaw t ω) := by
  unfold finiteDiagonalLaw
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_seriesValue ω).aemeasurable).mpr (memLp_two_seriesValue t ω)

theorem integral_id_finiteDiagonalLaw (t : PositiveTheta) (ω : Omega) :
    (∫ x : ℝ, x ∂finiteDiagonalLaw t ω) = ω.gamma1 := by
  rw [finiteDiagonalLaw, integral_map (μ := seriesInputLaw t ω) (f := fun x : ℝ => x)
    (measurable_seriesValue ω).aemeasurable
    measurable_id.aestronglyMeasurable]
  exact integral_seriesValue t ω

theorem integral_sq_finiteDiagonalLaw (t : PositiveTheta) (ω : Omega) :
    (∫ x : ℝ, x^2 ∂finiteDiagonalLaw t ω) = ω.gamma1^2 + ω.delta / t.val := by
  rw [finiteDiagonalLaw, integral_map (μ := seriesInputLaw t ω) (f := fun x : ℝ => x^2)
    (measurable_seriesValue ω).aemeasurable
    (measurable_id.pow_const 2).aestronglyMeasurable]
  exact integral_sq_seriesValue t ω

theorem variance_id_finiteDiagonalLaw (t : PositiveTheta) (ω : Omega) :
    variance id (finiteDiagonalLaw t ω) = ω.delta / t.val := by
  rw [variance_eq_sub (memLp_two_id_finiteDiagonalLaw t ω)]
  change (∫ x : ℝ, x^2 ∂finiteDiagonalLaw t ω) - (∫ x : ℝ, x ∂finiteDiagonalLaw t ω)^2 = _
  rw [integral_sq_finiteDiagonalLaw, integral_id_finiteDiagonalLaw]
  ring

end OrbitalBeta.Foundations
