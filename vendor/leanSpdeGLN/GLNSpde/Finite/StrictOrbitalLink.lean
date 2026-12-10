module

public import GLNSpde.Finite.ClosedOrbitalLink
public import GLNSpde.Finite.PositiveLogChamber
public import GLNSpde.Stochastic.CoordinateExpJacobian
import OrbitalBeta.Foundations.DixonAndersonDensity

/-! The logarithmic link of Proposition 2.3 is the beta-two closed Haar
link on strictly positive simple rows. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open OrbitalBeta.Draft OrbitalBeta.Foundations MatrixBougerol
open LaguerreGeneral
open scoped BigOperators ENNReal NNReal

namespace GLNSpde
open Draft

private theorem dixonAndersonDensityExpr_betaTwo {n : ℕ} (x : Fin (n + 1) → ℝ)
    (y : Fin n → ℝ) :
    dixonAndersonDensityExpr n 1 x y = (n.factorial : ℝ) * vandermonde y / vandermonde x := by
  unfold dixonAndersonDensityExpr
  rw [vandermonde_eq_prod, vandermonde_eq_prod]
  simp only [one_mul, Real.Gamma_nat_eq_factorial, Real.Gamma_one, one_pow, div_one,
    sub_self, Real.rpow_zero, Finset.prod_const_one, mul_one]
  have hpow (d : ℝ) : d ^ ((1 : ℝ) - 2) = d⁻¹ := by
    convert Real.rpow_neg_one d using 1; norm_num
  simp only [hpow, Finset.prod_inv_distrib, Finset.filter_lt_eq_Ioi]
  ring

private theorem coordinatesExp_image_fibre {n : ℕ} (x : Fin (n + 1) → ℝ) :
    coordinatesExp '' fibre x = interlacingRegion n (coordinatesExp x) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    intro i
    have hi := (mem_fibre_iff.mp hz) i
    exact ⟨Real.exp_monotone hi.1, Real.exp_monotone hi.2⟩
  · intro hy
    have hyp (i : Fin n) : 0 < y i := (Real.exp_pos _).trans_le (hy i).1
    refine ⟨fun i => Real.log (y i), mem_fibre_iff.mpr ?_, funext fun i => Real.exp_log (hyp i)⟩
    intro i
    exact ⟨(Real.le_log_iff_exp_le (hyp i)).mpr (hy i).1,
      (Real.log_le_iff_le_exp (hyp i)).mpr (hy i).2⟩

/-- The logarithmic corner density in sorted ambient log coordinates.
The boundary of the fibre has zero Lebesgue measure. -/
theorem glLogLink_map_logCoordinates {n : ℕ} (x : StrictY (n + 1)) :
    (glLogLink n x).map Subtype.val =
      (volume.restrict (fibre x.val)).withDensity (fun y => ENNReal.ofReal (glLogLinkCore x.val y)) := by
  let D (y : Fin n → ℝ) := ENNReal.ofReal (glLogLinkCore x.val y)
  have hD : Measurable D := by
    apply Measurable.ennreal_ofReal
    unfold glLogLinkCore
    exact (((measurable_const.mul ((Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).exp)).mul
      continuous_glLogVandermonde.measurable).div_const _)
  have hF := measurableSet_fibre x.val
  have hs : ∀ᵐ y : Fin n → ℝ ∂volume.restrict (fibre x.val), y ∈ strictChamber n := by
    filter_upwards [ae_restrict_of_ae (ae_injective_tuple volume n), ae_restrict_mem hF] with y hi hy
    exact (monotone_of_mem_fibre x.property.monotone hy).strictMono_of_injective hi
  have he : glLogLinkDensity n x = (fibre x.val).indicator D ∘ Subtype.val := rfl
  rw [glLogLink_apply, he, LaguerreGeneral.Internal.map_withDensity_comp _ _ _
      measurable_subtype_coe (hD.indicator hF), chamberVolume_map, withDensity_indicator hF,
    Measure.restrict_comm hF, Measure.restrict_eq_self_of_ae_mem hs]

/-- After exponentiation, the actual log link is precisely the beta-two
Dixon–Anderson density in increasing physical coordinates. -/
theorem glLogLink_map_expCoordinates {n : ℕ} (x : StrictY (n + 1)) :
    (glLogLink n x).map (fun y => coordinatesExp y.val) =
      dixonAndersonMeasureExpr n 1 (coordinatesExp x.val) := by
  let d (z : Fin n → ℝ) := ENNReal.ofReal (dixonAndersonDensityExpr n 1 (coordinatesExp x.val) z)
  let D (y : Fin n → ℝ) := ENNReal.ofReal (glLogLinkCore x.val y)
  have hD : Measurable D := by
    apply Measurable.ennreal_ofReal
    unfold glLogLinkCore
    exact (((measurable_const.mul ((Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).exp)).mul
      continuous_glLogVandermonde.measurable).div_const _)
  change (glLogLink n x).map (coordinatesExp ∘ Subtype.val) = _
  rw [← Measure.map_map continuous_coordinatesExp.measurable measurable_subtype_coe,
    glLogLink_map_logCoordinates]
  ext S hS
  rw [Measure.map_apply continuous_coordinatesExp.measurable hS, withDensity_apply _ (continuous_coordinatesExp.measurable hS),
    dixonAndersonMeasureExpr, withDensity_apply _ hS]
  rw [Measure.restrict_restrict (continuous_coordinatesExp.measurable hS),
    Measure.restrict_restrict hS]
  have hF : coordinatesExp '' (coordinatesExp ⁻¹' S ∩ fibre x.val) =
      S ∩ interlacingRegion n (coordinatesExp x.val) := by
    rw [image_preimage_inter, coordinatesExp_image_fibre]
  rw [← hF, lintegral_coordinatesExp_image ((continuous_coordinatesExp.measurable hS).inter
    (measurableSet_fibre x.val))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem ((continuous_coordinatesExp.measurable hS).inter
    (measurableSet_fibre x.val))] with y hy
  change D y = ENNReal.ofReal (Real.exp (∑ i, y i)) * d (coordinatesExp y)
  dsimp only [d]
  rw [dixonAndersonDensityExpr_betaTwo]
  have hp : 0 ≤ (n.factorial : ℝ) * vandermonde (coordinatesExp y) /
      vandermonde (coordinatesExp x.val) := by
    apply div_nonneg (mul_nonneg (by positivity) _)
      (vandermonde_pos (Real.exp_strictMono.comp x.property)).le
    exact vandermonde_nonneg (Real.exp_monotone.comp (monotone_of_mem_fibre x.property.monotone hy.2))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply congrArg ENNReal.ofReal
  unfold glLogLinkCore glLogVandermonde coordinatesExp
  ring

/-- The source's analytic physical interlacing kernel is the restriction
of the actual Haar-corner kernel to strictly positive simple upper rows. -/
theorem glStrictLink_eq_closedOrbital (k : ℕ) (x : StrictWPlus (k + 2)) :
    (glStrictLink (k + 1) x).map Subtype.val = glClosedOrbitalLink k x.val := by
  let e := positiveLogChamberHomeomorph (k + 2)
  let f := positiveLogChamberHomeomorph (k + 1)
  let a := e.symm x
  let J : WPlus (k + 1) → (Fin (k + 1) → ℝ) := fun y => reverseCoordinates y.val
  have hm : Measurable J := (measurePreserving_reverseCoordinates _).measurable.comp measurable_subtype_coe
  have hW : MeasurableSet {b : Fin (k + 1) → ℝ | Antitone b ∧ ∀ i, 0 ≤ b i} := by
    rw [ofPred_and, ofPred_forall]
    exact isClosed_antitone.measurableSet.inter
      (MeasurableSet.iInter (fun i => measurableSet_le measurable_const (measurable_pi_apply i)))
  let rev : (Fin (k + 1) → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
    ⟨(reverseCoordinates_involutive (k + 1)).toPerm _, (measurePreserving_reverseCoordinates _).measurable,
      (measurePreserving_reverseCoordinates _).measurable⟩
  have hJ : MeasurableEmbedding J :=
    rev.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe hW)
  apply hJ.map_injective
  have hS : Measurable (reverseCoordinates ∘ (Subtype.val : OrbitalBeta.Draft.Row (k + 1) → _)) :=
    (measurePreserving_reverseCoordinates _).measurable.comp measurable_subtype_coe
  have hbr := dixonAnderson_map_coordinates_strict k glOrbitalTheta (glOrbitalRow x.val) x.property.1
  have hr : reverseCoordinates (glOrbitalRow x.val).val = coordinatesExp a.val := by
    have he := congrArg (fun y : StrictWPlus (k + 2) => reverseCoordinates y.val.val) (e.apply_symm_apply x)
    funext i
    have hi := congrFun he i
    change Real.exp (a.val i.rev.rev) = (reverseCoordinates (glOrbitalRow x.val).val) i at hi
    simpa only [Fin.rev_rev, coordinatesExp] using hi.symm
  have hRhs : (glClosedOrbitalLink k x.val).map J =
      dixonAndersonMeasureExpr (k + 1) 1 (coordinatesExp a.val) := by
    change (glClosedOrbitalLink k x.val).map
      ((reverseCoordinates ∘ Subtype.val) ∘ glOrbitalRow) = _
    rw [← Measure.map_map hS continuous_glOrbitalRow.measurable]
    have hsigned := congrArg (Measure.map (reverseCoordinates ∘
      (Subtype.val : OrbitalBeta.Draft.Row (k + 1) → _))) (glClosedOrbitalLink_map_signed k x.val)
    refine hsigned.trans ?_
    let D := OrbitalBeta.dixonAnderson (.finite glOrbitalTheta) k (glOrbitalRow x.val)
    let v : OrbitalBeta.Draft.Row (k + 1) → Fin (k + 1) → ℝ := Subtype.val
    have hf : Measurable v := measurable_subtype_coe
    have hrev : Measurable (@reverseCoordinates (k + 1)) :=
      (measurePreserving_reverseCoordinates _).measurable
    change D.map (reverseCoordinates ∘ v) = _
    calc
      _ = (D.map v).map reverseCoordinates := (Measure.map_map (μ := D) hrev hf).symm
      _ = ((dixonAndersonMeasureExpr (k + 1) 1 (reverseCoordinates (glOrbitalRow x.val).val)).map
          reverseCoordinates).map reverseCoordinates := congrArg (Measure.map reverseCoordinates) hbr
      _ = _ := by
        rw [Measure.map_map hrev hrev,
          show ((@reverseCoordinates (k+1)) ∘ reverseCoordinates) = id from funext (reverseCoordinates_involutive _),
          Measure.map_id, hr]
  rw [hRhs]
  change ((((glLogLink (k + 1)).comap (⇑e.symm) e.symm.continuous.measurable).map (⇑f) x).map
    Subtype.val).map J = _
  rw [Kernel.map_apply _ f.continuous.measurable, Kernel.comap_apply,
    Measure.map_map measurable_subtype_coe f.continuous.measurable,
    Measure.map_map hm (measurable_subtype_coe.comp f.continuous.measurable)]
  have he : J ∘ (Subtype.val ∘ f) = fun y : StrictY (k + 1) => coordinatesExp y.val := by
    funext y
    funext i
    change Real.exp (y.val i.rev.rev) = Real.exp (y.val i)
    rw [Fin.rev_rev]
  rw [he]
  exact glLogLink_map_expCoordinates a

end GLNSpde
