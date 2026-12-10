/- Actual secular change of variables on the strict interlacing domain. -/
module
public import CauchyMoments.SecularInterlacing
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod

public section
noncomputable section
open scoped ENNReal
open MeasureTheory Set
namespace CauchyMoments

theorem isOpen_strictSecularInterlacing {n : ℕ} (x : Fin n → ℝ) :
    IsOpen {lam : Fin (n+1) → ℝ | strictSecularInterlacing x lam} := by
  have he : {lam : Fin (n+1) → ℝ | strictSecularInterlacing x lam}=
      ⋂ i : Fin n, {lam | lam i.castSucc < x i} ∩ {lam | x i < lam i.succ} := by
    ext lam
    simp only [strictSecularInterlacing,mem_ofPred_eq,mem_iInter,mem_inter_iff]
  rw [he]
  exact isOpen_iInter_of_finite (fun i =>
    (isOpen_lt (continuous_apply i.castSucc) continuous_const).inter
      (isOpen_lt continuous_const (continuous_apply i.succ)))

theorem measurableSet_strictSecularInterlacing {n : ℕ} (x : Fin n → ℝ) :
    MeasurableSet {lam : Fin (n+1) → ℝ | strictSecularInterlacing x lam} :=
  (isOpen_strictSecularInterlacing x).measurableSet

theorem secularForwardCoordinates_injOn_interlacing {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    Set.InjOn (secularForwardCoordinates x hx.injective) {lam | strictSecularInterlacing x lam} := by
  intro lam hlam mu hmu he
  apply secularForward_injOn_interlacing x hx hlam hmu
  apply (secularCoordinateEquiv n).injective
  simpa only [←secularForwardCoordinates_eq_equiv] using he

/-- The exact-image Jacobian formula, using the proved actual secular derivative. -/
theorem lintegral_image_secularForwardCoordinates {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (G : (Fin (n+1) → ℝ) → ℝ≥0∞) :
    (∫⁻ y in secularForwardCoordinates x hx.injective '' {lam | strictSecularInterlacing x lam}, G y)=
      ∫⁻ lam in {lam | strictSecularInterlacing x lam},
        ENNReal.ofReal |eigenvalueVandermonde lam/eigenvalueVandermonde x| *
          G (secularForwardCoordinates x hx.injective lam) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_strictSecularInterlacing x)
    (fun lam _ => (hasFDerivAt_secularForwardCoordinates x hx.injective lam).hasFDerivWithinAt)
    (secularForwardCoordinates_injOn_interlacing x hx)]
  apply setLIntegral_congr_fun (measurableSet_strictSecularInterlacing x)
  intro lam hlam
  dsimp only
  rw [abs_det_secularDerivativeCLM x hx.injective lam
    (strictMono_of_strictSecularInterlacing x lam hlam).injective]

/-- The exact-image formula in the real trace and residue coordinates.
The head/tail equivalence preserves their product Lebesgue measure. -/
theorem lintegral_image_secularForward {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (G : ℝ × (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ ar in secularForward x hx.injective '' {lam | strictSecularInterlacing x lam}, G ar)=
      ∫⁻ lam in {lam | strictSecularInterlacing x lam},
        ENNReal.ofReal |eigenvalueVandermonde lam/eigenvalueVandermonde x| *
          G (secularForward x hx.injective lam) := by
  let e := (secularCoordinateEquiv n).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := volumePreserving_secularCoordinateEquiv n
  have hi : e '' (secularForward x hx.injective '' {lam | strictSecularInterlacing x lam})=
      secularForwardCoordinates x hx.injective '' {lam | strictSecularInterlacing x lam} := by
    rw [Set.image_image]
    rfl
  calc
    _ = ∫⁻ y in secularForwardCoordinates x hx.injective '' {lam | strictSecularInterlacing x lam}, G (e.symm y) := by
      simpa only [hi,MeasurableEquiv.symm_apply_apply] using
        he.setLIntegral_comp_emb e.measurableEmbedding (fun y => G (e.symm y))
          (secularForward x hx.injective '' {lam | strictSecularInterlacing x lam})
    _ = _ := by
      rw [lintegral_image_secularForwardCoordinates x hx]
      apply setLIntegral_congr_fun (measurableSet_strictSecularInterlacing x)
      intro lam hlam
      dsimp only
      rw [secularForwardCoordinates_eq_equiv]
      rfl

theorem lintegral_positive_residues_fubini (n : ℕ) (G : ℝ × (Fin n → ℝ) → ℝ≥0∞)
    (hG : Measurable G) :
    (∫⁻ ar in {ar : ℝ × (Fin n → ℝ) | ∀ i, 0<ar.2 i}, G ar)=
      ∫⁻ a : ℝ, ∫⁻ r : Fin n → ℝ in Set.univ.pi (fun _ => Ioi (0:ℝ)), G (a,r) := by
  have hs : {ar : ℝ × (Fin n → ℝ) | ∀ i, 0<ar.2 i}=
      Set.univ ×ˢ Set.univ.pi (fun _ : Fin n => Ioi (0:ℝ)) := by
    ext ar
    simp only [mem_ofPred_eq,mem_prod,mem_univ,true_and,mem_pi,mem_Ioi]
    simp only [forall_const]
  rw [hs]
  change (∫⁻ ar, G ar ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).restrict
    (Set.univ ×ˢ Set.univ.pi (fun _ : Fin n => Ioi (0:ℝ))))=_
  rw [←Measure.prod_restrict,Measure.restrict_univ]
  exact lintegral_prod G hG.aemeasurable

/-- The actual secular map takes the complete strict interlacing domain
onto every real trace coordinate and every strictly positive residue array. -/
theorem lintegral_positive_secularForward {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (G : ℝ × (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ ar in {ar : ℝ × (Fin n → ℝ) | ∀ i, 0<ar.2 i}, G ar)=
      ∫⁻ lam in {lam | strictSecularInterlacing x lam},
        ENNReal.ofReal |eigenvalueVandermonde lam/eigenvalueVandermonde x| *
          G (secularForward x hx.injective lam) := by
  rw [←secularForward_image_interlacing x hx]
  exact lintegral_image_secularForward x hx G

/-- Secular change of variables in the real border coordinate and its
positive squared radii, with the actual Vandermonde Jacobian. -/
theorem lintegral_secular_change_of_variables {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (G : ℝ × (Fin n → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ a : ℝ, ∫⁻ r : Fin n → ℝ in Set.univ.pi (fun _ => Ioi (0:ℝ)), G (a,r))=
      ∫⁻ lam in {lam | strictSecularInterlacing x lam},
        ENNReal.ofReal |eigenvalueVandermonde lam/eigenvalueVandermonde x| *
          G (secularForward x hx.injective lam) := by
  rw [←lintegral_positive_residues_fubini n G hG]
  exact lintegral_positive_secularForward x hx G

end CauchyMoments
end
