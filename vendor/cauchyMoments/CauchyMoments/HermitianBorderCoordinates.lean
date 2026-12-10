/- Recursive bordered coordinates on the actual complex Hermitian space. -/
module
public import CauchyMoments.HermitianCoordinates
import Mathlib.Tactic.Linarith

public section
noncomputable section
open scoped ENNReal
open Matrix MeasureTheory
namespace CauchyMoments

@[expose] def hermitianBorderMatrix {n : ℕ} (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j => Fin.cases (Fin.cases (a:ℂ) (fun j => star (z j)) j)
    (fun i => Fin.cases (z i) (fun j => (B : Matrix (Fin n) (Fin n) ℂ) i j) j) i

theorem hermitianBorderMatrix_isHermitian {n : ℕ} (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) :
    (hermitianBorderMatrix B a z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact Complex.conj_ofReal a
    · rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact star_star (z i)
    · exact (HermitianMatrix.isHermitian B).apply i j

/-- A Hermitian border with lower-left column `z` and upper-right row `conj z`. -/
@[expose] def hermitianBorder {n : ℕ} (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) :
    HermitianMatrix (n+1) :=
  ⟨hermitianBorderMatrix B a z,(hermitianBorderMatrix_isHermitian B a z).isSelfAdjoint⟩

@[simp] theorem hermitianBorder_zero_zero {n : ℕ} (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) :
    (hermitianBorder B a z : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 0 0=(a:ℂ) := rfl

@[simp] theorem hermitianBorder_zero_succ {n : ℕ} (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) (j : Fin n) :
    (hermitianBorder B a z : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 0 j.succ=star (z j) := rfl

@[simp] theorem hermitianBorder_succ_zero {n : ℕ} (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) (i : Fin n) :
    (hermitianBorder B a z : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i.succ 0=z i := rfl

@[simp] theorem hermitianBorder_succ_succ {n : ℕ} (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) (i j : Fin n) :
    (hermitianBorder B a z : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i.succ j.succ=
      (B : Matrix (Fin n) (Fin n) ℂ) i j := rfl

@[expose] def hermitianTail {n : ℕ} (H : HermitianMatrix (n+1)) : HermitianMatrix n :=
  ⟨(H : Matrix (Fin (n+1)) (Fin (n+1)) ℂ).submatrix Fin.succ Fin.succ,
    ((HermitianMatrix.isHermitian H).submatrix Fin.succ).isSelfAdjoint⟩

@[expose] def hermitianBorderCoordinates {n : ℕ} (H : HermitianMatrix (n+1)) :
    HermitianMatrix n × (ℝ × (Fin n → ℂ)) :=
  (hermitianTail H,(((H : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 0 0).re,
    fun i => (H : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i.succ 0))

theorem hermitianBorder_coordinates_inverse {n : ℕ} (H : HermitianMatrix (n+1)) :
    hermitianBorder (hermitianBorderCoordinates H).1 (hermitianBorderCoordinates H).2.1
      (hermitianBorderCoordinates H).2.2=H := by
  apply Subtype.ext
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact HermitianMatrix.diagonal_real H 0
    · exact (HermitianMatrix.isHermitian H).apply 0 j.succ
  · refine Fin.cases ?_ (fun j => ?_) j <;> rfl

theorem hermitianBorderCoordinates_inverse {n : ℕ} (c : HermitianMatrix n × (ℝ × (Fin n → ℂ))) :
    hermitianBorderCoordinates (hermitianBorder c.1 c.2.1 c.2.2)=c := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Prod.ext
    · exact Complex.ofReal_re _
    · rfl

@[expose] def hermitianBorderEquiv (n : ℕ) :
    HermitianMatrix (n+1) ≃ₗ[ℝ] HermitianMatrix n × (ℝ × (Fin n → ℂ)) where
  toFun := hermitianBorderCoordinates
  invFun c := hermitianBorder c.1 c.2.1 c.2.2
  left_inv := hermitianBorder_coordinates_inverse
  right_inv := hermitianBorderCoordinates_inverse
  map_add' H K := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Prod.ext
      · exact Complex.add_re _ _
      · rfl
  map_smul' r H := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Prod.ext
      · change ((r • (H : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) 0 0).re=
          r*((H : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 0 0).re
        simp only [Matrix.smul_apply,Complex.smul_re,smul_eq_mul]
      · rfl

@[expose] def hermitianBorderMeasurableEquiv (n : ℕ) :
    HermitianMatrix (n+1) ≃ᵐ HermitianMatrix n × (ℝ × (Fin n → ℂ)) :=
  (hermitianBorderEquiv n).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

theorem hermitianBorderMeasurableEquiv_apply (n : ℕ) (H : HermitianMatrix (n+1)) :
    hermitianBorderMeasurableEquiv n H=hermitianBorderCoordinates H := rfl

theorem hermitianBorderMeasurableEquiv_symm_apply (n : ℕ) (c : HermitianMatrix n × (ℝ × (Fin n → ℂ))) :
    (hermitianBorderMeasurableEquiv n).symm c=hermitianBorder c.1 c.2.1 c.2.2 := rfl

/-- Strict upper entries split into the new first row and the old tail block. -/
@[expose] def hermitianUpperBorderEquiv (n : ℕ) :
    HermitianUpperIndex (n+1) ≃ (Fin n ⊕ HermitianUpperIndex n) where
  toFun u := if hi : u.val.1=0 then
      Sum.inl ⟨u.val.2.val-1,by have hj:=u.val.2.isLt; have hu:=u.property; simp only [hi] at hu; omega⟩
    else Sum.inr ⟨(⟨u.val.1.val-1,by have hj:=u.val.1.isLt; omega⟩,
      ⟨u.val.2.val-1,by have hj:=u.val.2.isLt; have hu:=u.property; omega⟩),by
        have hu:=u.property
        change u.val.1.val-1 < u.val.2.val-1
        have hh : u.val.1.val≠0 := by intro h; apply hi; exact Fin.ext h
        omega⟩
  invFun u := Sum.elim (fun j => ⟨(0,j.succ),Fin.succ_pos j⟩)
    (fun u => ⟨(u.val.1.succ,u.val.2.succ),Fin.succ_lt_succ_iff.mpr u.property⟩) u
  left_inv u := by
    dsimp only
    split_ifs with hi
    · apply Subtype.ext
      apply Prod.ext
      · exact hi.symm
      · apply Fin.ext
        change (u.val.2.val-1)+1=u.val.2.val
        have hu:=u.property
        simp only [hi] at hu
        omega
    · apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        change (u.val.1.val-1)+1=u.val.1.val
        have hh : u.val.1.val≠0 := by intro h; apply hi; exact Fin.ext h
        omega
      · apply Fin.ext
        change (u.val.2.val-1)+1=u.val.2.val
        have hu:=u.property
        omega
  right_inv u := by
    cases u <;> rfl

@[expose] def hermitianUpperCoordinateBorderEquiv (n : ℕ) :
    (HermitianUpperIndex (n+1) → ℝ×ℝ) ≃ᵐ
      ((Fin n → ℝ×ℝ) × (HermitianUpperIndex n → ℝ×ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ HermitianUpperIndex n => ℝ×ℝ)
    (hermitianUpperBorderEquiv n)).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ HermitianUpperIndex n => ℝ×ℝ))

theorem hermitianUpperCoordinateBorderEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (hermitianUpperCoordinateBorderEquiv n) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ HermitianUpperIndex n => ℝ×ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n ⊕ HermitianUpperIndex n => ℝ×ℝ)
      (hermitianUpperBorderEquiv n))

@[expose] def complexConjugatePairEquiv : (ℝ×ℝ) ≃ᵐ ℂ :=
  Complex.measurableEquivRealProd.symm.trans Complex.conjLIE.toMeasurableEquiv

theorem complexConjugatePairEquiv_apply (v : ℝ×ℝ) :
    complexConjugatePairEquiv v=star (Complex.mk v.1 v.2) := rfl

theorem complexConjugatePairEquiv_measurePreserving :
    MeasurePreserving complexConjugatePairEquiv volume volume :=
  Complex.conjLIE.measurePreserving.comp
    (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd)

@[expose] def complexConjugatePairPiEquiv (n : ℕ) :
    (Fin n → ℝ×ℝ) ≃ᵐ (Fin n → ℂ) :=
  MeasurableEquiv.piCongrRight (fun _ : Fin n => complexConjugatePairEquiv)

theorem complexConjugatePairPiEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (complexConjugatePairPiEquiv n) volume volume :=
  volume_preserving_pi (fun _ : Fin n => complexConjugatePairEquiv_measurePreserving)

@[expose] def hermitianUpperComplexBorderEquiv (n : ℕ) :
    (HermitianUpperIndex (n+1) → ℝ×ℝ) ≃ᵐ
      ((Fin n → ℂ) × (HermitianUpperIndex n → ℝ×ℝ)) :=
  (hermitianUpperCoordinateBorderEquiv n).trans
    ((complexConjugatePairPiEquiv n).prodCongr (MeasurableEquiv.refl _))

theorem hermitianUpperComplexBorderEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (hermitianUpperComplexBorderEquiv n) volume volume :=
  ((complexConjugatePairPiEquiv_measurePreserving n).prod (MeasurePreserving.id volume)).comp
    (hermitianUpperCoordinateBorderEquiv_measurePreserving n)

private theorem volume_preserving_border_reorder
    (A D Z U : Type*) [MeasureSpace A] [MeasureSpace D] [MeasureSpace Z] [MeasureSpace U]
    [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure D)]
    [SigmaFinite (volume : Measure Z)] [SigmaFinite (volume : Measure U)] :
    MeasurePreserving (fun t : (A×D)×(Z×U) => ((t.1.2,t.2.2),(t.1.1,t.2.1))) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : ((A×D)×(Z×U)) ≃ᵐ A×(D×(Z×U))) volume volume :=
    volume_preserving_prodAssoc
  have h2 : MeasurePreserving (Prod.map (id : A → A)
      (MeasurableEquiv.prodAssoc.symm : D×(Z×U) ≃ᵐ (D×Z)×U)) volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc)
  have h3 : MeasurePreserving (Prod.map (id : A → A)
      (Prod.map (Prod.swap : D×Z → Z×D) (id : U → U))) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_swap.prod (MeasurePreserving.id volume))
  have h4 : MeasurePreserving (Prod.map (id : A → A)
      (MeasurableEquiv.prodAssoc : ((Z×D)×U) ≃ᵐ Z×(D×U))) volume volume :=
    (MeasurePreserving.id volume).prod volume_preserving_prodAssoc
  have h5 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : A×(Z×(D×U)) ≃ᵐ (A×Z)×(D×U)) volume volume :=
    volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc
  have h6 : MeasurePreserving (Prod.swap : (A×Z)×(D×U) → (D×U)×(A×Z)) volume volume :=
    Measure.measurePreserving_swap
  exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))

@[expose] def hermitianBorderEntryCoordinateMap (n : ℕ) (c : HermitianCoordinates (n+1)) :
    HermitianMatrix n × (ℝ × (Fin n → ℂ)) :=
  let d := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0 c.1
  let u := hermitianUpperComplexBorderEquiv n c.2
  (hermitianFromCoordinates (d.2,u.2),(d.1,u.1))

theorem hermitianBorderEntryCoordinateMap_measurePreserving (n : ℕ) :
    MeasurePreserving (hermitianBorderEntryCoordinateMap n) volume
      ((hermitianEntryMeasure n).prod ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℂ)))) := by
  have hsplit := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).prod
    (hermitianUpperComplexBorderEquiv_measurePreserving n)
  have hreorder := volume_preserving_border_reorder ℝ (Fin n → ℝ) (Fin n → ℂ)
    (HermitianUpperIndex n → ℝ×ℝ)
  have htail : MeasurePreserving (hermitianCoordinateMeasurableEquiv n).symm volume
      (hermitianEntryMeasure n) := ⟨(hermitianCoordinateMeasurableEquiv n).symm.measurable,rfl⟩
  exact (htail.prod (MeasurePreserving.id volume)).comp (hreorder.comp hsplit)

theorem hermitianBorderEntryCoordinateMap_toCoordinates (n : ℕ) (H : HermitianMatrix (n+1)) :
    hermitianBorderEntryCoordinateMap n (hermitianToCoordinates H)=hermitianBorderCoordinates H := by
  apply Prod.ext
  · change hermitianFromCoordinates (hermitianToCoordinates (hermitianTail H))=hermitianTail H
    exact hermitianFromCoordinates_toCoordinates _
  · apply Prod.ext
    · rfl
    · funext i
      change star ((H : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 0 i.succ)=
        (H : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i.succ 0
      exact (HermitianMatrix.isHermitian H).apply i.succ 0

/-- Splitting off the first row and column preserves the exact source
entry-coordinate Lebesgue measure. Complex volume is the usual `dRe z dIm z`. -/
theorem hermitianBorderMeasurableEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (hermitianBorderMeasurableEquiv n) (hermitianEntryMeasure (n+1))
      ((hermitianEntryMeasure n).prod ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℂ)))) := by
  have hc : MeasurePreserving (hermitianCoordinateMeasurableEquiv (n+1))
      (hermitianEntryMeasure (n+1)) volume :=
    ⟨(hermitianCoordinateMeasurableEquiv (n+1)).measurable,
      map_hermitianEntryMeasure_coordinates (n+1)⟩
  have he := (hermitianBorderEntryCoordinateMap_measurePreserving n).comp hc
  apply he.congr (hermitianBorderMeasurableEquiv n).measurable
  exact Filter.Eventually.of_forall (fun H => by
    simpa only [Function.comp_def,hermitianCoordinateMeasurableEquiv_apply,
      hermitianBorderMeasurableEquiv_apply] using hermitianBorderEntryCoordinateMap_toCoordinates n H)

theorem map_hermitianEntryMeasure_border (n : ℕ) :
    Measure.map (hermitianBorderMeasurableEquiv n) (hermitianEntryMeasure (n+1))=
      (hermitianEntryMeasure n).prod ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℂ))) :=
  (hermitianBorderMeasurableEquiv_measurePreserving n).map_eq

theorem hermitianEntryMeasure_eq_map_border (n : ℕ) :
    hermitianEntryMeasure (n+1)=Measure.map (hermitianBorderMeasurableEquiv n).symm
      ((hermitianEntryMeasure n).prod ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℂ)))) :=
  ((hermitianBorderMeasurableEquiv_measurePreserving n).symm (hermitianBorderMeasurableEquiv n)).map_eq.symm

theorem lintegral_hermitianEntryMeasure_border (n : ℕ)
    (f : HermitianMatrix (n+1) → ℝ≥0∞) :
    (∫⁻ H, f H ∂hermitianEntryMeasure (n+1))=
      ∫⁻ c : HermitianMatrix n × (ℝ × (Fin n → ℂ)), f (hermitianBorder c.1 c.2.1 c.2.2)
        ∂(hermitianEntryMeasure n).prod ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℂ))) := by
  rw [hermitianEntryMeasure_eq_map_border]
  simpa only [hermitianBorderMeasurableEquiv_symm_apply] using
    lintegral_map_equiv f (hermitianBorderMeasurableEquiv n).symm

/-- Tonelli's theorem in actual bordered Hermitian coordinates. -/
theorem lintegral_hermitianEntryMeasure_border_fubini (n : ℕ)
    (f : HermitianMatrix (n+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ H, f H ∂hermitianEntryMeasure (n+1))=
      ∫⁻ B, (∫⁻ a : ℝ, ∫⁻ z : Fin n → ℂ, f (hermitianBorder B a z)) ∂hermitianEntryMeasure n := by
  have hc : Measurable (fun c : HermitianMatrix n × (ℝ × (Fin n → ℂ)) =>
      f (hermitianBorder c.1 c.2.1 c.2.2)) := by
    simpa only [Function.comp_def,hermitianBorderMeasurableEquiv_symm_apply] using
      hf.comp (hermitianBorderMeasurableEquiv n).symm.measurable
  rw [lintegral_hermitianEntryMeasure_border,lintegral_prod _ hc.aemeasurable]
  apply lintegral_congr
  intro B
  exact lintegral_prod _ (hc.comp measurable_prodMk_left).aemeasurable

theorem integrable_hermitianEntryMeasure_border_iff {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (f : HermitianMatrix (n+1) → E) :
    Integrable f (hermitianEntryMeasure (n+1)) ↔
      Integrable (fun c : HermitianMatrix n × (ℝ × (Fin n → ℂ)) =>
        f (hermitianBorder c.1 c.2.1 c.2.2))
        ((hermitianEntryMeasure n).prod ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℂ)))) := by
  rw [hermitianEntryMeasure_eq_map_border]
  simpa only [Function.comp_def,hermitianBorderMeasurableEquiv_symm_apply] using
    integrable_map_equiv (hermitianBorderMeasurableEquiv n).symm f

theorem integral_hermitianEntryMeasure_border {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : HermitianMatrix (n+1) → E) :
    (∫ H, f H ∂hermitianEntryMeasure (n+1))=
      ∫ c : HermitianMatrix n × (ℝ × (Fin n → ℂ)), f (hermitianBorder c.1 c.2.1 c.2.2)
        ∂(hermitianEntryMeasure n).prod ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℂ))) := by
  rw [hermitianEntryMeasure_eq_map_border]
  simpa only [hermitianBorderMeasurableEquiv_symm_apply] using
    integral_map_equiv (hermitianBorderMeasurableEquiv n).symm f

/-- Fubini's theorem for an integrable function of the actual bordered matrix. -/
theorem integral_hermitianEntryMeasure_border_fubini {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (f : HermitianMatrix (n+1) → E)
    (hf : Integrable f (hermitianEntryMeasure (n+1))) :
    (∫ H, f H ∂hermitianEntryMeasure (n+1))=
      ∫ B, (∫ a : ℝ, ∫ z : Fin n → ℂ, f (hermitianBorder B a z)) ∂hermitianEntryMeasure n := by
  have hc := (integrable_hermitianEntryMeasure_border_iff n f).mp hf
  rw [integral_hermitianEntryMeasure_border,integral_prod _ hc]
  apply integral_congr_ae
  filter_upwards [hc.prod_right_ae] with B hB
  exact integral_prod _ hB

end CauchyMoments
end
