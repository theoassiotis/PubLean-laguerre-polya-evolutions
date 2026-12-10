module

public import OrbitalBeta.Boundary.DixonAnderson
public import OrbitalBeta.Foundations.DirichletDensity
public import MatrixBougerol.ChamberReversal

/-! Strict-row density identification for the constructed finite-theta links.
The proof uses coefficient injectivity and actual residue/Dirichlet pushforwards. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators ENNReal
namespace OrbitalBeta.Foundations
open Draft LaguerreGeneral LaguerreGeneral.Internal MatrixBougerol

private theorem measurable_reverse (N : ℕ) : Measurable (@reverseCoordinates N) :=
  (measurePreserving_reverseCoordinates N).measurable

private theorem gammaPi_reverse (N : ℕ) (t : PositiveTheta) :
    Measure.map (@reverseCoordinates N) (Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)) =
      Measure.pi (fun _ : Fin N => gammaMeasure t.val 1) := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  have h := (measurePreserving_piCongrLeft (fun _ : Fin N => gammaMeasure t.val 1) Fin.revPerm).map_eq
  convert h using 1
  congr 1
  funext x i
  simpa only [reverseCoordinates, Fin.revPerm_apply, Fin.rev_rev] using
    (MeasurableEquiv.piCongrLeft_apply_apply Fin.revPerm (β := fun _ : Fin N => ℝ) x i.rev).symm

theorem normalizedWeights_reverse {N : ℕ} (g : Fin N → ℝ) :
    normalizedWeights (reverseCoordinates g) = reverseCoordinates (normalizedWeights g) := by
  have hs : (∑ i : Fin N, g i.rev) = ∑ i, g i := Fin.rev_bijective.sum_comp g
  funext i
  unfold normalizedWeights reverseCoordinates
  rw [hs]

theorem dirichletWeights_reverse (N : ℕ) (t : PositiveTheta) :
    Measure.map (@reverseCoordinates N) (dirichletWeights N t) = dirichletWeights N t := by
  rw [dirichletWeights_eq_map_normalizedWeights,
    Measure.map_map (measurable_reverse N) (measurable_normalizedWeights N)]
  have hc : (@reverseCoordinates N) ∘ normalizedWeights = normalizedWeights ∘ reverseCoordinates :=
    funext fun g => (normalizedWeights_reverse g).symm
  rw [hc, ← Measure.map_map (measurable_normalizedWeights N) (measurable_reverse N),
    gammaPi_reverse]

def rawRowCoefficients {N : ℕ} (a : Fin N → ℝ) : ℕ → ℝ :=
  (Lagrange.nodal Finset.univ a).coeff

private theorem continuous_raw_coeff_product {N : ℕ} (s : Finset (Fin N)) (k : ℕ) :
    Continuous (fun a : Fin N → ℝ => (Lagrange.nodal s a).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa only [Lagrange.nodal, Finset.prod_empty] using continuous_const
  | @insert i s hi ih =>
    simp only [Lagrange.nodal, Finset.prod_insert hi, Polynomial.coeff_mul]
    apply continuous_finsetSum
    intro p _
    apply Continuous.mul _ (ih p.2)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> first | exact continuous_const | exact continuous_const.sub (continuous_apply i)

theorem continuous_rawRowCoefficients (N : ℕ) :
    Continuous (@rawRowCoefficients N) :=
  continuous_pi (continuous_raw_coeff_product Finset.univ)

theorem rawRowCoefficients_reverse {N : ℕ} (y : Fin N → ℝ) :
    rawRowCoefficients (reverseCoordinates y) = rawRowCoefficients y := by
  unfold rawRowCoefficients
  apply congrArg (fun p : Polynomial ℝ => fun k : ℕ => p.coeff k)
  exact Equiv.prod_comp Fin.revPerm (fun i => Polynomial.X - Polynomial.C (y i))

def residueCoefficients (n : ℕ) (x w : Fin (n+1) → ℝ) : ℕ → ℝ :=
  (residuePolynomial n x w).coeff

private theorem measurable_residueCoefficients (n : ℕ) (x : Fin (n+1) → ℝ) :
    Measurable (residueCoefficients n x) := by
  apply Measurable.of_eval
  intro k
  apply Continuous.measurable
  simp only [residueCoefficients, residuePolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const

theorem dixonAndersonMeasure_map_residueWeight (n : ℕ) (t : PositiveTheta)
    (x : Fin (n+1) → ℝ) (hx : StrictMono x) :
    Measure.map (residueWeightExpr n x) (dixonAndersonMeasureExpr n t.val x) =
      dirichletWeights (n+1) t := by
  rw [dirichletWeights_eq_map_simplexDensity,
    ← dixonAnderson_map_residueChart n t.val x hx,
    Measure.map_map (continuous_simplexWeights_map n).measurable
      (continuous_residueChart n x).measurable]
  congr 1
  funext y
  exact (simplexWeights_residueChart n x hx y).symm

private theorem dixonAndersonMeasure_ae_strict (n : ℕ) (θ : ℝ) (x : Fin (n+1) → ℝ) :
    ∀ᵐ y ∂dixonAndersonMeasureExpr n θ x, y ∈ strictInterlacingSet n x := by
  unfold dixonAndersonMeasureExpr
  rw [← Measure.restrict_congr_set (strictInterlacingSet_ae_eq_interlacingRegion n x)]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (isOpen_strictInterlacingSet n x).measurableSet)

private theorem raw_coefficients_density (n : ℕ) (t : PositiveTheta)
    (b : Row (n+1)) (hb : StrictAnti b.val) :
    Measure.map rawRowCoefficients
      (Measure.map (@reverseCoordinates n)
        (dixonAndersonMeasureExpr n t.val (reverseCoordinates b.val))) =
      Measure.map (deletionCoefficients b) (dirichletWeights (n+1) t) := by
  let x := reverseCoordinates b.val
  have hx : StrictMono x := hb.comp Fin.rev_strictAnti
  have hres : Measurable (residueWeightExpr n x) :=
    (continuous_pi (continuous_residueWeightExpr n x)).measurable
  have heq : (rawRowCoefficients : (Fin n → ℝ) → ℕ → ℝ) =
      residueCoefficients n x ∘ residueWeightExpr n x := by
    funext y
    unfold rawRowCoefficients residueCoefficients
    apply congrArg (fun p : Polynomial ℝ => fun k : ℕ => p.coeff k)
    exact lower_nodal_eq_residue_sum n x hx y
  rw [Measure.map_map (continuous_rawRowCoefficients n).measurable (measurable_reverse n)]
  simp_rw [Function.comp_def, rawRowCoefficients_reverse]
  rw [heq, ← Measure.map_map (measurable_residueCoefficients n x) hres,
    dixonAndersonMeasure_map_residueWeight n t x hx]
  nth_rw 1 [← dirichletWeights_reverse (n+1) t]
  rw [Measure.map_map (measurable_residueCoefficients n x) (measurable_reverse (n+1))]
  congr 1
  funext w
  unfold residueCoefficients deletionCoefficients
  apply congrArg (fun p : Polynomial ℝ => fun k : ℕ => p.coeff k)
  exact residuePolynomial_reverse b w

theorem weightedRootKernel_map_coordinates_strict (n : ℕ) (hex : WeightedRootExistence n)
    (t : PositiveTheta) (b : Row (n+1)) (hb : StrictAnti b.val) :
    Measure.map (Subtype.val : Row n → Fin n → ℝ) (weightedRootKernel n hex (.finite t) b) =
      Measure.map (@reverseCoordinates n)
        (dixonAndersonMeasureExpr n t.val (reverseCoordinates b.val)) := by
  let ν := Measure.map (@reverseCoordinates n)
    (dixonAndersonMeasureExpr n t.val (reverseCoordinates b.val))
  have hx : StrictMono (reverseCoordinates b.val) := hb.comp Fin.rev_strictAnti
  have hν : ∀ᵐ y ∂ν, Antitone y := by
    apply (ae_map_iff (measurable_reverse n).aemeasurable (isClosed_row n).measurableSet).mpr
    filter_upwards [dixonAndersonMeasure_ae_strict n t.val (reverseCoordinates b.val)] with y hy
    have hm : StrictMono y := by
      intro i j hij
      exact ((hy i).2.trans_le (hx.monotone (Fin.castSucc_lt_iff_succ_le.mp hij))).trans (hy j).1
    exact fun i j hij => hm.monotone (Fin.rev_le_rev.mpr hij)
  let ρ : Measure (Row n) := ν.comap Subtype.val
  have hρ : Measure.map (Subtype.val : Row n → Fin n → ℝ) ρ = ν := by
    change Measure.map ((↑) : {y : Fin n → ℝ // Antitone y} → Fin n → ℝ)
      (Measure.comap ((↑) : {y : Fin n → ℝ // Antitone y} → Fin n → ℝ) ν) = ν
    exact (map_comap_subtype_coe (s := {y : Fin n → ℝ | Antitone y})
      (isClosed_row n).measurableSet ν).trans (Measure.restrict_eq_self_of_ae_mem hν)
  have hρcoeff : Measure.map rowCoefficients ρ =
      Measure.map (deletionCoefficients b) (dirichletWeights (n+1) t) := by
    calc
      Measure.map rowCoefficients ρ = Measure.map rawRowCoefficients
          (Measure.map (Subtype.val : Row n → Fin n → ℝ) ρ) := by
        exact (Measure.map_map (f := (Subtype.val : Row n → Fin n → ℝ))
          (continuous_rawRowCoefficients n).measurable
          (show Measurable (Subtype.val : Row n → Fin n → ℝ) from measurable_subtype_coe)).symm
      _ = _ := by rw [hρ]; exact raw_coefficients_density n t b hb
  have heq : weightedRootKernel n hex (.finite t) b = ρ :=
    map_rowCoefficients_injective n
      ((weightedRootKernel_coefficients n hex (.finite t) b).trans hρcoeff.symm)
  rw [heq]
  exact hρ

theorem dixonAnderson_map_coordinates_strict (n : ℕ) (t : PositiveTheta)
    (b : Row (n+2)) (hb : StrictAnti b.val) :
    Measure.map (Subtype.val : Row (n+1) → Fin (n+1) → ℝ) (OrbitalBeta.dixonAnderson (.finite t) n b) =
      Measure.map (@reverseCoordinates (n+1))
        (dixonAndersonMeasureExpr (n+1) t.val (reverseCoordinates b.val)) :=
  weightedRootKernel_map_coordinates_strict (n+1) (OrbitalBeta.weightedRootExistence (n+1)) t b hb

def decreasingInterlacingRegion {n : ℕ} (b : Row (n+1)) : Set (Fin n → ℝ) :=
  {y | ∀ i, b.val i.succ ≤ y i ∧ y i ≤ b.val i.castSucc}

/-- The pinned density in decreasing coordinates, transported by coordinate reversal.
Coordinate reversal preserves Lebesgue volume, so its Jacobian factor is one. -/
def decreasingDixonAndersonDensity {n : ℕ} (θ : ℝ) (b : Row (n+1)) (y : Fin n → ℝ) : ℝ :=
  dixonAndersonDensityExpr n θ (reverseCoordinates b.val) (reverseCoordinates y)

theorem measurableSet_decreasingInterlacingRegion {n : ℕ} (b : Row (n+1)) :
    MeasurableSet (decreasingInterlacingRegion b) := by
  simp only [decreasingInterlacingRegion, Set.ofPred_forall, Set.ofPred_and]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)

private theorem reverse_preimage_decreasingRegion {n : ℕ} (b : Row (n+1)) :
    (@reverseCoordinates n) ⁻¹' decreasingInterlacingRegion b =
      interlacingRegion n (reverseCoordinates b.val) := by
  ext y
  change (∀ i : Fin n, b.val i.succ ≤ y i.rev ∧ y i.rev ≤ b.val i.castSucc) ↔
    (∀ i : Fin n, b.val i.castSucc.rev ≤ y i ∧ y i ≤ b.val i.succ.rev)
  constructor <;> intro h i <;>
    simpa only [Fin.rev_rev, Fin.rev_castSucc, Fin.rev_succ] using h i.rev

private theorem reverse_source_measure {n : ℕ} (θ : ℝ) (b : Row (n+1)) :
    Measure.map (@reverseCoordinates n)
      (dixonAndersonMeasureExpr n θ (reverseCoordinates b.val)) =
      (volume.restrict (decreasingInterlacingRegion b)).withDensity
        (fun y => ENNReal.ofReal (decreasingDixonAndersonDensity θ b y)) := by
  let x := reverseCoordinates b.val
  let H : (Fin n → ℝ) → ℝ≥0∞ :=
    fun y => ENNReal.ofReal (decreasingDixonAndersonDensity θ b y)
  have hd : Measurable (dixonAndersonDensityExpr n θ x) := by
    unfold dixonAndersonDensityExpr
    fun_prop
  have hH : Measurable H := (hd.comp (measurable_reverse n)).ennreal_ofReal
  have hf : (fun y => ENNReal.ofReal (dixonAndersonDensityExpr n θ x y)) =
      H ∘ reverseCoordinates := by
    funext y
    simp only [H, decreasingDixonAndersonDensity, Function.comp_def,
      reverseCoordinates_involutive n y, x]
  have hbase : Measure.map (@reverseCoordinates n)
      (volume.restrict (interlacingRegion n x)) =
      volume.restrict (decreasingInterlacingRegion b) := by
    have h := Measure.restrict_map (μ := (volume : Measure (Fin n → ℝ)))
      (measurable_reverse n) (measurableSet_decreasingInterlacingRegion b)
    rw [(measurePreserving_reverseCoordinates n).map_eq,
      reverse_preimage_decreasingRegion b] at h
    exact h.symm
  change Measure.map (@reverseCoordinates n)
    ((volume.restrict (interlacingRegion n x)).withDensity
      (fun y => ENNReal.ofReal (dixonAndersonDensityExpr n θ x y))) = _
  rw [hf, map_withDensity_comp _ _ _ (measurable_reverse n) hH, hbase]

theorem dixonAnderson_coordinates_density_strict (n : ℕ) (t : PositiveTheta)
    (b : Row (n+2)) (hb : StrictAnti b.val) :
    Measure.map (Subtype.val : Row (n+1) → Fin (n+1) → ℝ)
      (OrbitalBeta.dixonAnderson (.finite t) n b) =
      (volume.restrict (decreasingInterlacingRegion b)).withDensity
        (fun y => ENNReal.ofReal (decreasingDixonAndersonDensity t.val b y)) := by
  rw [dixonAnderson_map_coordinates_strict n t b hb, reverse_source_measure]

end OrbitalBeta.Foundations
