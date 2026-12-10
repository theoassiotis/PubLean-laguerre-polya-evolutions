module

public import OrbitalBeta.Foundations.RowPolynomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.Polynomial.Coeff



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

def normalizedWeights {N : ℕ} (g : Fin N → ℝ) : Fin N → ℝ :=
  fun j => g j / ∑ k, g k

theorem measurable_normalizedWeights (N : ℕ) :
    Measurable (normalizedWeights : (Fin N → ℝ) → Fin N → ℝ) := by
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply j).div
    (Finset.measurable_fun_sum Finset.univ fun k _ => measurable_pi_apply k)

theorem normalizedWeights_sum {N : ℕ} (g : Fin N → ℝ) (hg : (∑ k, g k) ≠ 0) :
    ∑ j, normalizedWeights g j = 1 := by
  unfold normalizedWeights
  rw [← Finset.sum_div, div_self hg]

theorem gammaMeasure_ae_pos (a r : ℝ) : ∀ᵐ x ∂gammaMeasure a r, 0 < x := by
  unfold gammaMeasure gammaPDF
  rw [ae_withDensity_iff (measurable_gammaPDFReal a r).ennreal_ofReal]
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx0
  intro hne
  by_contra hx
  have hxneg : x < 0 := lt_of_le_of_ne (not_lt.mp hx) hx0
  exact hne (gammaPDF_of_neg hxneg)

theorem independentGamma_iIndepFun (N : ℕ) (t : PositiveTheta) :
    iIndepFun (fun j (g : Fin N → ℝ) => g j)
      (Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)) := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  exact iIndepFun_pi (X := fun _ (x : ℝ) => x) (fun _ => aemeasurable_id)

theorem independentGamma_map_eval (N : ℕ) (t : PositiveTheta) (j : Fin N) :
    Measure.map (fun g : Fin N → ℝ => g j)
      (Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)) = gammaMeasure t.val 1 := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  exact (measurePreserving_eval (fun _ : Fin N => gammaMeasure t.val 1) j).map_eq

theorem dirichletWeights_eq_map_normalizedWeights (N : ℕ) (t : PositiveTheta) :
    dirichletWeights N t = Measure.map normalizedWeights
      (Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)) := rfl

theorem independentGamma_ae_pos (N : ℕ) (t : PositiveTheta) :
    ∀ᵐ g ∂Measure.pi (fun _ : Fin N => gammaMeasure t.val 1), ∀ j, 0 < g j := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  exact ae_all_iff.mpr fun j =>
    (measurePreserving_eval (fun _ : Fin N => gammaMeasure t.val 1) j).quasiMeasurePreserving.ae
      (gammaMeasure_ae_pos t.val 1)

theorem independentGamma_sum_pos {N : ℕ} (hN : 0 < N) (t : PositiveTheta) :
    ∀ᵐ g ∂Measure.pi (fun _ : Fin N => gammaMeasure t.val 1), 0 < ∑ j, g j := by
  filter_upwards [independentGamma_ae_pos N t] with g hg
  exact Finset.sum_pos' (fun j _ => (hg j).le) ⟨⟨0, hN⟩, Finset.mem_univ _, hg _⟩

instance dirichletWeights_isProbabilityMeasure (N : ℕ) (t : PositiveTheta) :
    IsProbabilityMeasure (dirichletWeights N t) := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  change IsProbabilityMeasure (Measure.map (normalizedWeights : (Fin N → ℝ) → _)
    (Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)))
  infer_instance

instance weightLaw_isProbabilityMeasure (N : ℕ) (θ : Theta) :
    IsProbabilityMeasure (weightLaw N θ) := by
  cases θ with
  | finite t => exact dirichletWeights_isProbabilityMeasure N t
  | infinity => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))

theorem dirichletWeights_ae_pos {N : ℕ} (hN : 0 < N) (t : PositiveTheta) :
    ∀ᵐ w ∂dirichletWeights N t, ∀ j, 0 < w j := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  change ∀ᵐ w ∂Measure.map normalizedWeights
    (Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)), ∀ j, 0 < w j
  apply (ae_map_iff (measurable_normalizedWeights N).aemeasurable ?_).mpr
  · filter_upwards [independentGamma_ae_pos N t, independentGamma_sum_pos hN t] with g hg hs
    exact fun j => div_pos (hg j) hs
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)

theorem dirichletWeights_ae_sum {N : ℕ} (hN : 0 < N) (t : PositiveTheta) :
    ∀ᵐ w ∂dirichletWeights N t, ∑ j, w j = 1 := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  change ∀ᵐ w ∂Measure.map normalizedWeights
    (Measure.pi (fun _ : Fin N => gammaMeasure t.val 1)), ∑ j, w j = 1
  apply (ae_map_iff (measurable_normalizedWeights N).aemeasurable ?_).mpr
  · filter_upwards [independentGamma_sum_pos hN t] with g hs
    exact normalizedWeights_sum g hs.ne'
  · exact measurableSet_eq_fun
      (Finset.measurable_fun_sum Finset.univ fun j _ => measurable_pi_apply j) measurable_const

theorem uniformWeights_pos {N : ℕ} (hN : 0 < N) : 0 < 1 / (N : ℝ) :=
  one_div_pos.mpr (by exact_mod_cast hN)

theorem uniformWeights_sum {N : ℕ} (hN : 0 < N) :
    ∑ _j : Fin N, (1 / (N : ℝ)) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem weightLaw_ae_pos {N : ℕ} (hN : 0 < N) (θ : Theta) :
    ∀ᵐ w ∂weightLaw N θ, ∀ j, 0 < w j := by
  cases θ with
  | finite t => exact dirichletWeights_ae_pos hN t
  | infinity =>
    apply (ae_dirac_iff ?_).mpr
    · exact fun _ => uniformWeights_pos hN
    · simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)

theorem weightLaw_ae_sum {N : ℕ} (hN : 0 < N) (θ : Theta) :
    ∀ᵐ w ∂weightLaw N θ, ∑ j, w j = 1 := by
  cases θ with
  | finite t => exact dirichletWeights_ae_sum hN t
  | infinity =>
    apply (ae_dirac_iff ?_).mpr
    · exact uniformWeights_sum hN
    · exact measurableSet_eq_fun
        (Finset.measurable_fun_sum Finset.univ fun j _ => measurable_pi_apply j) measurable_const

theorem weightLaw_ae_simplex {N : ℕ} (hN : 0 < N) (θ : Theta) :
    ∀ᵐ w ∂weightLaw N θ, (∀ j, 0 < w j) ∧ ∑ j, w j = 1 :=
  (weightLaw_ae_pos hN θ).and (weightLaw_ae_sum hN θ)

theorem weightLaw_ae_bounds {N : ℕ} (hN : 0 < N) (θ : Theta) :
    ∀ᵐ w ∂weightLaw N θ, ∀ j, 0 < w j ∧ w j ≤ 1 := by
  filter_upwards [weightLaw_ae_simplex hN θ] with w hw
  intro j
  refine ⟨hw.1 j, ?_⟩
  rw [← hw.2]
  exact Finset.single_le_sum (fun k _ => (hw.1 k).le) (Finset.mem_univ j)

def positiveWeightSimplex (N : ℕ) : Set (Fin N → ℝ) :=
  {w | (∀ j, 0 < w j) ∧ ∑ j, w j = 1}

theorem measurableSet_positiveWeightSimplex (N : ℕ) :
    MeasurableSet (positiveWeightSimplex N) := by
  change MeasurableSet ({w : Fin N → ℝ | ∀ j, 0 < w j} ∩ {w | ∑ j, w j = 1})
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
  · exact measurableSet_eq_fun
      (Finset.measurable_fun_sum Finset.univ fun j _ => measurable_pi_apply j) measurable_const

def weightSimplexLaw {N : ℕ} (hN : 0 < N) (θ : Theta) :
    ProbabilityMeasure (positiveWeightSimplex N) :=
  ⟨(weightLaw N θ).comap Subtype.val, by
    apply (MeasurableEmbedding.subtype_coe (measurableSet_positiveWeightSimplex N)).isProbabilityMeasure_comap
    filter_upwards [weightLaw_ae_simplex hN θ] with w hw
    exact ⟨⟨w, hw⟩, rfl⟩⟩

theorem weightSimplexLaw_map {N : ℕ} (hN : 0 < N) (θ : Theta) :
    Measure.map Subtype.val (weightSimplexLaw hN θ : Measure (positiveWeightSimplex N)) =
      weightLaw N θ := by
  change Measure.map Subtype.val (Measure.comap Subtype.val (weightLaw N θ)) = _
  rw [map_comap_subtype_coe (measurableSet_positiveWeightSimplex N)]
  exact Measure.restrict_eq_self_of_ae_mem (weightLaw_ae_simplex hN θ)

private theorem continuous_coeff_product {N : ℕ} (s : Finset (Fin N)) (k : ℕ) :
    Continuous (fun b : Row N =>
      (∏ j ∈ s, (Polynomial.X - Polynomial.C (b.val j))).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa only [Finset.prod_empty] using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Polynomial.coeff_mul]
    apply continuous_finsetSum
    intro p _
    apply Continuous.mul _ (ih p.2)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> first | exact continuous_const |
      exact continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)

theorem continuous_deletionCoefficients_joint_eval (N k : ℕ) :
    Continuous (fun p : Row N × (Fin N → ℝ) => deletionCoefficients p.1 p.2 k) := by
  classical
  simp only [deletionCoefficients, deletionPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp continuous_snd).mul
      ((continuous_coeff_product (Finset.univ.erase j) k).comp continuous_fst)

theorem continuous_deletionCoefficients_joint (N : ℕ) :
    Continuous (fun p : Row N × (Fin N → ℝ) => deletionCoefficients p.1 p.2) :=
  continuous_pi (continuous_deletionCoefficients_joint_eval N)

theorem measurable_deletionCoefficients_joint (N : ℕ) :
    Measurable (fun p : Row N × (Fin N → ℝ) => deletionCoefficients p.1 p.2) :=
  (continuous_deletionCoefficients_joint N).measurable

theorem continuous_deletionCoefficients_eval {N : ℕ} (b : Row N) (k : ℕ) :
    Continuous (fun w : Fin N → ℝ => deletionCoefficients b w k) := by
  simp only [deletionCoefficients, deletionPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const

theorem continuous_deletionCoefficients {N : ℕ} (b : Row N) :
    Continuous (deletionCoefficients b) :=
  continuous_pi (continuous_deletionCoefficients_eval b)

theorem measurable_deletionCoefficients {N : ℕ} (b : Row N) :
    Measurable (deletionCoefficients b) :=
  (continuous_deletionCoefficients b).measurable

end OrbitalBeta.Foundations
