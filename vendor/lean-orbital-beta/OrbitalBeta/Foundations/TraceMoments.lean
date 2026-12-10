module

public import OrbitalBeta.Foundations.WeightedTrace
public import OrbitalBeta.Foundations.DirichletMoments

/-! Finite one-step trace moments for every positive theta. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

def weightedTrace {N : ℕ} (b w : Fin N → ℝ) : ℝ := ∑ j, w j * b j

theorem integrable_weightedTrace {N : ℕ} (hN : 0 < N) (t : PositiveTheta)
    (b : Fin N → ℝ) : Integrable (weightedTrace b) (dirichletWeights N t) := by
  apply integrable_finsetSum
  intro j _
  have h := integrable_coordinate_pow_dirichletWeights hN t j 1
  simpa only [pow_one] using h.mul_const (b j)

theorem integral_weightedTrace {N : ℕ} (hN : 0 < N) (t : PositiveTheta)
    (b : Fin N → ℝ) : (∫ w, weightedTrace b w ∂dirichletWeights N t) =
      (∑ j, b j) / (N : ℝ) := by
  unfold weightedTrace
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const, integral_coordinate_dirichletWeights hN t]
    rw [← Finset.mul_sum]
    ring
  · intro j _
    have h := integrable_coordinate_pow_dirichletWeights hN t j 1
    simpa only [pow_one] using h.mul_const (b j)

lemma integral_coordinate_pair_dirichletWeights {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (j k : Fin N) :
    (∫ w : Fin N → ℝ, w j * w k ∂dirichletWeights N t) =
      t.val / ((N : ℝ)*((N : ℝ)*t.val+1)) +
        if j = k then 1 / ((N : ℝ)*((N : ℝ)*t.val+1)) else 0 := by
  by_cases h : j = k
  · subst k
    simp only [ite_true, ← pow_two]
    rw [integral_coordinate_sq_dirichletWeights hN t]
    ring
  · rw [integral_coordinate_mul_dirichletWeights hN t j k h, ite_eq_right (by simpa using h), add_zero]

lemma weightedTrace_sq {N : ℕ} (b w : Fin N → ℝ) :
    (weightedTrace b w)^2 = ∑ j, ∑ k, (b j * b k) * (w j * w k) := by
  unfold weightedTrace
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem integrable_weightedTrace_sq {N : ℕ} (hN : 0 < N) (t : PositiveTheta)
    (b : Fin N → ℝ) : Integrable (fun w => (weightedTrace b w)^2)
      (dirichletWeights N t) := by
  simp_rw [weightedTrace_sq]
  apply integrable_finsetSum
  intro j _
  apply integrable_finsetSum
  intro k _
  exact (integrable_coordinate_mul_dirichletWeights hN t j k).const_mul _

theorem integral_weightedTrace_sq {N : ℕ} (hN : 0 < N) (t : PositiveTheta)
    (b : Fin N → ℝ) : (∫ w, (weightedTrace b w)^2 ∂dirichletWeights N t) =
      (t.val * (∑ j, b j)^2 + ∑ j, (b j)^2) /
        ((N : ℝ)*((N : ℝ)*t.val+1)) := by
  simp_rw [weightedTrace_sq]
  rw [integral_finsetSum]
  · have hp (j : Fin N) :
        (∫ w, ∑ k, (b j*b k)*(w j*w k) ∂dirichletWeights N t) =
        ∑ k, (b j*b k)*(t.val / ((N : ℝ)*((N : ℝ)*t.val+1)) +
          if j=k then 1 / ((N : ℝ)*((N : ℝ)*t.val+1)) else 0) := by
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul, integral_coordinate_pair_dirichletWeights hN t]
      · intro k _
        exact (integrable_coordinate_mul_dirichletWeights hN t j k).const_mul _
    simp_rw [hp, mul_add, Finset.sum_add_distrib]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [← Finset.sum_mul]
    have hs : (∑ j, ∑ k, b j*b k) = (∑ j, b j)^2 := by
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [hs]
    simp_rw [← pow_two]
    ring
  · intro j _
    apply integrable_finsetSum
    intro k _
    exact (integrable_coordinate_mul_dirichletWeights hN t j k).const_mul _

theorem memLp_two_weightedTrace {N : ℕ} (hN : 0 < N) (t : PositiveTheta)
    (b : Fin N → ℝ) : MemLp (weightedTrace b) 2 (dirichletWeights N t) := by
  apply (memLp_two_iff_integrable_sq ?_).mpr (integrable_weightedTrace_sq hN t b)
  exact (Finset.measurable_fun_sum Finset.univ
    fun j _ => (show Measurable (fun w : Fin N → ℝ => w j) from measurable_pi_apply j).mul measurable_const).aestronglyMeasurable

theorem variance_weightedTrace {N : ℕ} (hN : 0 < N) (t : PositiveTheta)
    (b : Fin N → ℝ) : variance (weightedTrace b) (dirichletWeights N t) =
      ((N : ℝ) * (∑ j, (b j)^2) - (∑ j, b j)^2) /
        ((N : ℝ)^2 * ((N : ℝ)*t.val+1)) := by
  rw [variance_eq_sub (memLp_two_weightedTrace hN t b)]
  change (∫ w, (weightedTrace b w)^2 ∂dirichletWeights N t) -
    (∫ w, weightedTrace b w ∂dirichletWeights N t)^2 = _
  rw [integral_weightedTrace_sq hN t b, integral_weightedTrace hN t b]
  have hnpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have ht : 0 < t.val := t.property
  have hn : (N : ℝ) ≠ 0 := hnpos.ne' 
  have hd : (N : ℝ)*t.val+1 ≠ 0 := by positivity
  have hd' : 1 + t.val*(N : ℝ) ≠ 0 := by
    have hnpos : 0 < (N : ℝ) := by exact_mod_cast hN
    positivity
  field_simp [hn, hd, hd']
  ring

lemma measurable_lostTrace {N : ℕ} (b : Row (N+1)) :
    Measurable (fun a : Row N => rowSum b - rowSum a) :=
  measurable_const.sub (measurable_rowSum N)

lemma measurable_weightedTrace {N : ℕ} (b : Fin N → ℝ) : Measurable (weightedTrace b) :=
  Finset.measurable_fun_sum Finset.univ
    fun j _ => (show Measurable (fun w : Fin N → ℝ => w j) from measurable_pi_apply j).mul measurable_const

theorem memLp_two_lostTrace (t : PositiveTheta) (n : ℕ) (b : Row (n+2)) :
    MemLp (fun a => rowSum b - rowSum a) 2 (OrbitalBeta.dixonAnderson (.finite t) n b) := by
  have hmap : MemLp (id : ℝ → ℝ) 2
      (Measure.map (fun a => rowSum b - rowSum a)
        (OrbitalBeta.dixonAnderson (.finite t) n b)) := by
    rw [dixonAnderson_map_trace]
    change MemLp (id : ℝ → ℝ) 2 (Measure.map (weightedTrace b.val) (dirichletWeights (n+2) t))
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (measurable_weightedTrace b.val).aemeasurable).mpr
      (memLp_two_weightedTrace (by omega) t b.val)
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_lostTrace b).aemeasurable).mp hmap

theorem integral_lostTrace (t : PositiveTheta) (n : ℕ) (b : Row (n+2)) :
    (∫ a, rowSum b - rowSum a ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      rowSum b / ((n+2 : ℕ) : ℝ) := by
  have hi := integral_map (μ := OrbitalBeta.dixonAnderson (.finite t) n b)
    (f := id) (measurable_lostTrace b).aemeasurable measurable_id.aestronglyMeasurable
  simp only [id_eq] at hi
  rw [← hi, dixonAnderson_map_trace]
  change (∫ x, id x ∂Measure.map (weightedTrace b.val) (dirichletWeights (n+2) t)) = _
  rw [integral_map (measurable_weightedTrace b.val).aemeasurable
    measurable_id.aestronglyMeasurable]
  exact integral_weightedTrace (by omega) t b.val

theorem variance_lostTrace (t : PositiveTheta) (n : ℕ) (b : Row (n+2)) :
    variance (fun a => rowSum b - rowSum a) (OrbitalBeta.dixonAnderson (.finite t) n b) =
      (((n+2 : ℕ) : ℝ) * (∑ j, (b.val j)^2) - (rowSum b)^2) /
        (((n+2 : ℕ) : ℝ)^2 * (((n+2 : ℕ) : ℝ)*t.val+1)) := by
  have hv : variance (id : ℝ → ℝ)
      (Measure.map (fun a => rowSum b - rowSum a)
        (OrbitalBeta.dixonAnderson (.finite t) n b)) =
      variance (fun a => rowSum b - rowSum a)
        (OrbitalBeta.dixonAnderson (.finite t) n b) := by
    simpa only [Function.comp_def, id_eq] using
      (variance_map measurable_id.aemeasurable (measurable_lostTrace b).aemeasurable)
  rw [← hv, dixonAnderson_map_trace]
  change variance id (Measure.map (weightedTrace b.val) (dirichletWeights (n+2) t)) = _
  have hw : variance (id : ℝ → ℝ)
      (Measure.map (weightedTrace b.val) (dirichletWeights (n+2) t)) =
      variance (weightedTrace b.val) (dirichletWeights (n+2) t) := by
    simpa only [Function.comp_def, id_eq] using
      (variance_map measurable_id.aemeasurable (measurable_weightedTrace b.val).aemeasurable)
  rw [hw]
  exact variance_weightedTrace (by omega) t b.val

end OrbitalBeta.Foundations
