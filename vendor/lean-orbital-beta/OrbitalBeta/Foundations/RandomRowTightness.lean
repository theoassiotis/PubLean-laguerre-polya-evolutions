module

public import OrbitalBeta.Foundations.WeightedTraceTightness
public import OrbitalBeta.Foundations.DirichletTraceKernel
public import OrbitalBeta.Foundations.WeakLawTightness

/-! Quantitative random-row coercivity and tightness from scalar Dirichlet trace mixtures. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

def dirichletTraceTailMass (t : PositiveTheta) : ℝ≥0∞ :=
  ENNReal.ofReal (1/(4*(8*(3+6/t.val))))

def dirichletTraceRowScale (t : PositiveTheta) (n : ℕ) : ℝ :=
  Real.sqrt (2*((n+1 : ℕ) : ℝ)*(((n+1 : ℕ) : ℝ)*t.val+1))

theorem dirichletTraceTailMass_pos (t : PositiveTheta) : 0 < dirichletTraceTailMass t := by
  unfold dirichletTraceTailMass
  apply ENNReal.ofReal_pos.mpr
  have ht := t.property
  positivity

theorem row_coord_le_of_dirichletTrace_tail_le (t : PositiveTheta) (n : ℕ)
    (b : Row (n+1)) {R : ℝ} (hR : 0 ≤ R)
    (htail : dirichletTraceKernel t n b {x : ℝ | R < |x|} ≤ dirichletTraceTailMass t) :
    ∀ i, |b.val i| ≤ dirichletTraceRowScale t n * R := by
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  let D : ℝ := N*(N*t.val+1)
  let s : ℝ := ∫ w, (weightedTrace b.val w)^2 ∂dirichletWeights (n+1) t
  have hN : 0 < N := by dsimp [N]; positivity
  have ht := t.property
  have hD : 0 < D := by dsimp [D]; positivity
  have hLp : MemLp (fun x : ℝ => x) 4 (dirichletTraceKernel t n b) := by
    rw [dirichletTraceKernel_apply]
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (measurable_weightedTrace b.val).aemeasurable).mpr
        (memLp_four_weightedTrace (Nat.succ_pos n) t b.val)
  have hmoment (k : ℕ) : (∫ x : ℝ, x^k ∂dirichletTraceKernel t n b) =
      ∫ w, (weightedTrace b.val w)^k ∂dirichletWeights (n+1) t := by
    rw [dirichletTraceKernel_apply]
    exact integral_map (measurable_weightedTrace b.val).aemeasurable
      (measurable_id.pow_const k).aestronglyMeasurable
  have hfour : (∫ x : ℝ, x^4 ∂dirichletTraceKernel t n b) ≤
      (8*(3+6/t.val))*(∫ x : ℝ, x^2 ∂dirichletTraceKernel t n b)^2 := by
    rw [hmoment 4, hmoment 2]
    exact integral_weightedTrace_pow_four_le_second_sq (Nat.succ_pos n) t b.val
  have hsecond := secondMoment_le_of_fourthMoment_tail
    (by positivity : 0 < 8*(3+6/t.val)) hR hLp hfour htail
  rw [hmoment 2] at hsecond
  change s ≤ 2*R^2 at hsecond
  have hformula : s = (t.val*(∑ i, b.val i)^2 + ∑ i, (b.val i)^2)/D :=
    integral_weightedTrace_sq (Nat.succ_pos n) t b.val
  have hmul := (eq_div_iff hD.ne').mp hformula
  have hq : (∑ i, (b.val i)^2) ≤ D*(2*R^2) := by
    have hnonneg := mul_nonneg t.property.le (sq_nonneg (∑ i, b.val i))
    nlinarith [mul_le_mul_of_nonneg_left hsecond hD.le]
  intro i
  have hcoord : (b.val i)^2 ≤ ∑ j, (b.val j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (b.val j)) (Finset.mem_univ i)
  have hscale : 0 ≤ dirichletTraceRowScale t n * R :=
    mul_nonneg (Real.sqrt_nonneg _) hR
  apply (sq_le_sq₀ (abs_nonneg _) hscale).mp
  rw [sq_abs, mul_pow]
  unfold dirichletTraceRowScale
  rw [Real.sq_sqrt (by positivity)]
  change (b.val i)^2 ≤ (2*N*(N*t.val+1))*R^2
  nlinarith

/-- Every row outside a fixed coordinate box contributes a uniform scalar tail mass. -/
theorem dirichletTrace_tail_mass_le (t : PositiveTheta) (n : ℕ) (b : Row (n+1))
    {R : ℝ} (hR : 0 ≤ R)
    (hb : ∃ i, dirichletTraceRowScale t n*R < |b.val i|) :
    dirichletTraceTailMass t ≤ dirichletTraceKernel t n b {x : ℝ | R < |x|} := by
  apply le_of_lt
  apply lt_of_not_ge
  intro htail
  obtain ⟨i,hi⟩ := hb
  exact (not_lt_of_ge (row_coord_le_of_dirichletTrace_tail_le t n b hR htail i)) hi

/-- Integrating the pointwise coercivity inequality controls random-row tails by
actual scalar trace-mixture tails, for arbitrary row measures. -/
theorem measure_row_tail_le_trace_mixture (t : PositiveTheta) (n : ℕ)
    (μ : Measure (Row (n+1))) {R : ℝ} (hR : 0 ≤ R) :
    dirichletTraceTailMass t *
      μ {b | ∃ i, dirichletTraceRowScale t n*R < |b.val i|} ≤
      (dirichletTraceKernel t n ∘ₘ μ) {x : ℝ | R < |x|} := by
  let A : Set (Row (n+1)) := {b | ∃ i, dirichletTraceRowScale t n*R < |b.val i|}
  have hA : MeasurableSet A := by
    have heq : A = ⋃ i : Fin (n+1), {b : Row (n+1) | dirichletTraceRowScale t n*R < |b.val i|} := by
      ext b
      simp only [A, mem_ofPred_eq, mem_iUnion]
    rw [heq]
    apply MeasurableSet.iUnion
    intro i
    convert! measurableSet_lt measurable_const
      (((measurable_pi_apply i).comp measurable_subtype_coe).norm) using 1
    infer_instance
  have htail : MeasurableSet {x : ℝ | R < |x|} := by
    convert! measurableSet_lt measurable_const measurable_id.norm using 1
    infer_instance
  rw [Measure.bind_apply htail (Kernel.aemeasurable _)]
  rw [← lintegral_indicator_const hA]
  apply lintegral_mono
  intro b
  by_cases hb : b ∈ A
  · rw [indicator_of_mem hb]
    exact dirichletTrace_tail_mass_le t n b hR hb
  · rw [indicator_of_notMem hb]
    exact zero_le

/-- The closed coordinate boxes in a weak decreasing chamber are compact. -/
def rowCoordinateBox (N : ℕ) (B : ℝ) : Set (Row N) := {b | ∀ i, |b.val i| ≤ B}

theorem isCompact_rowCoordinateBox (N : ℕ) (B : ℝ) :
    IsCompact (rowCoordinateBox N B) := by
  have hrange : IsClosed (Set.range (fun b : Row N => b.val)) := by
    have heq : Set.range (fun b : Row N => b.val) = {x : Fin N → ℝ | Antitone x} := by
      ext x
      constructor
      · rintro ⟨b,rfl⟩
        exact b.property
      · intro hx
        exact ⟨⟨x,hx⟩,rfl⟩
    rw [heq]
    exact isClosed_row N
  have h := Topology.IsInducing.subtypeVal.isCompact_preimage hrange
    (isCompact_Icc (a := fun _ : Fin N => -B) (b := fun _ : Fin N => B))
  convert! h using 1
  ext b
  simp only [rowCoordinateBox, mem_ofPred_eq, abs_le]
  exact forall_and

/-- Tightness of scalar Dirichlet trace mixtures forces tightness of arbitrary
fixed-rank row measures. No deterministic row bound or moment bound is assumed. -/
theorem isTightMeasureSet_rows_of_dirichletTrace_mixtures {ι : Type*}
    (t : PositiveTheta) (n : ℕ) (μ : ι → Measure (Row (n+1)))
    (htight : IsTightMeasureSet (Set.range (fun i => dirichletTraceKernel t n ∘ₘ μ i))) :
    IsTightMeasureSet (Set.range μ) := by
  have hδ : 0 < dirichletTraceTailMass t := dirichletTraceTailMass_pos t
  have hδfinite : dirichletTraceTailMass t ≠ ∞ := ENNReal.ofReal_ne_top
  have ht := tendsto_measure_norm_gt_of_isTightMeasureSet htight
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  have hδε : 0 < dirichletTraceTailMass t*ε := by positivity
  obtain ⟨r,hr⟩ := (ht.eventually (gt_mem_nhds hδε)).exists
  let R := max r 0
  let B := dirichletTraceRowScale t n*R
  refine ⟨rowCoordinateBox (n+1) B, isCompact_rowCoordinateBox _ _, ?_⟩
  rintro ν ⟨i,rfl⟩
  have hcompl : (rowCoordinateBox (n+1) B)ᶜ =
      {b | ∃ j, dirichletTraceRowScale t n*R < |b.val j|} := by
    ext b
    simp only [rowCoordinateBox, mem_compl_iff, mem_ofPred_eq, not_forall, not_le, B]
  rw [hcompl]
  apply (ENNReal.mul_le_mul_iff_right hδ.ne' hδfinite).mp
  apply (measure_row_tail_le_trace_mixture t n (μ i) (le_max_right r 0)).trans
  apply le_trans _ hr.le
  apply le_trans (measure_mono (show {x : ℝ | R < |x|} ⊆ {x : ℝ | r < ‖x‖} from ?_))
  · exact le_iSup_of_le (dirichletTraceKernel t n ∘ₘ μ i)
      (le_iSup_of_le (Set.mem_range_self i) le_rfl)
  · intro x hx
    change r < ‖x‖
    rw [Real.norm_eq_abs]
    exact lt_of_le_of_lt (le_max_left r 0) hx

end OrbitalBeta.Foundations
