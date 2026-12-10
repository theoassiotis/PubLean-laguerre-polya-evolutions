module

public import OrbitalBeta.Foundations.PositiveSpikeLink
public import OrbitalBeta.Foundations.DirichletDuality
public import OrbitalBeta.Foundations.CoherentExtension

/-! Actual beta--Gamma splitting for the positive-spike row subfamily. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology ENNReal BigOperators NNReal
namespace OrbitalBeta.Foundations
open Draft

/-- The sum of all Gamma coordinates except the first is independent of the first. -/
theorem gammaPi_map_sum_succ_head (t : PositiveTheta) (n : ℕ) :
    (Measure.pi (fun _ : Fin (n+2) => gammaMeasure t.val 1)).map
      (fun g => ((∑ i : Fin (n+1), g i.succ), g 0)) =
      (gammaMeasure (((n+1 : ℕ) : ℝ)*t.val) 1).prod (gammaMeasure t.val 1) := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  let : IsProbabilityMeasure (gammaMeasure (((n+1 : ℕ) : ℝ)*t.val) 1) :=
    isProbabilityMeasure_gammaMeasure (mul_pos (by positivity) t.property) zero_lt_one
  let μ := Measure.pi (fun _ : Fin (n+2) => gammaMeasure t.val 1)
  let ν := Measure.pi (fun _ : Fin (n+1) => gammaMeasure t.val 1)
  have hsplit : μ.map (fun g => (g 0, fun i : Fin (n+1) => g i.succ)) =
      (gammaMeasure t.val 1).prod ν := by
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => gammaMeasure t.val 1) 0).map_eq
  have hsum : ν.map (fun g => ∑ i, g i) = gammaMeasure (((n+1 : ℕ) : ℝ)*t.val) 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ν] using
      gammaMeasure_map_sum_pi (fun _ : Fin (n+1) => t.val) (fun _ => t.property) zero_lt_one
  have h := congrArg (fun ρ : Measure (ℝ × (Fin (n+1) → ℝ)) =>
    ρ.map (fun p => ((∑ i, p.2 i), p.1))) hsplit
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
  change μ.map (fun g => ((∑ i : Fin (n+1), g i.succ),g 0)) = _ at h
  rw [show (fun p : ℝ × (Fin (n+1) → ℝ) => ((∑ i, p.2 i),p.1)) =
      Prod.swap ∘ Prod.map id (fun g => ∑ i, g i) from rfl,
    ← Measure.map_map measurable_swap (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop),
    Measure.map_id, hsum, Measure.prod_swap] at h
  exact h

/-- An independent actual Dirichlet vector and Gamma radius split into independent
Gamma masses at the head and its complement, with the complement listed first. -/
theorem dirichlet_gamma_map_complement_head (t : PositiveTheta) (n : ℕ) :
    ((dirichletWeights (n+2) t).prod (gammaMeasure (((n+2 : ℕ) : ℝ)*t.val) 1)).map
      (fun p => (p.2*(1-p.1 0), p.2*p.1 0)) =
      (gammaMeasure (((n+1 : ℕ) : ℝ)*t.val) 1).prod (gammaMeasure t.val 1) := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  let μ := Measure.pi (fun _ : Fin (n+2) => gammaMeasure t.val 1)
  have hrad : μ.map (fun g => (normalizedWeights g, ∑ i, g i)) =
      (dirichletWeights (n+2) t).prod (gammaMeasure (((n+2 : ℕ) : ℝ)*t.val) 1) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      dirichletWeights_eq_map_normalizedWeights, μ] using
      gammaPi_map_normalizedWeights_sum (by omega : 0 < n+2)
        (fun _ : Fin (n+2) => t.val) (fun _ => t.property)
  have hpos : ∀ᵐ g ∂μ, ∀ i, 0 < g i := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin (n+2) => gammaMeasure t.val 1) i).quasiMeasurePreserving.ae
      (gammaMeasure_ae_pos t.val 1)
  have heq : (fun g : Fin (n+2) → ℝ =>
      ((∑ i, g i)*(1-normalizedWeights g 0), (∑ i, g i)*normalizedWeights g 0)) =ᵐ[μ]
      (fun g => ((∑ i : Fin (n+1), g i.succ),g 0)) := by
    filter_upwards [hpos] with g hg
    have hsum : 0 < ∑ i, g i := Finset.sum_pos (fun i _ => hg i) Finset.univ_nonempty
    simp only [normalizedWeights]
    apply Prod.ext
    · rw [mul_sub, mul_one, mul_div_cancel₀ _ hsum.ne']
      rw [Fin.sum_univ_succ]
      ring
    · exact mul_div_cancel₀ _ hsum.ne'
  rw [← hrad, Measure.map_map (by fun_prop)
    ((measurable_normalizedWeights (n+2)).prodMk (by fun_prop))]
  simp only [Function.comp_def]
  rw [Measure.map_congr heq]
  exact gammaPi_map_sum_succ_head t n

/-- The remaining radial mass has exactly the lower-rank Gamma law. -/
theorem dirichlet_gamma_map_complement (t : PositiveTheta) (n : ℕ) :
    ((dirichletWeights (n+2) t).prod (gammaMeasure (((n+2 : ℕ) : ℝ)*t.val) 1)).map
      (fun p => p.2*(1-p.1 0)) = gammaMeasure (((n+1 : ℕ) : ℝ)*t.val) 1 := by
  let : IsProbabilityMeasure (gammaMeasure t.val 1) :=
    isProbabilityMeasure_gammaMeasure t.property zero_lt_one
  have h := congrArg (fun ρ : Measure (ℝ × ℝ) => ρ.map Prod.fst)
    (dirichlet_gamma_map_complement_head t n)
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod] at h
  simpa only [Function.comp_def, measure_univ, one_smul] using h

/-- Radius-first version for iterated sampling from a Gamma row amplitude. -/
theorem gamma_dirichlet_map_complement_head (t : PositiveTheta) (n : ℕ) :
    ((gammaMeasure (((n+2 : ℕ) : ℝ)*t.val) 1).prod (dirichletWeights (n+2) t)).map
      (fun p => (p.1*(1-p.2 0), p.1*p.2 0)) =
      (gammaMeasure (((n+1 : ℕ) : ℝ)*t.val) 1).prod (gammaMeasure t.val 1) := by
  let : IsProbabilityMeasure (gammaMeasure (((n+2 : ℕ) : ℝ)*t.val) 1) :=
    isProbabilityMeasure_gammaMeasure (mul_pos (by positivity) t.property) zero_lt_one
  let : IsProbabilityMeasure (dirichletWeights (n+2) t) := dirichletWeights_isProbabilityMeasure (n+2) t
  have hswap := Measure.prod_swap (μ := dirichletWeights (n+2) t)
    (ν := gammaMeasure (((n+2 : ℕ) : ℝ)*t.val) 1)
  rw [← hswap, Measure.map_map (by fun_prop) measurable_swap]
  exact dirichlet_gamma_map_complement_head t n

theorem gamma_dirichlet_map_complement (t : PositiveTheta) (n : ℕ) :
    ((gammaMeasure (((n+2 : ℕ) : ℝ)*t.val) 1).prod (dirichletWeights (n+2) t)).map
      (fun p => p.1*(1-p.2 0)) = gammaMeasure (((n+1 : ℕ) : ℝ)*t.val) 1 := by
  let : IsProbabilityMeasure (gammaMeasure (((n+2 : ℕ) : ℝ)*t.val) 1) :=
    isProbabilityMeasure_gammaMeasure (mul_pos (by positivity) t.property) zero_lt_one
  let : IsProbabilityMeasure (dirichletWeights (n+2) t) := dirichletWeights_isProbabilityMeasure (n+2) t
  have hswap := Measure.prod_swap (μ := dirichletWeights (n+2) t)
    (ν := gammaMeasure (((n+2 : ℕ) : ℝ)*t.val) 1)
  rw [← hswap, Measure.map_map (by fun_prop) measurable_swap]
  exact dirichlet_gamma_map_complement t n

/-- Actual Gamma-amplitude row laws, retaining a signed flat background and allowing zero scale. -/
def positiveSpikeGammaRowLaw (t : PositiveTheta) (c : ℝ) (scale : ℝ≥0) (n : ℕ) :
    ProbabilityMeasure (Row (n+1)) := by
  let : IsProbabilityMeasure (gammaMeasure (((n+1 : ℕ) : ℝ)*t.val) 1) :=
    isProbabilityMeasure_gammaMeasure (mul_pos (by positivity) t.property) zero_lt_one
  exact ((gammaMeasure (((n+1 : ℕ) : ℝ)*t.val) 1).map
    (fun g => positiveSpikeRow n c (Real.toNNReal ((scale : ℝ)*g)))).toProbabilityMeasure

theorem positiveSpikeGammaRowLaw_coe (t : PositiveTheta) (c : ℝ) (scale : ℝ≥0) (n : ℕ) :
    (positiveSpikeGammaRowLaw t c scale n : Measure (Row (n+1))) =
      (gammaMeasure (((n+1 : ℕ) : ℝ)*t.val) 1).map
        (fun g => positiveSpikeRow n c (Real.toNNReal ((scale : ℝ)*g))) := rfl

private theorem measurable_spikeGammaMap (n : ℕ) (c : ℝ) (scale : ℝ≥0) :
    Measurable (fun g : ℝ => positiveSpikeRow n c (Real.toNNReal ((scale : ℝ)*g))) :=
  (continuous_positiveSpikeRow n c).measurable.comp
    (measurable_const.mul measurable_id).real_toNNReal

/-- Gamma radial splitting, followed by the actual row sampler. -/
theorem gamma_dirichlet_map_positiveSpike (t : PositiveTheta) (n : ℕ) (c : ℝ) (scale : ℝ≥0) :
    ((gammaMeasure (((n+2 : ℕ) : ℝ)*t.val) 1).prod (dirichletWeights (n+2) t)).map
      (fun p => positiveSpikeRow n c (Real.toNNReal ((scale : ℝ)*(p.1*(1-p.2 0))))) =
      (positiveSpikeGammaRowLaw t c scale n : Measure (Row (n+1))) := by
  rw [positiveSpikeGammaRowLaw_coe, ← gamma_dirichlet_map_complement t n,
    Measure.map_map (measurable_spikeGammaMap n c scale) (by fun_prop)]
  rfl

/-- The actual single-spike Gamma row family satisfies all adjacent backward marginals. -/
theorem positiveSpikeGammaRowLaw_backward (t : PositiveTheta) (c : ℝ) (scale : ℝ≥0) :
    BackwardMarginals (OrbitalBeta.dixonAnderson (.finite t)) (positiveSpikeGammaRowLaw t c scale) := by
  intro n
  let ρ := gammaMeasure (((n+2 : ℕ) : ℝ)*t.val) 1
  let D := dirichletWeights (n+2) t
  let f : ℝ × (Fin (n+2) → ℝ) → Row (n+1) :=
    fun p => positiveSpikeRow n c (Real.toNNReal ((scale : ℝ)*(p.1*(1-p.2 0))))
  have hf : Measurable f := (continuous_positiveSpikeRow n c).measurable.comp
    (show Measurable (fun p : ℝ × (Fin (n+2) → ℝ) =>
      (scale : ℝ)*(p.1*(1-p.2 0))) by fun_prop).real_toNNReal
  have htransport : (ρ.prod D).map f = (positiveSpikeGammaRowLaw t c scale n : Measure (Row (n+1))) :=
    gamma_dirichlet_map_positiveSpike t n c scale
  have hpos : ∀ᵐ g ∂ρ, 0 < g := gammaMeasure_ae_pos _ _
  have heq (g : ℝ) (hg : 0 < g) :
      (fun w => positiveSpikeRow n c (positiveSpikeAmplitude n (Real.toNNReal ((scale : ℝ)*g)) w)) =
      fun w => f (g,w) := by
    funext w
    apply congrArg (positiveSpikeRow n c)
    apply congrArg Real.toNNReal
    change (Real.toNNReal ((scale : ℝ)*g) : ℝ)*(1-w 0) = (scale : ℝ)*(g*(1-w 0))
    calc
      _ = ((scale : ℝ)*g)*(1-w 0) := by
        convert! congrArg (fun y : ℝ => y*(1-w 0))
          (Real.coe_toNNReal ((scale : ℝ)*g) (mul_nonneg scale.property hg.le))
      _ = _ := by ring
  rw [← htransport, positiveSpikeGammaRowLaw_coe]
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hf hS, Measure.prod_apply (hf hS),
    Measure.bind_apply hS (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hS) (measurable_spikeGammaMap (n+1) c scale)]
  apply lintegral_congr_ae
  filter_upwards [hpos] with g hg
  rw [dixonAnderson_finite_positiveSpikeRow, heq g hg]
  exact (Measure.map_apply (hf.comp measurable_prodMk_left) hS).symm

end OrbitalBeta.Foundations
