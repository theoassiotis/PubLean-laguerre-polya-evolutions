module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Real probability measures with bounded support are determined by their
ordinary moments. All exponential integrability is supplied by the bounds. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta.Foundations

private def compactPolynomialHom (N : ℕ) :
    MvPolynomial (Fin N) ℝ →ₐ[ℝ] C(Fin N → ℝ, ℝ) where
  toFun p := ⟨fun x => MvPolynomial.eval x p, p.continuous_eval⟩
  map_zero' := by ext x; simp
  map_one' := by ext x; simp
  map_add' p q := by ext x; simp
  map_mul' p q := by ext x; simp
  commutes' r := by ext x; simp

private theorem compactPolynomialHom_separates (N : ℕ) :
    (compactPolynomialHom N).range.SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine ⟨_, ⟨compactPolynomialHom N (MvPolynomial.X i),
    (compactPolynomialHom N).mem_range_self _, rfl⟩, ?_⟩
  simpa only [compactPolynomialHom, AlgHom.coe_mk, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, ContinuousMap.coe_mk, MvPolynomial.eval_X] using hi

private theorem compact_integrable {N : ℕ}
    {μ : Measure (Fin N → ℝ)} [IsFiniteMeasure μ] {K : Set (Fin N → ℝ)}
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) {f : (Fin N → ℝ) → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  have h := hf.continuousOn.integrableOn_compact hK (μ := μ)
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h
  exact h

/-- Compact multivariate moment uniqueness also for subprobability measures,
as needed for radial restrictions of a normalized-Gamma joint law. -/
theorem measure_eq_of_compact_monomial_integrals_finite {N : ℕ}
    {μ ν : Measure (Fin N → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {K : Set (Fin N → ℝ)} (hK : IsCompact K)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K)
    (hm : ∀ k : Fin N → ℕ,
      (∫ x, ∏ i, (x i)^(k i) ∂μ) = ∫ x, ∏ i, (x i)^(k i) ∂ν) : μ = ν := by
  classical
  have hp : ∀ p : MvPolynomial (Fin N) ℝ,
      (∫ x, MvPolynomial.eval x p ∂μ) = ∫ x, MvPolynomial.eval x p ∂ν := by
    intro p
    simp only [MvPolynomial.eval_eq']
    have hi (ρ : Measure (Fin N → ℝ)) [IsFiniteMeasure ρ]
        (hρ : ∀ᵐ x ∂ρ, x ∈ K) (d : Fin N →₀ ℕ) :
        Integrable (fun x => p.coeff d * ∏ i, (x i)^(d i)) ρ :=
      compact_integrable hK hρ
        (continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_apply i).pow _))
    rw [integral_finsetSum _ (fun d _ => hi μ hμ d),
      integral_finsetSum _ (fun d _ => hi ν hν d)]
    apply Finset.sum_congr rfl
    intro d _
    rw [integral_const_mul, integral_const_mul, hm d]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  let T := μ.real Set.univ + ν.real Set.univ + 1
  have hμmass : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
  have hνmass : 0 ≤ ν.real Set.univ := ENNReal.toReal_nonneg
  have hT : 0 < T := by dsimp [T]; positivity
  let η := ε / T
  have hη : 0 < η := div_pos hε hT
  obtain ⟨g, hg, hclose⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (compactPolynomialHom_separates N) f.toContinuousMap hK hη
  obtain ⟨p, rfl⟩ := hg
  let q := compactPolynomialHom N p
  have hqiμ : Integrable (fun x => q x) μ := compact_integrable hK hμ q.continuous
  have hqiν : Integrable (fun x => q x) ν := compact_integrable hK hν q.continuous
  have hboundμ : ∀ᵐ x ∂μ, ‖f x - q x‖ ≤ η :=
    hμ.mono fun x hx => by
      have hc := (hclose x hx).le
      change ‖q x - f x‖ ≤ η at hc
      simpa only [norm_sub_rev] using hc
  have hboundν : ∀ᵐ x ∂ν, ‖f x - q x‖ ≤ η :=
    hν.mono fun x hx => by
      have hc := (hclose x hx).le
      change ‖q x - f x‖ ≤ η at hc
      simpa only [norm_sub_rev] using hc
  have hbμ : dist (∫ x, f x ∂μ) (∫ x, q x ∂μ) ≤ η * μ.real Set.univ := by
    rw [dist_eq_norm, ← integral_sub (f.integrable (μ := μ)) hqiμ]
    exact norm_integral_le_of_norm_le_const hboundμ
  have hbν : dist (∫ x, f x ∂ν) (∫ x, q x ∂ν) ≤ η * ν.real Set.univ := by
    rw [dist_eq_norm, ← integral_sub (f.integrable (μ := ν)) hqiν]
    exact norm_integral_le_of_norm_le_const hboundν
  have hpeq : (∫ x, q x ∂μ) = ∫ x, q x ∂ν := hp p
  calc
    dist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤
        dist (∫ x, f x ∂μ) (∫ x, q x ∂μ) +
        dist (∫ x, q x ∂μ) (∫ x, f x ∂ν) := dist_triangle _ _ _
    _ ≤ η * μ.real Set.univ + η * ν.real Set.univ :=
      add_le_add hbμ (by simpa only [hpeq, dist_comm] using hbν)
    _ ≤ ε := by
      have ht : μ.real Set.univ + ν.real Set.univ ≤ T := by dsimp [T]; linarith
      calc
        _ = η * (μ.real Set.univ + ν.real Set.univ) := by ring
        _ ≤ η * T := mul_le_mul_of_nonneg_left ht hη.le
        _ = ε := by dsimp [η]; exact div_mul_cancel₀ ε (ne_of_gt hT)

theorem integrable_exp_mul_of_ae_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {C : ℝ} (hC : ∀ᵐ x ∂μ, |x| ≤ C) (t : ℝ) :
    Integrable (fun x => Real.exp (t*x)) μ := by
  apply (integrable_const (Real.exp (|t| * C))).mono' (by fun_prop)
  filter_upwards [hC] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self (t*x)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg t))

theorem integrableExpSet_id_eq_univ_of_ae_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {C : ℝ} (hC : ∀ᵐ x ∂μ, |x| ≤ C) : integrableExpSet id μ = Set.univ := by
  ext t
  exact iff_of_true (integrable_exp_mul_of_ae_abs_le hC t) (Set.mem_univ t)

/-- A bounded real probability law is determined by every natural-power moment.
The bounds may differ for the two measures and include singleton supports. -/
theorem probabilityMeasure_eq_of_bounded_moments {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C D : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ C) (hν : ∀ᵐ x ∂ν, |x| ≤ D)
    (hm : ∀ n : ℕ, (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν) : μ = ν := by
  have hμset := integrableExpSet_id_eq_univ_of_ae_abs_le hμ
  have hνset := integrableExpSet_id_eq_univ_of_ae_abs_le hν
  have hμ0 : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by simp [hμset]
  have hν0 : (0 : ℝ) ∈ interior (integrableExpSet id ν) := by simp [hνset]
  have hp := hasFPowerSeriesAt_mgf hμ0
  have hq := hasFPowerSeriesAt_mgf hν0
  have hseries : (fun n : ℕ => ((∫ x : ℝ, x^n ∂μ) : ℝ) / n.factorial) =
      (fun n : ℕ => ((∫ x : ℝ, x^n ∂ν) : ℝ) / n.factorial) := by
    funext n
    rw [hm n]
  simp only [zero_mul, Real.exp_zero, mul_one, id_eq] at hp hq
  rw [hseries] at hp
  have hevent : mgf id μ =ᶠ[𝓝 (0 : ℝ)] mgf id ν := by
    filter_upwards [hp.eventually_hasSum, hq.eventually_hasSum] with x hx hy
    simpa only [zero_add] using hx.unique hy
  have hmgf : mgf id μ = mgf id ν :=
    (show AnalyticOnNhd ℝ (mgf id μ) Set.univ by
      simpa only [hμset, interior_univ] using (analyticOnNhd_mgf (X := id) (μ := μ))).eq_of_eventuallyEq
      (show AnalyticOnNhd ℝ (mgf id ν) Set.univ by
        simpa only [hνset, interior_univ] using (analyticOnNhd_mgf (X := id) (μ := ν))) hevent
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  exact eqOn_complexMGF_of_mgf hmgf (by simp [hμset])

end OrbitalBeta.Foundations
