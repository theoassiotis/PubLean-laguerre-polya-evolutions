module

public import OrbitalBeta.Foundations.RandomRowTightness
public import OrbitalBeta.Foundations.DiagonalLaplace
public import OrbitalBeta.Foundations.InitialSegmentLaw
public import OrbitalBeta.Foundations.FiniteDiagonalLaw
public import OrbitalBeta.Foundations.CoherentCorrespondence
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Positive scalar exponential moments of an actual Dirichlet trace mixture
force positive exponential sup-norm moments of its fixed-rank row measure.
Coherence and an actual iid diagonal law supply the scalar input. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace OrbitalBeta.Foundations
open Draft

lemma dirichletTraceRowScale_pos (t : PositiveTheta) (n : ℕ) :
    0 < dirichletTraceRowScale t n := by
  unfold dirichletTraceRowScale
  apply Real.sqrt_pos.2
  have ht := t.property
  positivity

lemma dirichletTraceTailMass_toReal_pos (t : PositiveTheta) :
    0 < (dirichletTraceTailMass t).toReal := by
  unfold dirichletTraceTailMass
  rw [ENNReal.toReal_ofReal (by have ht := t.property; positivity)]
  have ht := t.property
  positivity

/-- The scalar tail coercivity gives a pointwise exponential bound. The
harmless constant one covers the zero row. -/
theorem exp_row_norm_le_trace_integral (t : PositiveTheta) (n : ℕ)
    (b : Row (n+1)) {r : ℝ} (hr : 0 < r)
    (hi : Integrable (fun x : ℝ => Real.exp (r * |x|)) (dirichletTraceKernel t n b)) :
    Real.exp ((r / (2 * dirichletTraceRowScale t n)) * ‖b.val‖) ≤
      1 + (dirichletTraceTailMass t).toReal⁻¹ *
        ∫ x, Real.exp (r * |x|) ∂dirichletTraceKernel t n b := by
  have hC := dirichletTraceRowScale_pos t n
  have hp := dirichletTraceTailMass_toReal_pos t
  have hI : 0 ≤ ∫ x, Real.exp (r * |x|) ∂dirichletTraceKernel t n b :=
    integral_nonneg (fun _ => (Real.exp_pos _).le)
  by_cases hb : ‖b.val‖ = 0
  · rw [hb, mul_zero, Real.exp_zero]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hp.le) hI)
  have hbpos : 0 < ‖b.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb)
  let R := ‖b.val‖ / (2 * dirichletTraceRowScale t n)
  have hR : 0 ≤ R := div_nonneg (norm_nonneg _) (by positivity)
  have hCR : dirichletTraceRowScale t n * R = ‖b.val‖ / 2 := by
    dsimp [R]
    field_simp
  have hout : ∃ i, dirichletTraceRowScale t n * R < |b.val i| := by
    by_contra hn
    have hn' : ∀ i, ‖b.val i‖ ≤ dirichletTraceRowScale t n * R := by
      simpa only [not_exists, not_lt, Real.norm_eq_abs] using hn
    have hx := (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hR)).2 hn'
    rw [hCR] at hx
    linarith
  have htail := dirichletTrace_tail_mass_le t n b hR hout
  have htailReal : (dirichletTraceTailMass t).toReal ≤
      (dirichletTraceKernel t n b).real {x : ℝ | R < |x|} :=
    ENNReal.toReal_mono (by finiteness) htail
  have hsub : {x : ℝ | R < |x|} ⊆
      {x : ℝ | Real.exp (r * R) ≤ Real.exp (r * |x|)} := by
    intro x hx
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le hr.le)
  have hmass := htailReal.trans (measureReal_mono hsub)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => (Real.exp_pos (r * |x|)).le)) hi (Real.exp (r * R))
  have hle : Real.exp (r * R) * (dirichletTraceTailMass t).toReal ≤
      ∫ x, Real.exp (r * |x|) ∂dirichletTraceKernel t n b :=
    (mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le).trans hmark
  have he : r * R = (r / (2 * dirichletTraceRowScale t n)) * ‖b.val‖ := by
    dsimp [R]
    ring
  rw [he] at hle
  have hfinal : Real.exp ((r / (2 * dirichletTraceRowScale t n)) * ‖b.val‖) ≤
      (dirichletTraceTailMass t).toReal⁻¹ *
        ∫ x, Real.exp (r * |x|) ∂dirichletTraceKernel t n b := by
    apply (le_div_iff₀ hp).2 at hle
    simpa only [div_eq_mul_inv, mul_comm] using hle
  linarith

/-- Arbitrary finite row mixtures inherit an exponential sup-norm moment
from a positive exponential moment of their scalar Dirichlet trace. -/
theorem integrable_exp_row_norm_of_trace_mixture (t : PositiveTheta) (n : ℕ)
    (μ : Measure (Row (n+1))) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    (hi : Integrable (fun x : ℝ => Real.exp (r * |x|))
      (dirichletTraceKernel t n ∘ₘ μ)) :
    Integrable (fun b => Real.exp ((r / (2 * dirichletTraceRowScale t n)) * ‖b.val‖)) μ := by
  have hcond := Measure.ae_integrable_of_integrable_comp hi
  have hI := Measure.integrable_integral_norm_of_integrable_comp hi
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hI
  apply ((integrable_const (1 : ℝ)).add
    (hI.const_mul (dirichletTraceTailMass t).toReal⁻¹)).mono'
  · exact (by fun_prop : Continuous
      (fun b : Row (n+1) => Real.exp ((r / (2 * dirichletTraceRowScale t n)) * ‖b.val‖))).aestronglyMeasurable
  · filter_upwards [hcond] with b hb
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_row_norm_le_trace_integral t n b hr hb

/-- Mixing the actual Dirichlet trace by any coherent row marginal gives
exactly its actual first diagonal law. No extremality or iid premise is used. -/
theorem coherent_dirichletTrace_mixture_eq_first_diagonal (t : PositiveTheta)
    (M : Draft.Law) (hM : Coherent (OrbitalBeta.dixonAnderson (.finite t)) M) (n : ℕ) :
    dirichletTraceKernel t n ∘ₘ (lawRowMarginals M n : Measure (Row (n+1))) =
      Measure.map (fun a : Draft.Array => diagonal a 0) (M : Measure Draft.Array) := by
  have hprefix : orbitalBetaPrefix (.finite t) n ∘ₘ
      (lawRowMarginals M n : Measure (Row (n+1))) =
      Measure.map (arrayPrefix n) (M : Measure Draft.Array) :=
    (coherent_prefix_marginal (OrbitalBeta.dixonAnderson (.finite t)) M hM n).symm
  rw [← orbitalBetaPrefix_map_prefixDiagonal t n (0 : Fin (n+1)),
    ← Measure.map_comp _ _ (measurable_prefixDiagonal n 0), hprefix,
    Measure.map_map (measurable_prefixDiagonal n 0) (measurable_arrayPrefix n)]
  congr 1
  funext a
  exact prefixDiagonal_arrayPrefix n 0 a

/-- Coherent rows have exponential sup-norm moments whenever the first
actual diagonal has a positive exponential absolute moment. -/
theorem coherent_integrable_exp_row_norm_of_first_diagonal (t : PositiveTheta)
    (M : Draft.Law) (hM : Coherent (OrbitalBeta.dixonAnderson (.finite t)) M)
    {r : ℝ} (hr : 0 < r)
    (hi : Integrable (fun x : ℝ => Real.exp (r * |x|))
      (Measure.map (fun a : Draft.Array => diagonal a 0) (M : Measure Draft.Array))) (n : ℕ) :
    Integrable (fun b : Row (n+1) =>
      Real.exp ((r / (2 * dirichletTraceRowScale t n)) * ‖b.val‖))
      (lawRowMarginals M n : Measure (Row (n+1))) := by
  apply integrable_exp_row_norm_of_trace_mixture t n _ hr
  rwa [coherent_dirichletTrace_mixture_eq_first_diagonal t M hM n]

/-- A coherent law with the actual iid diagonal law has a positive
exponential sup-norm moment at every fixed row length n+1. -/
theorem exists_integrable_exp_row_norm_of_iid_diagonalLaw (t : PositiveTheta)
    (M : Draft.Law) (hM : Coherent (OrbitalBeta.dixonAnderson (.finite t)) M)
    (ω : Omega) (hd : diagonalLaw M = iidDiagonalLaw t ω) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ Integrable (fun b : Row (n+1) => Real.exp (s * ‖b.val‖))
      (lawRowMarginals M n : Measure (Row (n+1))) := by
  obtain ⟨r, hr, hstrip⟩ := exists_pos_mul_lt t.property
    (max (ω.alphaPlus 0) (ω.alphaMinus 0))
  have hi := integrable_exp_abs_finiteDiagonalLaw_of_partialSeries t ω hr (by simpa only [mul_comm] using hstrip)
  have hm := map_diagonal_eq_finiteDiagonalLaw_of_diagonalLaw_eq t ω M hd 0
  rw [← hm] at hi
  refine ⟨r / (2 * dirichletTraceRowScale t n), div_pos hr (by
    have hC := dirichletTraceRowScale_pos t n
    positivity), ?_⟩
  exact coherent_integrable_exp_row_norm_of_first_diagonal t M hM hr hi n

end OrbitalBeta.Foundations
