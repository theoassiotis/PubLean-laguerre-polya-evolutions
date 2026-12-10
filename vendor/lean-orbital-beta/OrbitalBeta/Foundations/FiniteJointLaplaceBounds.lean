module

public import OrbitalBeta.Foundations.FiniteDiagonalLaw
public import OrbitalBeta.Foundations.WeightedTraceExponential
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Topology.Order.Compact

/-! Bounds for the actual joint finite orbital diagonal Laplace transform.
Only scalar marginal laws and finite Jensen are used: no joint exchangeability,
independence, Bessel representation or transform convergence is asserted. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- The joint Laplace integrand of the first K actual finite-prefix diagonals. -/
def finiteJointDiagonalIntegrand {n K : ℕ} (hK : K ≤ n+1) (z : Fin K → ℂ)
    (p : OrbitalPrefix (n+1)) : ℂ :=
  Complex.exp (∑ i, z i * (prefixDiagonal n (Fin.castLE hK i) p:ℂ))

/-- The actual joint Laplace transform; K is a number of coordinates, not a row index. -/
def finiteJointDiagonalLaplace (t : PositiveTheta) (n K : ℕ) (b : Row (n+1))
    (hK : K ≤ n+1) (z : Fin K → ℂ) : ℂ :=
  ∫ p, finiteJointDiagonalIntegrand hK z p ∂orbitalBetaPrefix (.finite t) n b

lemma continuous_finiteJointDiagonalIntegrand {n K : ℕ} (hK : K ≤ n+1)
    (z : Fin K → ℂ) : Continuous (finiteJointDiagonalIntegrand hK z) := by
  apply Complex.continuous_exp.comp
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_prefixDiagonal n (Fin.castLE hK i)))

/-- Equal-weight Jensen, with the card factor displayed explicitly. -/
lemma exp_sum_le_average_exp_card_mul {K : ℕ} (hK : 0 < K) (u : Fin K → ℝ) :
    Real.exp (∑ i, u i) ≤ (K:ℝ)⁻¹ * ∑ i, Real.exp ((K:ℝ)*u i) := by
  have hKR : 0 < (K:ℝ) := by exact_mod_cast hK
  have hw : (∑ _ : Fin K, (K:ℝ)⁻¹) = 1 := by simp [hKR.ne']
  have h := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun _ : Fin K => (K:ℝ)⁻¹) (p := fun i => (K:ℝ)*u i)
    (fun _ _ => inv_nonneg.mpr hKR.le) hw (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul, inv_mul_cancel_left₀ hKR.ne', ← Finset.mul_sum] using h

lemma norm_exp_sum_mul_real_le_average {K : ℕ} (hK : 0 < K)
    (z : Fin K → ℂ) (d : Fin K → ℝ) {r : ℝ} (hz : ∀ i, |(z i).re| ≤ r) :
    ‖Complex.exp (∑ i, z i*(d i:ℂ))‖ ≤
      (K:ℝ)⁻¹ * ∑ i, Real.exp (((K:ℝ)*r)*|d i|) := by
  rw [Complex.norm_exp, Complex.re_sum]
  calc
    Real.exp (∑ i, (z i*(d i:ℂ)).re) ≤ Real.exp (∑ i, r*|d i|) := by
      apply Real.exp_le_exp.mpr
      apply Finset.sum_le_sum
      intro i _
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _))
    _ ≤ (K:ℝ)⁻¹ * ∑ i, Real.exp ((K:ℝ)*(r*|d i|)) :=
      exp_sum_le_average_exp_card_mul hK _
    _ = _ := by simp only [mul_assoc]

lemma integrable_exp_abs_prefixDiagonal (t : PositiveTheta) (n : ℕ) (b : Row (n+1))
    (i : Fin (n+1)) (s : ℝ) :
    Integrable (fun p => Real.exp (s*|prefixDiagonal n i p|))
      (orbitalBetaPrefix (.finite t) n b) := by
  have hi := integrable_exp_abs_map_weightedTrace (Nat.succ_pos n) t b.val s
  rw [← map_prefixDiagonal_orbitalBetaPrefix t n b i] at hi
  exact (integrable_map_measure (by fun_prop)
    (measurable_prefixDiagonal n i).aemeasurable).mp hi

lemma integral_exp_abs_prefixDiagonal (t : PositiveTheta) (n : ℕ) (b : Row (n+1))
    (i : Fin (n+1)) (s : ℝ) :
    (∫ p, Real.exp (s*|prefixDiagonal n i p|) ∂orbitalBetaPrefix (.finite t) n b) =
      ∫ w, Real.exp (s*|weightedTrace b.val w|) ∂dirichletWeights (n+1) t := by
  have h := congrArg (fun μ : Measure ℝ => ∫ x, Real.exp (s*|x|) ∂μ)
    (map_prefixDiagonal_orbitalBetaPrefix t n b i)
  rw [integral_map (measurable_prefixDiagonal n i).aemeasurable (by fun_prop),
    integral_map (measurable_weightedTrace b.val).aemeasurable (by fun_prop)] at h
  exact h

/-- Fixed finite top rows give an integrable joint transform at every complex point. -/
theorem integrable_finiteJointDiagonalIntegrand (t : PositiveTheta) (n K : ℕ)
    (b : Row (n+1)) (hK : K ≤ n+1) (z : Fin K → ℂ) :
    Integrable (finiteJointDiagonalIntegrand hK z) (orbitalBetaPrefix (.finite t) n b) := by
  by_cases hK0 : K = 0
  · subst K
    unfold finiteJointDiagonalIntegrand
    simpa only [Fin.sum_univ_zero, Complex.exp_zero] using
      (integrable_const (1:ℂ) : Integrable (fun _ : OrbitalPrefix (n+1) => (1:ℂ))
        (orbitalBetaPrefix (.finite t) n b))
  · have hKp : 0 < K := Nat.pos_of_ne_zero hK0
    let r : ℝ := ∑ i, |(z i).re|
    have hzr (i : Fin K) : |(z i).re| ≤ r :=
      Finset.single_le_sum (fun j _ => abs_nonneg ((z j).re)) (Finset.mem_univ i)
    have hg : Integrable (fun p => (K:ℝ)⁻¹ *
        ∑ i : Fin K, Real.exp (((K:ℝ)*r)*|prefixDiagonal n (Fin.castLE hK i) p|))
        (orbitalBetaPrefix (.finite t) n b) :=
      (integrable_finsetSum Finset.univ (fun i _ =>
        integrable_exp_abs_prefixDiagonal t n b (Fin.castLE hK i) ((K:ℝ)*r))).const_mul _
    exact hg.mono' (continuous_finiteJointDiagonalIntegrand hK z).aestronglyMeasurable
      (ae_of_all _ fun p => norm_exp_sum_mul_real_le_average hKp z
        (fun i => prefixDiagonal n (Fin.castLE hK i) p) hzr)

/-- The joint transform norm is bounded by ONE scalar exponential moment at
radius K*r. Finite Jensen and equality of scalar marginals supply the bound. -/
theorem norm_finiteJointDiagonalLaplace_le_trace_exp_abs (t : PositiveTheta)
    (n K : ℕ) (b : Row (n+1)) (hK : K ≤ n+1) (hKp : 0 < K)
    {r : ℝ} (z : Fin K → ℂ) (hz : ∀ i, |(z i).re| ≤ r) :
    ‖finiteJointDiagonalLaplace t n K b hK z‖ ≤
      ∫ w, Real.exp (((K:ℝ)*r)*|weightedTrace b.val w|) ∂dirichletWeights (n+1) t := by
  have hg : Integrable (fun p => (K:ℝ)⁻¹ *
      ∑ i : Fin K, Real.exp (((K:ℝ)*r)*|prefixDiagonal n (Fin.castLE hK i) p|))
      (orbitalBetaPrefix (.finite t) n b) :=
    (integrable_finsetSum Finset.univ (fun i _ =>
      integrable_exp_abs_prefixDiagonal t n b (Fin.castLE hK i) ((K:ℝ)*r))).const_mul _
  have h := norm_integral_le_of_norm_le hg
    (ae_of_all _ fun p => norm_exp_sum_mul_real_le_average hKp z
      (fun i => prefixDiagonal n (Fin.castLE hK i) p) hz)
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ =>
    integrable_exp_abs_prefixDiagonal t n b (Fin.castLE hK i) ((K:ℝ)*r))] at h
  have heq (i : Fin K) := integral_exp_abs_prefixDiagonal t n b (Fin.castLE hK i) ((K:ℝ)*r)
  simp_rw [heq] at h
  have hKRne : (K:ℝ) ≠ 0 := by exact_mod_cast hKp.ne'
  unfold finiteJointDiagonalLaplace finiteJointDiagonalIntegrand
  simpa only [Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hKRne] using h

/-- Uniform joint transform bound on every closed product strip strictly inside
K*abs(real part)*max-alpha < theta, for all valid finite source levels. -/
theorem uniform_finiteJointDiagonalLaplace_bound_of_ovLimit (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) (K : ℕ) {r : ℝ} (hr : 0 < r)
    (hstrip : ((K:ℝ)*r)*max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hK : K ≤ n+1) (z : Fin K → ℂ),
      (∀ i, |(z i).re| ≤ r) → ‖finiteJointDiagonalLaplace t n K (a n) hK z‖ ≤ C := by
  by_cases hK0 : K = 0
  · subst K
    refine ⟨1, zero_lt_one, ?_⟩
    intro n hK z _
    simp only [finiteJointDiagonalLaplace, finiteJointDiagonalIntegrand, Fin.sum_univ_zero,
      Complex.exp_zero, integral_const, probReal_univ, one_smul, norm_one, le_refl]
  · have hKp : 0 < K := Nat.pos_of_ne_zero hK0
    have hR : 0 < (K:ℝ)*r := mul_pos (by exact_mod_cast hKp) hr
    obtain ⟨C,hC⟩ := uniform_exp_abs_weightedTrace_of_ovLimit t hω hR hstrip
    refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, ?_⟩
    intro n hK z hz
    exact (norm_finiteJointDiagonalLaplace_le_trace_exp_abs t n K (a n) hK hKp z hz).trans
      ((hC n).trans (le_max_right _ _))

/-- The source product strip, stated without division to include zero-alpha endpoints. -/
def finiteJointLaplaceStrip (t : PositiveTheta) (ω : Omega) (K : ℕ) : Set (Fin K → ℂ) :=
  {z | ∀ i, ((K:ℝ)*|(z i).re|)*max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val}

/-- The actual joint transforms are uniformly bounded on every compact subset
of the full source product strip. No convergence or analytic representation
hypothesis is present. -/
theorem uniform_finiteJointDiagonalLaplace_bound_on_compact (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) (K : ℕ)
    (E : Set (Fin K → ℂ)) (hE : IsCompact E) (hstrip : E ⊆ finiteJointLaplaceStrip t ω K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hK : K ≤ n+1) (z : Fin K → ℂ),
      z ∈ E → ‖finiteJointDiagonalLaplace t n K (a n) hK z‖ ≤ C := by
  by_cases hne : E.Nonempty
  swap
  · refine ⟨1, zero_lt_one, ?_⟩
    intro n hK z hz
    exact (hne ⟨z,hz⟩).elim
  by_cases hK0 : K = 0
  · subst K
    have hs : (((0:ℕ):ℝ)*1)*max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val := by
      simpa only [Nat.cast_zero, zero_mul] using t.property
    obtain ⟨C,hC,hb⟩ := uniform_finiteJointDiagonalLaplace_bound_of_ovLimit t hω 0 zero_lt_one hs
    exact ⟨C,hC,fun n hK z _ => hb n hK z (fun i => Fin.elim0 i)⟩
  have hKp : 0 < K := Nat.pos_of_ne_zero hK0
  let S : Set ℝ := ⋃ i : Fin K, (fun z : Fin K → ℂ => |(z i).re|) '' E
  have hS : IsCompact S := isCompact_iUnion fun i =>
    hE.image ((Complex.continuous_re.comp (continuous_apply i)).abs)
  obtain ⟨z₀,hz₀⟩ := hne
  let i₀ : Fin K := ⟨0,hKp⟩
  have hSne : S.Nonempty := ⟨|(z₀ i₀).re|,
    Set.mem_iUnion.mpr ⟨i₀,Set.mem_image_of_mem _ hz₀⟩⟩
  obtain ⟨r,hrS,hrmax⟩ := hS.exists_isMaxOn hSne continuous_id.continuousOn
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hrS
  obtain ⟨z,hz,hzr⟩ := hi
  have hr0 : 0 ≤ r := hzr ▸ abs_nonneg (z i).re
  have hrstrip : ((K:ℝ)*r)*max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val := by
    rw [← hzr]
    exact hstrip hz i
  let c : ℝ := (K:ℝ)*max (ω.alphaPlus 0) (ω.alphaMinus 0)
  have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _)
    (le_max_of_le_left (ω.plus_nonneg 0))
  have hrc : r*c < t.val := by
    convert hrstrip using 1
    dsimp [c]
    ring
  have hexR : ∃ R : ℝ, 0 < R ∧ r < R ∧ R*c < t.val := by
    by_cases hc : c = 0
    · exact ⟨r+1,by linarith,by linarith,by simpa only [hc,mul_zero] using t.property⟩
    · have hcp : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
      obtain ⟨R,hrR,hRt⟩ := exists_between ((lt_div_iff₀ hcp).mpr hrc)
      exact ⟨R,hr0.trans_lt hrR,hrR,(lt_div_iff₀ hcp).mp hRt⟩
  obtain ⟨R,hR,hrR,hRc⟩ := hexR
  have hRs : ((K:ℝ)*R)*max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val := by
    convert hRc using 1
    dsimp [c]
    ring
  obtain ⟨C,hC,hb⟩ := uniform_finiteJointDiagonalLaplace_bound_of_ovLimit t hω K hR hRs
  refine ⟨C,hC,fun n hK z hz => hb n hK z ?_⟩
  intro i
  exact (hrmax (Set.mem_iUnion.mpr ⟨i,Set.mem_image_of_mem _ hz⟩)).trans hrR.le

end OrbitalBeta.Foundations
