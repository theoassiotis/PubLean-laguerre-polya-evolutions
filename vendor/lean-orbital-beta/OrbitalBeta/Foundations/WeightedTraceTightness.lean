module

public import OrbitalBeta.Foundations.DirichletPolynomialMoments

/-! Moment coercivity under explicit uniform tail tightness.
This concerns actual weighted traces and does not identify orbital bottom laws. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- A bounded fourth/second-moment ratio prevents the second moment from
escaping through a small-probability tail. -/
theorem secondMoment_le_of_fourthMoment_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {B R : ℝ} (hB : 0 < B) (hR : 0 ≤ R) (hLp : MemLp (fun x : ℝ => x) 4 μ)
    (hfour : (∫ x : ℝ, x^4 ∂μ) ≤ B*(∫ x : ℝ, x^2 ∂μ)^2)
    (htail : μ {x : ℝ | R < |x|} ≤ ENNReal.ofReal (1/(4*B))) :
    (∫ x : ℝ, x^2 ∂μ) ≤ 2*R^2 := by
  let s : ℝ := ∫ x : ℝ, x^2 ∂μ
  have hs : 0 ≤ s := integral_nonneg fun _ => sq_nonneg _
  by_cases hs0 : s = 0
  · change s ≤ _
    rw [hs0]
    positivity
  have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  let A : Set ℝ := {x | R < |x|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_id.norm)
  have hd : 0 < 4*B*s := by positivity
  have hpoint (x : ℝ) : x^2 ≤ R^2 + x^4/(4*B*s) + A.indicator (fun _ => B*s) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have hy : x^2-B*s ≤ x^4/(4*B*s) := by
        apply (le_div_iff₀ hd).mpr
        nlinarith [sq_nonneg (x^2-2*B*s)]
      nlinarith [sq_nonneg R]
    · rw [indicator_of_notMem hx, add_zero]
      have habs : |x| ≤ R := le_of_not_gt hx
      have hsq : x^2 ≤ R^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) hR).mpr habs
      have hz : 0 ≤ x^4/(4*B*s) := by positivity
      linarith
  have h2 := integrable_pow_of_memLp_four hLp (by norm_num : 2 ≤ 4)
  have h4 := integrable_pow_of_memLp_four hLp (by norm_num : 4 ≤ 4)
  have hm : Integrable (fun x : ℝ => R^2+x^4/(4*B*s)) μ :=
    (integrable_const (R^2)).add (h4.div_const (4*B*s))
  have hi : Integrable (A.indicator (fun _ : ℝ => B*s)) μ :=
    (integrable_const (B*s)).indicator hA
  have hmono := integral_mono h2 (hm.add hi) hpoint
  change (∫ x : ℝ, x^2 ∂μ) ≤
    ∫ x : ℝ, R^2+x^4/(4*B*s)+A.indicator (fun _ => B*s) x ∂μ at hmono
  rw [integral_add hm hi, integral_add (integrable_const (R^2)) (h4.div_const (4*B*s)),
    integral_const, probReal_univ, one_smul, integral_div,
    integral_indicator hA, setIntegral_const, smul_eq_mul] at hmono
  have hp : μ.real A ≤ 1/(4*B) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(4*B))] using h
  have hfpart : (∫ x : ℝ, x^4 ∂μ)/(4*B*s) ≤ s/4 := by
    apply (div_le_iff₀ hd).mpr
    change (∫ x : ℝ, x^4 ∂μ) ≤ B*s^2 at hfour
    nlinarith
  have htpart : μ.real A*(B*s) ≤ s/4 := by
    calc
      _ ≤ (1/(4*B))*(B*s) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = s/4 := by field_simp
  change s ≤ _ at hmono ⊢
  linarith

/-- Explicit uniform tail tightness plus a uniform fourth-moment ratio
bounds every raw second moment. -/
theorem uniform_secondMoment_bound_of_tight_fourth
    (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    {B : ℝ} (hB : 0 < B) (hLp : ∀ n, MemLp (fun x : ℝ => x) 4 (μ n))
    (hfour : ∀ n, (∫ x : ℝ, x^4 ∂μ n) ≤ B*(∫ x : ℝ, x^2 ∂μ n)^2)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
      ∀ n, μ n {x : ℝ | R < |x|} < ENNReal.ofReal ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (∫ x : ℝ, x^2 ∂μ n) ≤ C := by
  obtain ⟨R,hR⟩ := htight (1/(4*B)) (by positivity)
  refine ⟨2*(max R 0)^2, by positivity, fun n => ?_⟩
  apply secondMoment_le_of_fourthMoment_tail hB (le_max_right _ _) (hLp n) (hfour n)
  exact (measure_mono (fun x hx => lt_of_le_of_lt (le_max_left R 0) hx)).trans (hR n).le

theorem fourthMoment_le_of_centered_fourth {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {X : S → ℝ} {C : ℝ}
    (hC : 1 ≤ C) (hLp : MemLp X 4 μ)
    (hc : (∫ z, (X z-∫ z, X z ∂μ)^4 ∂μ) ≤ C*(variance X μ)^2) :
    (∫ z, (X z)^4 ∂μ) ≤ 8*C*(∫ z, (X z)^2 ∂μ)^2 := by
  let m := ∫ z, X z ∂μ
  have h4 := integrable_pow_of_memLp_four hLp (by norm_num : 4 ≤ 4)
  have hcent : Integrable (fun z => (X z-m)^4) μ :=
    integrable_pow_of_memLp_four (hLp.sub (memLp_const m)) (by norm_num : 4 ≤ 4)
  have hb : Integrable (fun z => 8*((X z-m)^4+m^4)) μ :=
    (hcent.add (integrable_const (m^4))).const_mul 8
  have he : ∀ z, (X z)^4 ≤ 8*((X z-m)^4+m^4) := by
    intro z
    simpa only [sub_add_cancel, show (2:ℝ)^(4-1)=8 by norm_num] using
      (show Even 4 from ⟨2, rfl⟩).add_pow_le (a := X z-m) (b := m)
  have hi := integral_mono h4 hb he
  change (∫ z, (X z)^4 ∂μ) ≤ ∫ z, 8*((X z-m)^4+m^4) ∂μ at hi
  rw [integral_const_mul, integral_add hcent (integrable_const (m^4)),
    integral_const, probReal_univ, one_smul] at hi
  have h2 : MemLp X 2 μ := hLp.mono_exponent (by norm_num)
  have hv : variance X μ = (∫ z, (X z)^2 ∂μ)-m^2 := variance_eq_sub h2
  have hv0 := variance_nonneg X μ
  have hcs : C*(variance X μ)^2+m^4 ≤ C*((variance X μ)+m^2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg (m^2)),
      mul_nonneg (mul_nonneg (le_trans zero_le_one hC) hv0) (sq_nonneg m)]
  change (∫ z, (X z-m)^4 ∂μ) ≤ C*(variance X μ)^2 at hc
  have hh : (variance X μ)+m^2 = ∫ z, (X z)^2 ∂μ := by linarith
  rw [hh] at hcs
  linarith

lemma memLp_four_weightedTrace {N : ℕ} (hN : 0 < N) (t : PositiveTheta)
    (x : Fin N → ℝ) : MemLp (weightedTrace x) 4 (dirichletWeights N t) :=
  (memLp_four_iff_integrable_pow_four (measurable_weightedTrace x).aestronglyMeasurable).mpr
    (integrable_weightedTrace_pow_dirichletWeights hN t x 4)

theorem integral_weightedTrace_centered_pow_four_le {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (x : Fin N → ℝ) :
    (∫ w, (weightedTrace x w-∫ w, weightedTrace x w ∂dirichletWeights N t)^4
      ∂dirichletWeights N t) ≤
      (3+6/t.val)*(variance (weightedTrace x) (dirichletWeights N t))^2 := by
  let m := (∑ j, x j)/(N:ℝ)
  let y : Fin N → ℝ := fun j => x j-m
  have hN0 : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hy : ∑ j, y j = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, m]
    field_simp
    ring
  have he : weightedTrace y =ᵐ[dirichletWeights N t] fun w => weightedTrace x w-m := by
    filter_upwards [dirichletWeights_ae_sum hN t] with w hw
    dsimp [weightedTrace, y]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hw, one_mul]
  have hi : (∫ w, (weightedTrace y w)^4 ∂dirichletWeights N t) =
      ∫ w, (weightedTrace x w-m)^4 ∂dirichletWeights N t :=
    integral_congr_ae (he.fun_comp fun z => z^4)
  have hv : variance (weightedTrace y) (dirichletWeights N t) =
      variance (weightedTrace x) (dirichletWeights N t) := by
    rw [variance_congr he,
      variance_sub_const (measurable_weightedTrace x).aestronglyMeasurable m]
  rw [integral_weightedTrace hN t x]
  change (∫ w, (weightedTrace x w-m)^4 ∂dirichletWeights N t) ≤ _
  rw [← hi, ← hv]
  exact integral_weightedTrace_pow_four_le_variance_sq hN t y hy

theorem integral_weightedTrace_pow_four_le_second_sq {N : ℕ} (hN : 0 < N)
    (t : PositiveTheta) (x : Fin N → ℝ) :
    (∫ w, (weightedTrace x w)^4 ∂dirichletWeights N t) ≤
      (8*(3+6/t.val))*(∫ w, (weightedTrace x w)^2 ∂dirichletWeights N t)^2 := by
  have ht : 0 < t.val := t.property
  exact fourthMoment_le_of_centered_fourth (by have h := div_pos (by norm_num : (0:ℝ)<6) ht; linarith)
    (memLp_four_weightedTrace hN t x) (integral_weightedTrace_centered_pow_four_le hN t x)

theorem uniform_weightedTrace_secondMoment_bound (a : Draft.Array) (t : PositiveTheta)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ n,
      ((dirichletWeights (n+1) t).map (weightedTrace (a n).val))
        {x : ℝ | R < |x|} < ENNReal.ofReal ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (∫ w, (weightedTrace (a n).val w)^2 ∂dirichletWeights (n+1) t) ≤ C := by
  let μ : ℕ → Measure ℝ := fun n =>
    (dirichletWeights (n+1) t).map (weightedTrace (a n).val)
  have hLp (n : ℕ) : MemLp (fun x : ℝ => x) 4 (μ n) := by
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (measurable_weightedTrace (a n).val).aemeasurable).mpr
        (memLp_four_weightedTrace (Nat.succ_pos n) t (a n).val)
  have hmoment (n k : ℕ) : (∫ x : ℝ, x^k ∂μ n) =
      ∫ w, (weightedTrace (a n).val w)^k ∂dirichletWeights (n+1) t :=
    integral_map (measurable_weightedTrace (a n).val).aemeasurable
      (measurable_id.pow_const k).aestronglyMeasurable
  have ht : 0 < t.val := t.property
  have hfour (n : ℕ) : (∫ x : ℝ, x^4 ∂μ n) ≤
      (8*(3+6/t.val))*(∫ x : ℝ, x^2 ∂μ n)^2 := by
    rw [hmoment n 4, hmoment n 2]
    exact integral_weightedTrace_pow_four_le_second_sq (Nat.succ_pos n) t (a n).val
  obtain ⟨C,hC,hbound⟩ := uniform_secondMoment_bound_of_tight_fourth μ
    (show 0 < 8*(3+6/t.val) by positivity) hLp hfour htight
  exact ⟨C,hC,fun n => by simpa only [hmoment] using hbound n⟩

/-- Actual trace second moments control both normalized raw row statistics. -/
theorem rowStatistics_le_weightedTrace_secondMoment (a : Draft.Array) (t : PositiveTheta)
    (n : ℕ) :
    (gamma1At a n)^2 ≤
      (∫ w, (weightedTrace (a n).val w)^2 ∂dirichletWeights (n+1) t) ∧
    deltaAt a n ≤ (t.val+1)*
      (∫ w, (weightedTrace (a n).val w)^2 ∂dirichletWeights (n+1) t) := by
  let N : ℝ := (n+1:ℕ)
  let S : ℝ := ∑ j, (a n).val j
  let Q : ℝ := ∑ j, ((a n).val j)^2
  let s : ℝ := ∫ w, (weightedTrace (a n).val w)^2 ∂dirichletWeights (n+1) t
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have ht : 0 < t.val := t.property
  have hs : 0 ≤ s := integral_nonneg fun _ => sq_nonneg _
  have hv := variance_nonneg (weightedTrace (a n).val) (dirichletWeights (n+1) t)
  rw [variance_eq_sub (memLp_two_weightedTrace (Nat.succ_pos n) t (a n).val)] at hv
  change 0 ≤ s-(∫ w, weightedTrace (a n).val w ∂dirichletWeights (n+1) t)^2 at hv
  rw [integral_weightedTrace (Nat.succ_pos n) t (a n).val] at hv
  have hsf : s = (t.val*S^2+Q)/(N*(N*t.val+1)) :=
    integral_weightedTrace_sq (Nat.succ_pos n) t (a n).val
  have hden : 0 < N*(N*t.val+1) := by positivity
  have hmul : s*(N*(N*t.val+1)) = t.val*S^2+Q :=
    (eq_div_iff hden.ne').mp hsf
  have hq : Q ≤ (t.val+1)*s*N^2 := by
    have hsn := mul_nonneg hs (sub_nonneg.mpr hN1)
    have hsnn := mul_nonneg (mul_nonneg hs hN.le) (sub_nonneg.mpr hN1)
    nlinarith [mul_nonneg ht.le (sq_nonneg S)]
  constructor
  · change (S/N)^2 ≤ s
    linarith
  · simp only [deltaAt, div_pow, ← Finset.sum_div]
    change Q/N^2 ≤ (t.val+1)*s
    exact (div_le_iff₀ (sq_pos_of_pos hN)).mpr hq

theorem uniform_rowStatistics_bound_of_weightedTrace_tight (a : Draft.Array)
    (t : PositiveTheta)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ n,
      ((dirichletWeights (n+1) t).map (weightedTrace (a n).val))
        {x : ℝ | R < |x|} < ENNReal.ofReal ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |gamma1At a n| ≤ C ∧ deltaAt a n ≤ C^2 := by
  obtain ⟨K,hK,hbound⟩ := uniform_weightedTrace_secondMoment_bound a t htight
  let C := Real.sqrt ((t.val+1)*K)
  have ht : 0 < t.val := t.property
  have hk : 0 ≤ (t.val+1)*K := by positivity
  have hc : C^2 = (t.val+1)*K := Real.sq_sqrt hk
  refine ⟨C, Real.sqrt_nonneg _, fun n => ?_⟩
  obtain ⟨hg,hd⟩ := rowStatistics_le_weightedTrace_secondMoment a t n
  have hg' : (gamma1At a n)^2 ≤ C^2 := by
    have h := hbound n
    nlinarith [mul_nonneg ht.le hK]
  constructor
  · exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by simpa only [sq_abs] using hg')
  · rw [hc]
    exact hd.trans (mul_le_mul_of_nonneg_left (hbound n) (by positivity))

end OrbitalBeta.Foundations
