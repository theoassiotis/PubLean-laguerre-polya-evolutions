module

public import OrbitalBeta.Foundations.FiniteDiagonalLaw
public import OrbitalBeta.Foundations.TraceMoments
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact second moments of distinct diagonals of actual finite orbital prefixes. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal
namespace OrbitalBeta.Foundations
open Draft

def finiteTraceSecondMoment (t : PositiveTheta) {N : ℕ} (b : Row N) : ℝ :=
  (t.val*(rowSum b)^2+∑ i, (b.val i)^2)/((N : ℝ)*((N : ℝ)*t.val+1))

lemma integral_weightedTrace_sq_eq (t : PositiveTheta) {N : ℕ} (hN : 0 < N) (b : Row N) :
    (∫ w, (weightedTrace b.val w)^2 ∂dirichletWeights N t) = finiteTraceSecondMoment t b :=
  integral_weightedTrace_sq hN t b.val

lemma memLp_two_prefixDiagonal (t : PositiveTheta) (n : ℕ) (b : Row (n+1)) (i : Fin (n+1)) :
    MemLp (prefixDiagonal n i) 2 (orbitalBetaPrefix (.finite t) n b) := by
  have hmap : MemLp (id : ℝ → ℝ) 2
      ((orbitalBetaPrefix (.finite t) n b).map (prefixDiagonal n i)) := by
    rw [map_prefixDiagonal_orbitalBetaPrefix]
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (measurable_weightedTrace b.val).aemeasurable).mpr
      (memLp_two_weightedTrace (Nat.succ_pos n) t b.val)
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_prefixDiagonal n i).aemeasurable).mp hmap

lemma integral_prefixDiagonal (t : PositiveTheta) (n : ℕ) (b : Row (n+1)) (i : Fin (n+1)) :
    (∫ p, prefixDiagonal n i p ∂orbitalBetaPrefix (.finite t) n b) = rowSum b/(n+1 : ℕ) := by
  have h := congrArg (fun μ : Measure ℝ => ∫ x, x ∂μ)
    (map_prefixDiagonal_orbitalBetaPrefix t n b i)
  change (∫ x, id x ∂(orbitalBetaPrefix (.finite t) n b).map (prefixDiagonal n i)) =
    ∫ x, id x ∂(dirichletWeights (n+1) t).map (weightedTrace b.val) at h
  rw [integral_map (measurable_prefixDiagonal n i).aemeasurable measurable_id.aestronglyMeasurable,
    integral_map (measurable_weightedTrace b.val).aemeasurable measurable_id.aestronglyMeasurable] at h
  exact h.trans (integral_weightedTrace (Nat.succ_pos n) t b.val)

lemma integral_prefixDiagonal_sq (t : PositiveTheta) (n : ℕ) (b : Row (n+1)) (i : Fin (n+1)) :
    (∫ p, (prefixDiagonal n i p)^2 ∂orbitalBetaPrefix (.finite t) n b) =
      finiteTraceSecondMoment t b := by
  have h := congrArg (fun μ : Measure ℝ => ∫ x, x^2 ∂μ)
    (map_prefixDiagonal_orbitalBetaPrefix t n b i)
  rw [integral_map (measurable_prefixDiagonal n i).aemeasurable (by fun_prop),
    integral_map (measurable_weightedTrace b.val).aemeasurable (by fun_prop)] at h
  exact h.trans (integral_weightedTrace_sq_eq t (Nat.succ_pos n) b)

lemma integrable_prefixDiagonal_mul (t : PositiveTheta) (n : ℕ) (b : Row (n+1))
    (i j : Fin (n+1)) : Integrable (fun p => prefixDiagonal n i p*prefixDiagonal n j p)
      (orbitalBetaPrefix (.finite t) n b) := by
  exact (memLp_two_prefixDiagonal t n b i).integrable_mul (memLp_two_prefixDiagonal t n b j)

lemma sum_prefixDiagonal : ∀ (n : ℕ) (p : OrbitalPrefix (n+1)),
    (∑ i, prefixDiagonal n i p) = rowSum p.2 := by
  intro n
  induction n with
  | zero => intro p; simp [prefixDiagonal, rowSum]
  | succ n ih =>
    intro p
    rw [Fin.sum_univ_castSucc]
    simp only [prefixDiagonal_castSucc, prefixDiagonal_last, ih]
    ring

lemma integral_orbitalBetaPrefix_succ (t : PositiveTheta) (n : ℕ) (b : Row (n+2))
    (f : OrbitalPrefix (n+2) → ℝ) (hf : Measurable f)
    (hi : Integrable f (orbitalBetaPrefix (.finite t) (n+1) b)) :
    (∫ p, f p ∂orbitalBetaPrefix (.finite t) (n+1) b) =
      ∫ a, ∫ p, f (p,b) ∂orbitalBetaPrefix (.finite t) n a
        ∂OrbitalBeta.dixonAnderson (.finite t) n b := by
  change (∫ p, f p ∂finiteOrbital (OrbitalBeta.dixonAnderson (.finite t)) (n+1) b) = _
  rw [finiteOrbital_succ_apply]
  have him : Integrable (fun p => f (p,b))
      ((finiteOrbital (OrbitalBeta.dixonAnderson (.finite t)) n ∘ₖ
        OrbitalBeta.dixonAnderson (.finite t) n) b) := by
    rw [orbitalBetaPrefix, finiteOrbital_succ_apply] at hi
    exact (integrable_map_measure hf.aestronglyMeasurable
      (measurable_id.prodMk measurable_const).aemeasurable).mp hi
  rw [integral_map (φ := fun p : OrbitalPrefix (n+1) => (p,b))
    (f := f) (measurable_id.prodMk measurable_const).aemeasurable hf.aestronglyMeasurable,
    Kernel.integral_comp him]
  rfl

lemma memLp_two_rowSum_dixonAnderson (t : PositiveTheta) (n : ℕ) (b : Row (n+2)) :
    MemLp rowSum 2 (OrbitalBeta.dixonAnderson (.finite t) n b) := by
  convert (memLp_const (rowSum b)).sub (memLp_two_lostTrace t n b) using 1
  funext a
  simp only [Pi.sub_apply, sub_sub_cancel]

lemma integral_rowSum_dixonAnderson (t : PositiveTheta) (n : ℕ) (b : Row (n+2)) :
    (∫ a, rowSum a ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      rowSum b-rowSum b/(n+2 : ℕ) := by
  have h := integral_sub (μ := OrbitalBeta.dixonAnderson (.finite t) n b)
    (integrable_const (rowSum b)) ((memLp_two_rowSum_dixonAnderson t n b).integrable (by norm_num))
  simp only [integral_const, probReal_univ, one_smul] at h
  rw [integral_lostTrace t n b] at h
  linarith

lemma integral_lostTrace_sq (t : PositiveTheta) (n : ℕ) (b : Row (n+2)) :
    (∫ a, (rowSum b-rowSum a)^2 ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      finiteTraceSecondMoment t b := by
  have h := congrArg (fun μ : Measure ℝ => ∫ x, x^2 ∂μ)
    (dixonAnderson_map_trace (.finite t) n b)
  rw [integral_map (measurable_lostTrace b).aemeasurable (by fun_prop)] at h
  change _ = ∫ x, x^2 ∂(dirichletWeights (n+2) t).map (weightedTrace b.val) at h
  rw [integral_map (measurable_weightedTrace b.val).aemeasurable (by fun_prop)] at h
  exact h.trans (integral_weightedTrace_sq_eq t (by omega) b)

lemma integral_rowSum_sq_dixonAnderson (t : PositiveTheta) (n : ℕ) (b : Row (n+2)) :
    (∫ a, (rowSum a)^2 ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      finiteTraceSecondMoment t b + (1-2/(n+2 : ℕ))*(rowSum b)^2 := by
  have hi := (memLp_two_rowSum_dixonAnderson t n b).integrable (by norm_num)
  have hi2 := (memLp_two_rowSum_dixonAnderson t n b).integrable_sq
  have hex : (fun a : Row (n+1) => (rowSum b-rowSum a)^2) =
      (fun a => (rowSum b)^2-(2*rowSum b)*rowSum a+(rowSum a)^2) := by funext a; ring
  have h := integral_lostTrace_sq t n b
  rw [hex] at h
  have hadd := integral_add ((integrable_const ((rowSum b)^2)).sub (hi.const_mul (2*rowSum b))) hi2
  have hsub := integral_sub (integrable_const ((rowSum b)^2)) (hi.const_mul (2*rowSum b))
  simp only [Pi.sub_apply] at hadd hsub
  rw [hadd,hsub,integral_const_mul,integral_rowSum_dixonAnderson,
    integral_const,probReal_univ,one_smul] at h
  have hN : (n+2 : ℕ) ≠ (0 : ℝ) := by positivity
  field_simp at h ⊢
  nlinarith

lemma integrable_integral_orbitalBetaPrefix_lower (t : PositiveTheta) (n : ℕ) (b : Row (n+2))
    (f : OrbitalPrefix (n+1) → ℝ) (hf : Measurable f)
    (hi : Integrable (fun p : OrbitalPrefix (n+2) => f p.1)
      (orbitalBetaPrefix (.finite t) (n+1) b)) :
    Integrable (fun a => ∫ p, f p ∂orbitalBetaPrefix (.finite t) n a)
      (OrbitalBeta.dixonAnderson (.finite t) n b) := by
  have hmap : (orbitalBetaPrefix (.finite t) (n+1) b).map Prod.fst =
      ((orbitalBetaPrefix (.finite t) n) ∘ₖ OrbitalBeta.dixonAnderson (.finite t) n) b := by
    rw [← Kernel.map_apply _ measurable_fst]
    exact congrArg (fun κ => κ b) (finiteOrbital_lower (OrbitalBeta.dixonAnderson (.finite t)) n)
  have hc : Integrable f (((orbitalBetaPrefix (.finite t) n) ∘ₖ
      OrbitalBeta.dixonAnderson (.finite t) n) b) := by
    rw [← hmap, integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable]
    exact hi
  exact hc.integral_comp

lemma integrable_finiteTraceSecondMoment_dixonAnderson (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) : Integrable (finiteTraceSecondMoment t)
      (OrbitalBeta.dixonAnderson (.finite t) n b) := by
  have hi := (memLp_two_prefixDiagonal t (n+1) b (0 : Fin (n+1)).castSucc).integrable_sq
  simp only [prefixDiagonal_castSucc_fun, Function.comp_def] at hi
  have h := integrable_integral_orbitalBetaPrefix_lower t n b
    (fun p => (prefixDiagonal n 0 p)^2) ((measurable_prefixDiagonal n 0).pow_const 2) hi
  exact h.congr (ae_of_all _ fun a => integral_prefixDiagonal_sq t n a 0)

lemma integral_finiteTraceSecondMoment_dixonAnderson (t : PositiveTheta) (n : ℕ)
    (b : Row (n+2)) :
    (∫ a, finiteTraceSecondMoment t a ∂OrbitalBeta.dixonAnderson (.finite t) n b) =
      finiteTraceSecondMoment t b := by
  have hi := (memLp_two_prefixDiagonal t (n+1) b (0 : Fin (n+1)).castSucc).integrable_sq
  have h := integral_orbitalBetaPrefix_succ t n b
    (fun p => (prefixDiagonal (n+1) (0 : Fin (n+1)).castSucc p)^2)
    ((measurable_prefixDiagonal _ _).pow_const 2) hi
  rw [integral_prefixDiagonal_sq] at h
  simp only [prefixDiagonal_castSucc] at h
  simp_rw [integral_prefixDiagonal_sq t n _ 0] at h
  exact h.symm

lemma integral_prefixDiagonal_mul_last (t : PositiveTheta) (n : ℕ) (b : Row (n+2))
    (i : Fin (n+1)) :
    (∫ p, prefixDiagonal (n+1) i.castSucc p *
      prefixDiagonal (n+1) (Fin.last (n+1)) p ∂orbitalBetaPrefix (.finite t) (n+1) b) =
      ((rowSum b)^2/(n+2 : ℕ)-finiteTraceSecondMoment t b)/(n+1 : ℕ) := by
  let f := fun p : OrbitalPrefix (n+2) => prefixDiagonal (n+1) i.castSucc p *
    prefixDiagonal (n+1) (Fin.last (n+1)) p
  have hinner (a : Row (n+1)) :
      (∫ p, f (p,b) ∂orbitalBetaPrefix (.finite t) n a) =
        (rowSum a/(n+1 : ℕ))*(rowSum b-rowSum a) := by
    calc
      _ = ∫ p, prefixDiagonal n i p*(rowSum b-rowSum a)
          ∂orbitalBetaPrefix (.finite t) n a := by
        apply integral_congr_ae
        filter_upwards [finiteOrbital_top_ae (OrbitalBeta.dixonAnderson (.finite t)) n a] with p hp
        simp only [f, prefixDiagonal_castSucc, prefixDiagonal_last, hp]
      _ = _ := by rw [integral_mul_const, integral_prefixDiagonal]
  rw [integral_orbitalBetaPrefix_succ t n b f
    ((measurable_prefixDiagonal _ _).mul (measurable_prefixDiagonal _ _))
    (integrable_prefixDiagonal_mul t (n+1) b _ _)]
  simp_rw [hinner]
  have hfun : (fun a : Row (n+1) => (rowSum a/(n+1 : ℕ))*(rowSum b-rowSum a)) =
      (fun a => (rowSum b*rowSum a-(rowSum a)^2)/(n+1 : ℕ)) := by funext a; ring
  rw [hfun, integral_div]
  have hi := (memLp_two_rowSum_dixonAnderson t n b).integrable (by norm_num)
  have hi2 := (memLp_two_rowSum_dixonAnderson t n b).integrable_sq
  have hsub := integral_sub (hi.const_mul (rowSum b)) hi2
  rw [hsub, integral_const_mul, integral_rowSum_dixonAnderson, integral_rowSum_sq_dixonAnderson]
  field_simp
  ring

/-- Every pair of distinct finite-prefix diagonals has the same exact mixed second moment. -/
theorem integral_prefixDiagonal_mul_of_ne (t : PositiveTheta) :
    ∀ (n : ℕ) (b : Row (n+1)) (i j : Fin (n+1)), i ≠ j →
      (∫ p, prefixDiagonal n i p*prefixDiagonal n j p ∂orbitalBetaPrefix (.finite t) n b) =
        ((rowSum b)^2/(n+1 : ℕ)-finiteTraceSecondMoment t b)/(n : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro b i j hij
    exact (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim
  | succ n ih =>
    intro b i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro hij
        exact (hij rfl).elim
      · intro _
        simpa only [mul_comm] using integral_prefixDiagonal_mul_last t n b j
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _
        exact integral_prefixDiagonal_mul_last t n b i
      · intro hij
        have hne : i ≠ j := fun h => hij (congrArg Fin.castSucc h)
        by_cases hn : n = 0
        · subst n
          exact (hne ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim
        rw [integral_orbitalBetaPrefix_succ t n b
          (fun p => prefixDiagonal (n+1) i.castSucc p * prefixDiagonal (n+1) j.castSucc p)
          ((measurable_prefixDiagonal _ _).mul (measurable_prefixDiagonal _ _))
          (integrable_prefixDiagonal_mul t (n+1) b _ _)]
        simp only [prefixDiagonal_castSucc]
        simp_rw [ih _ i j hne]
        rw [integral_div]
        have hi := (memLp_two_rowSum_dixonAnderson t n b).integrable_sq
        have hiM := integrable_finiteTraceSecondMoment_dixonAnderson t n b
        have hsub := integral_sub (hi.div_const (n+1 : ℕ)) hiM
        rw [hsub, integral_div, integral_rowSum_sq_dixonAnderson,
          integral_finiteTraceSecondMoment_dixonAnderson]
        have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        push_cast
        field_simp
        ring

theorem variance_prefixDiagonal (t : PositiveTheta) (n : ℕ) (b : Row (n+1)) (i : Fin (n+1)) :
    variance (prefixDiagonal n i) (orbitalBetaPrefix (.finite t) n b) =
      variance (weightedTrace b.val) (dirichletWeights (n+1) t) := by
  rw [variance_eq_sub (memLp_two_prefixDiagonal t n b i),
    variance_eq_sub (memLp_two_weightedTrace (Nat.succ_pos n) t b.val)]
  change (∫ p, (prefixDiagonal n i p)^2 ∂orbitalBetaPrefix (.finite t) n b) -
    (∫ p, prefixDiagonal n i p ∂orbitalBetaPrefix (.finite t) n b)^2 =
      (∫ w, (weightedTrace b.val w)^2 ∂dirichletWeights (n+1) t)-
        (∫ w, weightedTrace b.val w ∂dirichletWeights (n+1) t)^2
  rw [integral_prefixDiagonal_sq, integral_prefixDiagonal]
  rw [integral_weightedTrace_sq_eq t (Nat.succ_pos n) b,
    integral_weightedTrace (Nat.succ_pos n) t b.val]
  rfl

/-- Exact common off-diagonal covariance, without a joint exchangeability assertion. -/
theorem covariance_prefixDiagonal_of_ne (t : PositiveTheta) (n : ℕ) (b : Row (n+1))
    (i j : Fin (n+1)) (hij : i ≠ j) :
    covariance (prefixDiagonal n i) (prefixDiagonal n j) (orbitalBetaPrefix (.finite t) n b) =
      -(variance (weightedTrace b.val) (dirichletWeights (n+1) t))/(n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    exact (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim
  rw [covariance_eq_sub (memLp_two_prefixDiagonal t n b i) (memLp_two_prefixDiagonal t n b j)]
  change (∫ p, prefixDiagonal n i p*prefixDiagonal n j p ∂orbitalBetaPrefix (.finite t) n b) -
    (∫ p, prefixDiagonal n i p ∂orbitalBetaPrefix (.finite t) n b)*
      (∫ p, prefixDiagonal n j p ∂orbitalBetaPrefix (.finite t) n b) = _
  rw [integral_prefixDiagonal_mul_of_ne t n b i j hij, integral_prefixDiagonal,
    integral_prefixDiagonal, variance_eq_sub (memLp_two_weightedTrace (Nat.succ_pos n) t b.val)]
  change _ = -((∫ w, (weightedTrace b.val w)^2 ∂dirichletWeights (n+1) t)-
    (∫ w, weightedTrace b.val w ∂dirichletWeights (n+1) t)^2)/(n : ℝ)
  rw [integral_weightedTrace_sq_eq t (Nat.succ_pos n) b,
    integral_weightedTrace (Nat.succ_pos n) t b.val]
  change _ = -(finiteTraceSecondMoment t b-(rowSum b/(n+1 : ℕ))^2)/(n : ℝ)
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp
  ring

lemma variance_weightedTrace_eq_rowStatistics (t : PositiveTheta) (a : Draft.Array) (n : ℕ) :
    variance (weightedTrace (a n).val) (dirichletWeights (n+1) t) =
      (deltaAt a n-(gamma1At a n)^2/(n+1 : ℕ))/(t.val+1/(n+1 : ℕ)) := by
  rw [variance_weightedTrace (Nat.succ_pos n) t (a n).val]
  simp only [deltaAt,gamma1At,rowSum,div_pow,← Finset.sum_div]
  have hN : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hden : 0 < ((n+1 : ℕ) : ℝ)*t.val+1 := by have ht := t.property; positivity
  field_simp

theorem tendsto_variance_weightedTrace_of_ovLimit (t : PositiveTheta) {a : Draft.Array} {ω : Omega}
    (hω : OVLimit a ω) :
    Tendsto (fun n => variance (weightedTrace (a n).val) (dirichletWeights (n+1) t))
      atTop (𝓝 (ω.delta/t.val)) := by
  have hinv : Tendsto (fun n : ℕ => 1/((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h := (hω.2.2.2.sub ((hω.2.2.1.pow 2).mul hinv)).div
    (show Tendsto (fun n : ℕ => t.val+1/((n+1 : ℕ) : ℝ)) atTop (𝓝 t.val) from
      by simpa only [add_zero] using (tendsto_const_nhds (x := t.val)).add hinv) t.property.ne'
  simp only [mul_zero,sub_zero] at h
  convert h using 1
  funext n
  rw [variance_weightedTrace_eq_rowStatistics]
  change _ = (deltaAt a n-(gamma1At a n)^2*(1/(n+1 : ℕ)))/(t.val+1/(n+1 : ℕ))
  ring


/-- Any two distinct finite diagonals become uncorrelated along an O-V sequence.
This asserts only a covariance limit, with no independence conclusion. -/
theorem tendsto_covariance_prefixDiagonal_of_ovLimit (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω)
    (i j : (n : ℕ) → Fin (n+2)) (hij : ∀ n, i n ≠ j n) :
    Tendsto (fun n => covariance (prefixDiagonal (n+1) (i n)) (prefixDiagonal (n+1) (j n))
      (orbitalBetaPrefix (.finite t) (n+1) (a (n+1)))) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => 1/((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hv := (tendsto_variance_weightedTrace_of_ovLimit t hω).comp (tendsto_add_atTop_nat 1)
  have h := hv.neg.mul hinv
  simp only [neg_mul, mul_zero] at h
  convert h using 1
  funext n
  rw [covariance_prefixDiagonal_of_ne t (n+1) (a (n+1)) (i n) (j n) (hij n)]
  simp only [Function.comp_apply]
  ring

end OrbitalBeta.Foundations
