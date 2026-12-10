module

public import LaguerrePolyaEvolutions.CenteredSeries
public import LaguerrePolyaEvolutions.ExponentialLaw
public import LaguerrePolyaEvolutions.ReciprocalProbes
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLawExists
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! The original-space centered series and reciprocal characteristic function in Lemma 2.2. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace LaguerrePolyaEvolutions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The natural partial sums in (15); the distinguished coordinate is a standard real Gaussian. -/
def signedPartialSum (g : E) (R : Option ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  signedGamma g + Real.sqrt (signedGaussian g) * R none ω +
    ∑ i ∈ Finset.range n, signedRoot g i * (R (some i) ω - 1)

lemma expOne_memLp_centered : MemLp (fun x : ℝ => x - 1) 2 expOne :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2 expOne_integrable_centered_sq

lemma exponential_centered_memLp {X : Ω → ℝ} (hX : HasLaw X expOne μ) :
    MemLp (fun ω => X ω - 1) 2 μ :=
  hX.memLp_comp expOne_memLp_centered

lemma exponential_centered_mean {X : Ω → ℝ} (hX : HasLaw X expOne μ) :
    (∫ ω, X ω - 1 ∂μ) = 0 :=
  (hX.integral_comp (f := fun x : ℝ => x - 1) (by fun_prop)).trans expOne_centered_mean

lemma exponential_centered_second_moment {X : Ω → ℝ} (hX : HasLaw X expOne μ) :
    (∫ ω, (X ω - 1) ^ 2 ∂μ) = 1 :=
  (hX.integral_comp (f := fun x : ℝ => (x - 1) ^ 2) (by fun_prop)).trans
    expOne_centered_second_moment

lemma standardGaussian_mean {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ) :
    (∫ ω, Z ω ∂μ) = 0 := by
  simpa using hZ.integral_comp (f := id) aestronglyMeasurable_id

lemma standardGaussian_second_moment {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ) : (∫ ω, (Z ω) ^ 2 ∂μ) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable] at h
  have hi : (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1 := by simpa using h
  exact (hZ.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)).trans hi

lemma standardGaussian_memLp {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ) :
    MemLp Z 2 μ := hZ.memLp (memLp_id_gaussianReal' 2 (by norm_num))

lemma signedPartialSum_memLp [IsProbabilityMeasure μ] (g : E)
    {R : Option ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (R (some i)) expOne μ)
    (hZ : HasLaw (R none) (gaussianReal 0 1) μ) (n : ℕ) :
    MemLp (signedPartialSum g R n) 2 μ := by
  have hs : MemLp (fun ω => ∑ i ∈ Finset.range n, signedRoot g i * (R (some i) ω - 1)) 2 μ := by
    apply memLp_finsetSum
    intro i _
    exact (exponential_centered_memLp (hX i)).const_mul _
  exact ((memLp_const (signedGamma g)).add
    ((standardGaussian_memLp hZ).const_mul _)).add hs

private lemma weighted_toLp_finsetSum_coe (X : ℕ → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (w : ℕ → ℝ) (s : Finset ℕ) :
    (∑ i ∈ s, w i • (hX i).toLp (X i)) =ᵐ[μ]
      (fun ω => ∑ i ∈ s, w i * X i ω) := by
  apply (Lp.coeFn_finsetSum s (fun i => w i • (hX i).toLp (X i))).trans
  have h (i : ℕ) : (w i • (hX i).toLp (X i) : Lp ℝ 2 μ) =ᵐ[μ]
      (fun ω => w i * X i ω) := by
    filter_upwards [Lp.coeFn_smul (w i) ((hX i).toLp (X i)), (hX i).coeFn_toLp]
      with ω hω hXω
    simp only [hω, Pi.smul_apply, hXω, smul_eq_mul]
  filter_upwards [eventuallyEq_sum (s := s) (fun i _ => h i)] with ω hω
  simpa only [Finset.sum_apply] using hω

/-- Equation (15) converges in `L²` on the given probability space. The limit has the mean and
variance in (16). Joint independence includes the distinguished standard Gaussian coordinate. -/
theorem signedSeries_exists [IsProbabilityMeasure μ] (g : E)
    {R : Option ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (R (some i)) expOne μ)
    (hZ : HasLaw (R none) (gaussianReal 0 1) μ) (hInd : iIndepFun R μ) :
    ∃ Y : Lp ℝ 2 μ,
      Tendsto (fun n => (signedPartialSum_memLp g hX hZ n).toLp (signedPartialSum g R n))
        atTop (𝓝 Y) ∧
      (∫ ω, Y ω ∂μ = signedGamma g) ∧
      (∫ ω, (Y ω - signedGamma g) ^ 2 ∂μ = signedDelta g) := by
  let X : ℕ → Ω → ℝ := fun i ω => R (some i) ω - 1
  have hXm (i : ℕ) : MemLp (X i) 2 μ := exponential_centered_memLp (hX i)
  have hXmean (i : ℕ) : (∫ ω, X i ω ∂μ) = 0 := exponential_centered_mean (hX i)
  have hXvar (i : ℕ) : (∫ ω, (X i ω) ^ 2 ∂μ) = 1 :=
    exponential_centered_second_moment (hX i)
  have hXi : Pairwise (fun i j => IndepFun (X i) (X j) μ) := by
    intro i j hij
    exact (hInd.indepFun (i := some i) (j := some j) (by simpa using hij)).comp
      (φ := fun x : ℝ => x - 1) (ψ := fun x : ℝ => x - 1) (by fun_prop) (by fun_prop)
  let G : Ω → ℝ := fun ω => Real.sqrt (signedGaussian g) * R none ω
  have hGm : MemLp G 2 μ := (standardGaussian_memLp hZ).const_mul _
  have hGmean : (∫ ω, G ω ∂μ) = 0 := by
    rw [show G = fun ω => Real.sqrt (signedGaussian g) * R none ω from rfl,
      integral_const_mul, standardGaussian_mean hZ, mul_zero]
  have hGvar : (∫ ω, (G ω) ^ 2 ∂μ) = signedGaussian g := by
    simp only [G, mul_pow]
    rw [integral_const_mul, standardGaussian_second_moment hZ, mul_one,
      Real.sq_sqrt (signedGaussian_nonneg g)]
  have hGi (i : ℕ) : IndepFun G (X i) μ :=
    (hInd.indepFun (i := none) (j := some i) (by simp)).comp
      (φ := fun x : ℝ => Real.sqrt (signedGaussian g) * x)
      (ψ := fun x : ℝ => x - 1) (by fun_prop) (by fun_prop)
  obtain ⟨T, hTconv, hTmean, hTvar⟩ := centeredSeries_exists_with_extra X hXm hXmean
    hXvar hXi (signedRoot g) (summable_signedRoot_sq g) G hGm hGmean hGi
  let c : Lp ℝ 2 μ := (memLp_const (p := 2) (μ := μ) (signedGamma g)).toLp
    (fun _ : Ω => signedGamma g)
  have hc : c =ᵐ[μ] (fun _ : Ω => signedGamma g) :=
    (memLp_const (p := 2) (μ := μ) (signedGamma g)).coeFn_toLp
  have heq (n : ℕ) : (signedPartialSum_memLp g hX hZ n).toLp (signedPartialSum g R n) =
      c + (hGm.toLp G + ∑ i ∈ Finset.range n, signedRoot g i • (hXm i).toLp (X i)) := by
    apply Lp.ext
    filter_upwards [(signedPartialSum_memLp g hX hZ n).coeFn_toLp,
      Lp.coeFn_add c (hGm.toLp G + ∑ i ∈ Finset.range n, signedRoot g i • (hXm i).toLp (X i)),
      Lp.coeFn_add (hGm.toLp G) (∑ i ∈ Finset.range n, signedRoot g i • (hXm i).toLp (X i)),
      hc, hGm.coeFn_toLp, weighted_toLp_finsetSum_coe X hXm (signedRoot g) (Finset.range n)]
      with ω hraw hadd1 hadd2 hcω hGω hsum
    simp only [hraw, hadd1, hadd2, Pi.add_apply, hcω, hGω, hsum]
    simp only [signedPartialSum, G, X, add_assoc]
  refine ⟨c + T, ?_, ?_, ?_⟩
  · simpa only [heq] using hTconv.const_add c
  · calc
      (∫ ω, (c + T) ω ∂μ) = ∫ ω, c ω + T ω ∂μ := integral_congr_ae (Lp.coeFn_add c T)
      _ = (∫ ω, c ω ∂μ) + ∫ ω, T ω ∂μ :=
        integral_add ((Lp.memLp c).integrable (by norm_num))
          ((Lp.memLp T).integrable (by norm_num))
      _ = signedGamma g := by rw [integral_congr_ae hc, integral_const, hTmean]; simp
  · have hshift : (fun ω => ((c + T) ω - signedGamma g) ^ 2) =ᵐ[μ]
        (fun ω => (T ω) ^ 2) := by
      filter_upwards [Lp.coeFn_add c T, hc] with ω hadd hcω
      simp only [hadd, Pi.add_apply, hcω]
      ring
    rw [integral_congr_ae hshift, hTvar, hGvar, signedGaussian_eq_sub_tsum]
    ring

private lemma scaledGaussian_characteristic (g : E) {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ) (u : ℝ) :
    (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (Real.sqrt (signedGaussian g) : ℂ) * (Z ω : ℂ)) ∂μ) =
      Complex.exp (-(signedGaussian g : ℂ) * (u : ℂ) ^ 2 / 2) := by
  have h := complexMGF_gaussianReal hZ
    (Complex.I * (u : ℂ) * (Real.sqrt (signedGaussian g) : ℂ))
  have hsq : (Real.sqrt (signedGaussian g) : ℂ) ^ 2 = (signedGaussian g : ℂ) := by
    exact_mod_cast Real.sq_sqrt (signedGaussian_nonneg g)
  change (∫ ω, Complex.exp ((Complex.I * (u : ℂ) *
    (Real.sqrt (signedGaussian g) : ℂ)) * (Z ω : ℂ)) ∂μ) = _
  rw [show (∫ ω, Complex.exp ((Complex.I * (u : ℂ) *
    (Real.sqrt (signedGaussian g) : ℂ)) * (Z ω : ℂ)) ∂μ) =
    Complex.exp ((Complex.I * (u : ℂ) * (Real.sqrt (signedGaussian g) : ℂ)) * 0 +
      (Complex.I * (u : ℂ) * (Real.sqrt (signedGaussian g) : ℂ)) ^ 2 / 2) by
        simpa [complexMGF] using h]
  congr 1
  rw [mul_pow, mul_pow, Complex.I_sq, hsq]
  ring

/-- The finite characteristic identity used before taking the `L²` limit. -/
theorem signedPartialSum_characteristic [IsProbabilityMeasure μ] (g : E)
    {R : Option ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (R (some i)) expOne μ)
    (hZ : HasLaw (R none) (gaussianReal 0 1) μ) (hInd : iIndepFun R μ) (u : ℝ) (n : ℕ) :
    (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (signedPartialSum g R n ω : ℂ)) ∂μ) =
      Complex.exp (Complex.I * (u : ℂ) * (signedGamma g : ℂ) -
        (signedGaussian g : ℂ) * (u : ℂ) ^ 2 / 2) *
      ∏ i ∈ Finset.range n, (Complex.exp (-Complex.I * (u : ℂ) * (signedRoot g i : ℂ)) /
        (1 - Complex.I * (u : ℂ) * (signedRoot g i : ℂ))) := by
  let F : Option ℕ → ℝ → ℂ
    | none => fun x => Complex.exp (Complex.I * (u : ℂ) *
        (Real.sqrt (signedGaussian g) : ℂ) * (x : ℂ))
    | some i => fun x => Complex.exp (Complex.I * (u : ℂ) *
        (signedRoot g i : ℂ) * ((x : ℂ) - 1))
  let V : Option (Fin n) → Ω → ℂ := fun i ω => F (i.map Fin.val) (R (i.map Fin.val) ω)
  have hF (i : Option ℕ) : Measurable (F i) := by cases i <;> dsimp [F] <;> fun_prop
  have hV : iIndepFun V μ :=
    (hInd.comp F hF).precomp (Option.map_injective Fin.val_injective)
  have hRm (i : Option ℕ) : AEMeasurable (R i) μ := by
    cases i with
    | none => exact hZ.aemeasurable
    | some i => exact (hX i).aemeasurable
  have hVm (i : Option (Fin n)) : AEStronglyMeasurable (V i) μ :=
    ((hF _).comp_aemeasurable (hRm _)).aestronglyMeasurable
  have hprod (ω : Ω) :
      Complex.exp (Complex.I * (u : ℂ) * (signedPartialSum g R n ω : ℂ)) =
        Complex.exp (Complex.I * (u : ℂ) * (signedGamma g : ℂ)) *
          ∏ i : Option (Fin n), V i ω := by
    rw [Fintype.prod_option]
    change Complex.exp (Complex.I * (u : ℂ) * (signedPartialSum g R n ω : ℂ)) =
      Complex.exp (Complex.I * (u : ℂ) * (signedGamma g : ℂ)) *
        (Complex.exp (Complex.I * (u : ℂ) * (Real.sqrt (signedGaussian g) : ℂ) *
          (R none ω : ℂ)) * ∏ i : Fin n, Complex.exp (Complex.I * (u : ℂ) *
            (signedRoot g i : ℂ) * ((R (some i) ω : ℂ) - 1)))
    rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [signedPartialSum]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [mul_add, Finset.mul_sum, mul_assoc]
    ring
  simp_rw [hprod]
  rw [integral_const_mul, hV.integral_fun_prod_eq_prod_integral hVm, Fintype.prod_option]
  change Complex.exp (Complex.I * (u : ℂ) * (signedGamma g : ℂ)) *
    ((∫ ω, Complex.exp (Complex.I * (u : ℂ) * (Real.sqrt (signedGaussian g) : ℂ) *
      (R none ω : ℂ)) ∂μ) *
      ∏ i : Fin n, ∫ ω, Complex.exp (Complex.I * (u : ℂ) *
        (signedRoot g i : ℂ) * ((R (some i) ω : ℂ) - 1)) ∂μ) = _
  rw [scaledGaussian_characteristic g hZ u, ← mul_assoc, ← Complex.exp_add]
  congr 1
  · congr 1
    ring
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  exact ((hX i).integral_comp (f := fun x : ℝ => Complex.exp (Complex.I * (u : ℂ) *
    (signedRoot g i : ℂ) * ((x : ℂ) - 1))) (by fun_prop)).trans
      (expOne_centered_characteristic u (signedRoot g i))

/-- Lemma 2.2 and (16)–(17), on any probability space carrying the prescribed jointly independent
rate-one exponentials and standard real Gaussian. -/
theorem signedProbe_characteristic [IsProbabilityMeasure μ] (g : E)
    {R : Option ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (R (some i)) expOne μ)
    (hZ : HasLaw (R none) (gaussianReal 0 1) μ) (hInd : iIndepFun R μ) :
    ∃ Y : Lp ℝ 2 μ,
      Tendsto (fun n => (signedPartialSum_memLp g hX hZ n).toLp (signedPartialSum g R n))
        atTop (𝓝 Y) ∧
      (∫ ω, Y ω ∂μ = signedGamma g) ∧
      (∫ ω, (Y ω - signedGamma g) ^ 2 ∂μ = signedDelta g) ∧
      ∀ u : ℝ, signedProbe g u =
        ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (Y ω : ℂ)) ∂μ := by
  obtain ⟨Y, hconv, hmean, hvar⟩ := signedSeries_exists g hX hZ hInd
  refine ⟨Y, hconv, hmean, hvar, ?_⟩
  intro u
  have hlimit := tendsto_integral_exp_of_tendsto_l2 hconv u
  have heq (U : Lp ℝ 2 μ) :
      (∫ ω, Complex.exp (Complex.I * (u * U ω : ℝ)) ∂μ) =
        ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (U ω : ℂ)) ∂μ := by
    congr 1
    ext ω
    push_cast
    rw [mul_assoc]
  simp only [heq] at hlimit
  have hpartial (n : ℕ) :
      (∫ ω, Complex.exp (Complex.I * (u : ℂ) *
        ((signedPartialSum_memLp g hX hZ n).toLp (signedPartialSum g R n) ω : ℂ)) ∂μ) =
      ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (signedPartialSum g R n ω : ℂ)) ∂μ :=
    integral_congr_ae ((signedPartialSum_memLp g hX hZ n).coeFn_toLp.fun_comp
      (fun x : ℝ => Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))))
  simp only [hpartial, signedPartialSum_characteristic g hX hZ hInd u] at hlimit
  have htprod := (signedReciprocalFactors_hasProd g u).tendsto_prod_nat.const_mul
    (Complex.exp (Complex.I * (u : ℂ) * (signedGamma g : ℂ) -
      (signedGaussian g : ℂ) * (u : ℂ) ^ 2 / 2))
  rw [signedProbe_eq_prod]
  exact tendsto_nhds_unique htprod hlimit

/-- Existence of the probability law in Lemma 2.2, with no representation assumption. -/
theorem exists_signedProbe_characteristic (g : E) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧
      (∫ x, x ∂ν) = signedGamma g ∧
      (∫ x, (x - signedGamma g) ^ 2 ∂ν) = signedDelta g ∧
      ∀ u : ℝ, signedProbe g u = ∫ x, Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) ∂ν := by
  let laws : Option ℕ → Measure ℝ
    | none => gaussianReal 0 1
    | some _ => expOne
  have : ∀ i, IsProbabilityMeasure (laws i) := by
    intro i
    cases i <;> dsimp [laws] <;> infer_instance
  obtain ⟨Ω, m, P, R, _, hR, hInd, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : Option ℕ => ℝ) laws
  let : MeasurableSpace Ω := m
  let : IsProbabilityMeasure P := hP
  obtain ⟨Y, _, hmean, hvar, hchar⟩ :=
    signedProbe_characteristic g (fun i => hR (some i)) (hR none) hInd
  have hY := (Lp.memLp Y).aemeasurable
  refine ⟨P.map Y, (by infer_instance), ?_, ?_, ?_, ?_⟩
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hY).2 (Lp.memLp Y)
  · rw [integral_map hY (show AEStronglyMeasurable (fun x : ℝ => x) (P.map Y) from aestronglyMeasurable_id)]
    exact hmean
  · rw [integral_map hY (by fun_prop)]
    exact hvar
  · intro u
    rw [integral_map hY (by fun_prop)]
    exact hchar u

/-- The moment bound for derivatives of a real characteristic function. -/
theorem norm_iteratedDeriv_charFun_le_moment {ν : Measure ℝ} [IsFiniteMeasure ν]
    {k : ℕ} (hk : MemLp id k ν) (u : ℝ) :
    ‖iteratedDeriv k (charFun ν) u‖ ≤ ∫ x, ‖x‖ ^ k ∂ν := by
  rw [iteratedDeriv_charFun hk, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  calc
    _ ≤ ∫ x, ‖(x : ℂ) ^ k * Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)‖ ∂ν :=
      norm_integral_le_integral_norm _
    _ = ∫ x, ‖x‖ ^ k ∂ν := by
      congr 1
      ext x
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- The probability law from Lemma 2.2 is a characteristic-function representation with finite
second moment `γ² + δ`, and gives the derivative bounds (18) for orders up to two. -/
theorem signedProbe_derivative_bounds (g : E) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧
      signedProbe g = charFun ν ∧
      (∫ x, ‖x‖ ^ 2 ∂ν) = (signedGamma g) ^ 2 + signedDelta g ∧
      ContDiff ℝ 2 (signedProbe g) ∧
      ∀ k : ℕ, k ≤ 2 → ∀ u : ℝ,
        ‖iteratedDeriv k (signedProbe g) u‖ ≤ ∫ x, ‖x‖ ^ k ∂ν := by
  obtain ⟨ν, hν, hm, hmean, hvar, hchar⟩ := exists_signedProbe_characteristic g
  let : IsProbabilityMeasure ν := hν
  have hfun : signedProbe g = charFun ν := by
    funext u
    rw [hchar u, charFun_apply_real]
    congr 1
    ext x
    congr 1
    ring
  have hvariance : Var[id; ν] = signedDelta g := by
    rw [variance_eq_integral aemeasurable_id]
    simpa only [id_eq, hmean] using hvar
  have hsecond : (∫ x, ‖x‖ ^ 2 ∂ν) = (signedGamma g) ^ 2 + signedDelta g := by
    have h := variance_eq_sub hm
    rw [hvariance] at h
    simp only [Pi.pow_apply, id_eq, hmean] at h
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  refine ⟨ν, hν, hm, hfun, hsecond, ?_, ?_⟩
  · rw [hfun]
    exact contDiff_charFun hm
  · intro k hk u
    rw [hfun]
    exact norm_iteratedDeriv_charFun_le_moment (hm.mono_exponent (by exact_mod_cast hk)) u

/-- The reciprocal imaginary-axis probe is twice continuously differentiable. -/
theorem signedProbe_contDiff (g : E) : ContDiff ℝ 2 (signedProbe g) := by
  obtain ⟨_, _, _, _, _, h, _⟩ := signedProbe_derivative_bounds g
  exact h

end LaguerrePolyaEvolutions
