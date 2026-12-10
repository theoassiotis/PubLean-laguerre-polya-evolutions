module

public import HuaPickrell.ProductScalar
public import HuaPickrell.ScalarMomentLaws
public import HuaPickrell.KilledAlternating
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic

/-! Actual Vandermonde martingales and their unit-mean first-collision weights. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace HuaPickrell.KilledVandermonde

open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

 theorem continuous_delta (n : ℕ) : Continuous (@vandermonde n) := by
  unfold vandermonde
  fun_prop

 theorem delta_zero_of_tie (z : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) (hz : z i = z j) :
    vandermonde z = 0 := by
  rw [vandermonde_eq_det, Matrix.det_vandermonde_eq_zero_iff]
  exact ⟨i, j, hz, hij⟩

noncomputable def eigenprocess (eig : ℝ) (Z : Time → Ω → Fin n → ℝ)
    (t : Time) (ω : Ω) : ℝ := Real.exp (-eig * (t : ℝ)) * vandermonde (Z t ω)

noncomputable def collisionClock (Z : Time → Ω → Fin n → ℝ) (T : Time) (ω : Ω) : Time :=
  boundedClosedExitTime (fun t ω => jacobiGapSensor n 0 (Z t ω)) T ω

/-- The literal survival indicator excludes a contact at the terminal cap too. -/
noncomputable def weight (eig : ℝ) (x : Fin n → ℝ) (Z : Time → Ω → Fin n → ℝ)
    (T : Time) (ω : Ω) : ℝ :=
  (KilledAlternating.collisionBy n Z T)ᶜ.indicator
    (fun ω => Real.exp (-eig * (T : ℝ)) * vandermonde (Z T ω) / vandermonde x) ω

omit [MeasurableSpace Ω] in
/-- Coordinate order cannot change on a continuous path before a literal collision. -/
theorem strictMono_of_no_collision (Z : Time → Ω → Fin n → ℝ) (T : Time) (ω : Ω)
    (hc : Continuous (fun t => Z t ω)) (h0 : StrictMono (Z 0 ω))
    (hs : ω ∉ KilledAlternating.collisionBy n Z T) : StrictMono (Z T ω) := by
  intro i j hij
  by_contra! he
  let g (u : Time) := Z u ω j - Z u ω i
  have hg : Continuous g := ((continuous_apply j).comp hc).sub ((continuous_apply i).comp hc)
  have hg0 : 0 < g 0 := sub_pos.mpr (h0 hij)
  have hgT : g T ≤ 0 := sub_nonpos.mpr he
  obtain ⟨u, hu, hzero⟩ := intermediate_value_Icc' (bot_le : (0 : Time) ≤ T) hg.continuousOn
    (show (0 : ℝ) ∈ Icc (g T) (g 0) from ⟨hgT, hg0.le⟩)
  exact hs ⟨u, hu.2, i, j, hij.ne, (sub_eq_zero.mp hzero).symm⟩

omit [MeasurableSpace Ω] in
theorem weight_nonneg (eig : ℝ) (x : Fin n → ℝ) (hx : StrictMono x)
    (Z : Time → Ω → Fin n → ℝ) (T : Time) (ω : Ω)
    (hc : Continuous (fun t => Z t ω)) (h0 : Z 0 ω = x) : 0 ≤ weight eig x Z T ω := by
  classical
  by_cases hs : ω ∈ KilledAlternating.collisionBy n Z T
  · simp [weight, hs]
  · rw [weight, Set.indicator_of_mem (show ω ∈ (KilledAlternating.collisionBy n Z T)ᶜ from hs)]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le
      (vandermonde_pos_of_strictMono (strictMono_of_no_collision Z T ω hc (h0 ▸ hx) hs)).le)
      (vandermonde_pos_of_strictMono hx).le

/-- The actual raw first-collision clock preserves the mean of a continuous
Vandermonde martingale. The raw clock is never assumed to be a stopping time. -/
theorem stopped_eigenprocess_mean (ℱ : Filtration Time ‹MeasurableSpace Ω›)
    (eig : ℝ) (x : Fin n → ℝ) (Z : Time → Ω → Fin n → ℝ)
    (hZa : StronglyAdapted ℱ Z) (hZc : ∀ᵐ ω ∂μ, Continuous (fun t => Z t ω))
    (h0 : Z 0 =ᵐ[μ] fun _ => x) (hM : Martingale (eigenprocess eig Z) ℱ μ) (T : Time) :
    Integrable (fun ω => eigenprocess eig Z (collisionClock Z T ω) ω) μ ∧
      (∫ ω, eigenprocess eig Z (collisionClock Z T ω) ω ∂μ) = vandermonde x := by
  let sensor := fun t ω => jacobiGapSensor n 0 (Z t ω)
  have hsa : StronglyAdapted ℱ sensor := fun t =>
    (jacobiGapSensor_continuous n 0).comp_stronglyMeasurable (hZa t)
  have hsc : ∀ᵐ ω ∂μ, Continuous (fun t => sensor t ω) := by
    filter_upwards [hZc] with ω hc
    exact (jacobiGapSensor_continuous n 0).comp hc
  have hMc : ∀ᵐ ω ∂μ, Continuous (fun t => eigenprocess eig Z t ω) := by
    filter_upwards [hZc] with ω hc
    exact (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      ((continuous_delta n).comp hc)
  obtain ⟨hi, _, hm⟩ := continuous_martingale_closed_exit_mean ℱ sensor hsa hsc
    (eigenprocess eig Z) hM hMc T
  refine ⟨hi, hm.trans ?_⟩
  calc
    _ = ∫ _ω : Ω, vandermonde x ∂μ := integral_congr_ae (h0.mono fun ω he => by simp [eigenprocess, he])
    _ = _ := by simp

/-- A generic exact stopping lemma: a genuine continuous Vandermonde
martingale gives the normalized killed weight unit mean. No killed kernel,
strong Markov property at the raw clock, or Girsanov statement is assumed. -/
theorem mean_one_of_martingale (ℱ : Filtration Time ‹MeasurableSpace Ω›)
    (eig : ℝ) (x : Fin n → ℝ) (hx : StrictMono x) (Z : Time → Ω → Fin n → ℝ)
    (hZa : StronglyAdapted ℱ Z) (hZc : ∀ᵐ ω ∂μ, Continuous (fun t => Z t ω))
    (h0 : Z 0 =ᵐ[μ] fun _ => x) (hM : Martingale (eigenprocess eig Z) ℱ μ) (T : Time) :
    Integrable (weight eig x Z T) μ ∧ (∫ ω, weight eig x Z T ω ∂μ) = 1 := by
  let sensor := fun t ω => jacobiGapSensor n 0 (Z t ω)
  have hsa : StronglyAdapted ℱ sensor := fun t =>
    (jacobiGapSensor_continuous n 0).comp_stronglyMeasurable (hZa t)
  have hsc : ∀ᵐ ω ∂μ, Continuous (fun t => sensor t ω) := by
    filter_upwards [hZc] with ω hc
    exact (jacobiGapSensor_continuous n 0).comp hc
  have hMc : ∀ᵐ ω ∂μ, Continuous (fun t => eigenprocess eig Z t ω) := by
    filter_upwards [hZc] with ω hc
    exact (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      ((continuous_delta n).comp hc)
  obtain ⟨hi, _, hm⟩ := continuous_martingale_closed_exit_mean ℱ sensor hsa hsc
    (eigenprocess eig Z) hM hMc T
  have hEq : weight eig x Z T =ᵐ[μ]
      fun ω => eigenprocess eig Z (collisionClock Z T ω) ω / vandermonde x := by
    filter_upwards [hZc] with ω hc
    by_cases hhit : ω ∈ KilledAlternating.collisionBy n Z T
    · obtain ⟨i, j, hij, he⟩ := KilledAlternating.collisionBy_first_contact n Z T ω hc hhit
      simp only [weight, Set.indicator_of_notMem (show ω ∉ (KilledAlternating.collisionBy n Z T)ᶜ from fun hn => hn hhit),
        eigenprocess, collisionClock, delta_zero_of_tie _ i j hij he, mul_zero, zero_div]
    · have hclock : collisionClock Z T ω = T := by
        apply le_antisymm (boundedClosedExitTime_le sensor T ω)
        apply le_of_not_gt
        intro hlt
        have hs := boundedClosedExitTime_touch sensor T ω
          ((jacobiGapSensor_continuous n 0).comp hc) hlt
        obtain ⟨i, j, hij, hg⟩ := (jacobiGapSensor_nonpos_iff n 0 _).mp hs
        exact hhit ⟨collisionClock Z T ω, boundedClosedExitTime_le sensor T ω, i, j, hij,
          sub_eq_zero.mp (abs_nonpos_iff.mp hg)⟩
      simp only [weight, Set.indicator_of_mem (show ω ∈ (KilledAlternating.collisionBy n Z T)ᶜ from hhit),
        hclock, eigenprocess]
  have hmean0 : (∫ ω, eigenprocess eig Z 0 ω ∂μ) = vandermonde x := by
    calc
      _ = ∫ _ω : Ω, vandermonde x ∂μ := integral_congr_ae (h0.mono fun ω he => by simp [eigenprocess, he])
      _ = _ := by simp
  refine ⟨(hi.div_const _).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, integral_div]
  change (∫ ω, eigenprocess eig Z (boundedClosedExitTime sensor T ω) ω ∂μ) / vandermonde x = 1
  rw [hm, hmean0, div_self (vandermonde_pos_of_strictMono hx).ne']

/-- Independent rows integrate an alternating determinant by its scalar
moments, with integrability supplied separately for every monomial. -/
theorem integral_delta_pi (ν : Fin n → Measure ℝ) [∀ i, SigmaFinite (ν i)]
    (hν : ∀ i (j : Fin n), Integrable (fun y : ℝ => y ^ j.val) (ν i)) :
    Integrable (@vandermonde n) (Measure.pi ν) ∧
      (∫ y, vandermonde y ∂Measure.pi ν) =
        (Matrix.of (fun i j : Fin n => ∫ y, y ^ j.val ∂ν i)).det := by
  classical
  have hdet (A : Matrix (Fin n) (Fin n) ℝ) : A.det = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A i (σ i) := by
    rw [← Matrix.det_transpose A, Matrix.det_apply']
    rfl
  have hΔ (y : Fin n → ℝ) : vandermonde y = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, y i ^ (σ i).val := by
    rw [vandermonde_eq_det, hdet]
    rfl
  have hp (σ : Equiv.Perm (Fin n)) :
      Integrable (fun y : Fin n → ℝ => ∏ i, y i ^ (σ i).val) (Measure.pi ν) :=
    Integrable.fintype_prod fun i => hν i (σ i)
  have hfun : @vandermonde n = fun y => ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, y i ^ (σ i).val := funext hΔ
  constructor
  · rw [hfun]
    exact integrable_finsetSum _ fun σ _ => (hp σ).const_mul _
  · rw [hfun]
    rw [integral_finsetSum _ (fun σ _ => (hp σ).const_mul _), hdet]
    apply Finset.sum_congr rfl
    intro σ _
    rw [integral_const_mul]
    congr 1
    exact integral_fintype_prod_eq_prod (fun i (y : ℝ) => y ^ (σ i).val)

/-- Actual scalar moments of the canonical kernel, with no density input. -/
theorem scalar_kernel_moment (c d : ℝ) (t : Time) (x : ℝ) (N : ℕ) (j : Fin N) :
    Integrable (fun y : ℝ => y ^ j.val) ((ScalarEndpoint.semigroup c d).kernel t x) ∧
      (∫ y, y ^ j.val ∂(ScalarEndpoint.semigroup c d).kernel t x) =
        ∑ k : Fin N, x ^ k.val * ScalarMoments.momentMatrix c d N (t : ℝ) k j := by
  let D := EndpointSemigroup.referenceBasis 1
  obtain ⟨X, hX, _, hLaw⟩ := ScalarEndpoint.exists_unique_scalarSolution_with_transition D c d x
  have hL := ScalarMoments.hasLaw_of_scalar_transitionLaw D _ _ x X hX hLaw t
  have hp := ScalarMoments.affine_power_integrable D c d x X hX t j.val
  constructor
  · rw [← hL.map_eq]
    exact (integrable_map_measure (continuous_id.pow j.val).aestronglyMeasurable hL.aemeasurable).mpr hp
  · have he := hL.integral_comp (continuous_id.pow j.val).aestronglyMeasurable
    exact he.symm.trans (ScalarMoments.affine_moment_eq_matrix D c d x X hX N t j)

/-- The independent canonical scalar product has the actual Vandermonde
eigenintegral at all horizons, including zero. -/
theorem product_measure_eigenintegral (s : ℂ) (n : ℕ) (t : Time) (x : Fin n → ℝ) :
    Integrable (@vandermonde n) (Measure.pi fun i =>
      (ScalarEndpoint.semigroup (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im)).kernel t (x i)) ∧
      (∫ y, vandermonde y ∂Measure.pi (fun i =>
        (ScalarEndpoint.semigroup (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im)).kernel t (x i))) =
        Real.exp (eigenvalue s n * (t : ℝ)) * vandermonde x := by
  let c := 2 - 2 * (n : ℝ) - 2 * s.re
  let d := 2 * s.im
  let C := ScalarMoments.momentMatrix c d n (t : ℝ)
  let _ : IsMarkovKernel ((ScalarEndpoint.semigroup c d).kernel t) := (ScalarEndpoint.semigroup c d).isMarkov t
  have hI := integral_delta_pi (fun i => (ScalarEndpoint.semigroup c d).kernel t (x i))
    (fun i j => (scalar_kernel_moment c d t (x i) n j).1)
  refine ⟨hI.1, hI.2.trans ?_⟩
  have hmat : (Matrix.of (fun i j : Fin n => ∫ y, y ^ j.val
      ∂(ScalarEndpoint.semigroup c d).kernel t (x i))) = Matrix.vandermonde x * C := by
    ext i j
    exact (scalar_kernel_moment c d t (x i) n j).2
  have hC : C.det = Real.exp (eigenvalue s n * (t : ℝ)) := by
    rw [Matrix.det_of_isUpperTriangular (ScalarMoments.momentMatrix_upperTriangular c d n _)]
    simp_rw [ScalarMoments.momentMatrix_diagonal]
    rw [← Real.exp_sum, ← Finset.sum_mul]
    congr 1
    congr 1
    simpa only [ScalarMoments.leading] using sum_monomialGenerator_diagonal s n
  rw [hmat, Matrix.det_mul, hC, ← vandermonde_eq_det, mul_comm]

theorem product_kernel_eigenintegral (s : ℂ) (n : ℕ) (t : Time) (x : Fin n → ℝ) :
    Integrable (@vandermonde n)
      ((ProductScalar.semigroup n (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im)).kernel t x) ∧
      (∫ y, vandermonde y
        ∂(ProductScalar.semigroup n (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im)).kernel t x) =
        Real.exp (eigenvalue s n * (t : ℝ)) * vandermonde x := by
  rw [ProductScalar.semigroup_apply_eq_pi]
  exact product_measure_eigenintegral s n t x

omit [IsProbabilityMeasure μ] in
/-- A transition law extends from measurable sets to every continuous
integrable test, including the unbounded polynomial Vandermonde. -/
theorem integral_transition {S : Type*} [MeasurableSpace S] [TopologicalSpace S]
    [BorelSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    (D : BrownianBasis n Ω μ) (Q : MarkovSemigroup S) (Z : Time → Ω → S)
    (hZa : StronglyAdapted D.filtration Z) (hLaw : HasTransitionLaw D Q Z)
    (F : S → ℝ) (hF : Continuous F) (r t : Time)
    (hi : Integrable (fun ω => F (Z (r + t) ω)) μ)
    (A : Set Ω) (hA : MeasurableSet[D.filtration r] A) :
    (∫ ω in A, F (Z (r + t) ω) ∂μ) =
      ∫ ω in A, (∫ y, F y ∂Q.kernel t (Z r ω)) ∂μ := by
  let _ : IsMarkovKernel (Q.kernel t) := Q.isMarkov t
  have hZr : Measurable (Z r) := ((hZa r).mono (D.filtration.le r)).measurable
  have hZrt : Measurable (Z (r + t)) := ((hZa (r + t)).mono (D.filtration.le _)).measurable
  have hmap : (μ.restrict A).map (Z (r + t)) =
      (Q.kernel t) ∘ₘ ((μ.restrict A).map (Z r)) := by
    ext U hU
    rw [hLaw r t A hA U hU, Measure.bind_apply hU (Kernel.aemeasurable _),
      lintegral_map ((Q.kernel t).measurable_coe hU) hZr]
  have hIF : Integrable F ((Q.kernel t) ∘ₘ ((μ.restrict A).map (Z r))) := by
    rw [← hmap]
    exact (integrable_map_measure hF.aestronglyMeasurable hZrt.aemeasurable).mpr hi.integrableOn
  have hcomp := Kernel.integral_comp (κ := Kernel.const Unit ((μ.restrict A).map (Z r)))
    (η := Q.kernel t) (a := ()) (by
      simpa only [Kernel.comp_apply, Kernel.const_apply] using hIF)
  calc
    _ = ∫ y, F y ∂(μ.restrict A).map (Z (r + t)) :=
      (integral_map hZrt.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂((Q.kernel t) ∘ₘ ((μ.restrict A).map (Z r))) := by rw [hmap]
    _ = ∫ z, (∫ y, F y ∂Q.kernel t z) ∂(μ.restrict A).map (Z r) := hcomp
    _ = _ := integral_map hZr.aemeasurable hF.stronglyMeasurable.integral_kernel.aestronglyMeasurable

/-- The actual independent affine HP vector has a genuine integrable
Vandermonde eigenfunction martingale in the full supplied filtration. -/
theorem vandermonde_martingale (D : BrownianBasis n Ω μ) (s : ℂ)
    {x : Fin n → ℝ} {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z) :
    Martingale (eigenprocess (eigenvalue s n) Z) D.filtration μ := by
  let c := 2 - 2 * (n : ℝ) - 2 * s.re
  let d := 2 * s.im
  let Q := ProductScalar.semigroup n c d
  have hZa := ProductScalar.productSolution_adapted D c d hZ
  have h0 := ProductScalar.productSolution_initial D c d hZ
  have hLaw := ProductScalar.hasTransitionLaw D c d hZ
  have hΔ : ∀ t, Integrable (fun ω => vandermonde (Z t ω)) μ := by
    intro t
    have hL : HasLaw (Z t) (Q.kernel t x) μ :=
      ⟨((hZa t).mono (D.filtration.le t)).measurable.aemeasurable,
        measure_map_eq_kernel_of_initial hLaw h0 t⟩
    exact hL.integrable_comp (product_kernel_eigenintegral s n t x).1
  have hMi : ∀ t, Integrable (eigenprocess (eigenvalue s n) Z t) μ :=
    fun t => (hΔ t).const_mul _
  have hMa : StronglyAdapted D.filtration (eigenprocess (eigenvalue s n) Z) :=
    fun t => ((continuous_delta n).comp_stronglyMeasurable (hZa t)).const_mul _
  have hsets : ∀ u v : Time, u ≤ v → ∀ A : Set Ω, MeasurableSet[D.filtration u] A →
      (∫ ω in A, eigenprocess (eigenvalue s n) Z v ω ∂μ) =
        ∫ ω in A, eigenprocess (eigenvalue s n) Z u ω ∂μ := by
    intro u v huv A hA
    have htuv : u + (v - u) = v := add_tsub_cancel_of_le huv
    have H := integral_transition D Q Z hZa hLaw vandermonde (continuous_delta n)
      u (v - u) (hΔ (u + (v - u))) A hA
    simp only [htuv] at H
    have htrans : (∫ ω in A, vandermonde (Z v ω) ∂μ) =
        Real.exp (eigenvalue s n * ((v - u : Time) : ℝ)) *
          ∫ ω in A, vandermonde (Z u ω) ∂μ := by
      rw [H]
      change (∫ ω in A, (∫ y, vandermonde y
        ∂(ProductScalar.semigroup n (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im)).kernel (v - u) (Z u ω)) ∂μ) = _
      simp_rw [(product_kernel_eigenintegral s n (v - u) _).2]
      exact integral_const_mul _ _
    simp only [eigenprocess, integral_const_mul]
    rw [htrans, ← mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    rw [NNReal.coe_sub huv]
    ring
  refine ⟨hMa, fun u v huv => ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (D.filtration.le u) (hMi v)
    (fun A hA _ => (hMi u).integrableOn)
    (fun A hA _ => (hsets u v huv A hA).symm) (hMa u).aestronglyMeasurable).symm

/-- The actual independent scalar vector, killed at its first collision,
has normalized Vandermonde weight of unit mean at every deterministic cap. -/
theorem mean_one (D : BrownianBasis n Ω μ) (s : ℂ) {x : Fin n → ℝ}
    (hx : StrictMono x) {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z)
    (T : Time) :
    Integrable (weight (eigenvalue s n) x Z T) μ ∧
      (∫ ω, weight (eigenvalue s n) x Z T ω ∂μ) = 1 :=
  mean_one_of_martingale D.filtration (eigenvalue s n) x hx Z
    (ProductScalar.productSolution_adapted D _ _ hZ)
    (ProductScalar.productSolution_continuous D _ _ hZ)
    (ProductScalar.productSolution_initial D _ _ hZ) (vandermonde_martingale D s hZ) T

/-- Stopped expectation for the actual independent affine scalar HP vector. -/
theorem stopped_mean (D : BrownianBasis n Ω μ) (s : ℂ) {x : Fin n → ℝ}
    {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z)
    (T : Time) :
    Integrable (fun ω => eigenprocess (eigenvalue s n) Z (collisionClock Z T ω) ω) μ ∧
      (∫ ω, eigenprocess (eigenvalue s n) Z (collisionClock Z T ω) ω ∂μ) = vandermonde x :=
  stopped_eigenprocess_mean D.filtration (eigenvalue s n) x Z
    (ProductScalar.productSolution_adapted D _ _ hZ)
    (ProductScalar.productSolution_continuous D _ _ hZ)
    (ProductScalar.productSolution_initial D _ _ hZ) (vandermonde_martingale D s hZ) T

theorem weight_nonneg_of_productSolution (D : BrownianBasis n Ω μ) (s : ℂ)
    {x : Fin n → ℝ} (hx : StrictMono x) {Z : Time → Ω → Fin n → ℝ}
    (hZ : ProductScalar.IsProductSolution D (2 - 2 * (n : ℝ) - 2 * s.re) (2 * s.im) x Z)
    (T : Time) : ∀ᵐ ω ∂μ, 0 ≤ weight (eigenvalue s n) x Z T ω := by
  filter_upwards [ProductScalar.productSolution_continuous D _ _ hZ,
    ProductScalar.productSolution_initial D _ _ hZ] with ω hc h0
  exact weight_nonneg _ x hx Z T ω hc h0

end HuaPickrell.KilledVandermonde
