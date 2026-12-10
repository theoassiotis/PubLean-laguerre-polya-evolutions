module

public import GLNSpde.Finite.KilledLogConstruction
public import GLNSpde.Finite.LogDoobGenerator
public import GLNSpde.Finite.MatrixGLBrownian
public import GLNSpde.Finite.LogSDEExponentiationScalar
public import GLNSpde.Finite.ParticleIto
import MatrixBougerol.GeneralContinuousVectorIto

/-! The canonical finite-vector Itô formula on the actual independent log
Brownian reference paths. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.GeneralContinuousVectorIto
open MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.DeterministicExponentialIto
open scoped BigOperators NNReal ENNReal

namespace GLNSpde

open Draft

abbrev LogBrownianDrivers (n : ℕ) : Fin n → ConstructedLogBrownianSpace n → Path ℝ :=
  fun i ω => ⟨fun t => constructedLogBrownianDriver n i t ω,
    constructedLogBrownianDriver_continuous n i ω⟩

theorem logBrownianFamily (n : ℕ) :
    isBrownianFamily (constructedLogBrownianMeasure n) (constructedLogBrownianFiltration n)
      (LogBrownianDrivers n) := by
  apply isBrownianFamily_of_raw
  · intro i
    exact ContinuousMap.measurable_iff_eval.mpr fun t =>
      ((constructedLogBrownianDriver_adapted n i t).mono
        ((constructedLogBrownianFiltration n).le t)).measurable
  · exact iIndepFun_continuousPaths_of_raw (LogBrownianDrivers n) (constructedLogBrownianDriver_independent n)
  · exact constructedLogBrownianDriver_brownian n
  · exact fun i t => (constructedLogBrownianDriver_adapted n i t).measurable
  · exact constructedLogBrownianDriver_vector_increment_indep n

theorem continuous_glLogBaseGenerator {n : ℕ} (θ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) : Continuous (glLogBaseGenerator θ f) :=
  continuous_finsetSum _ fun i _ =>
    ((vectorPartial_continuous f hf i).const_mul _).add
      ((vectorSecondPartial_continuous f hf i i).const_mul _)

set_option backward.isDefEq.respectTransparency false in
/-- Actual local integrals and exact generator on the same Gaussian
reference paths, with the original independent Brownian drivers. -/
theorem constructedLogBrownian_ito (θ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (T : Time) :
    let X := constructedIndependentLogBrownian θ x
    let F := constructedLogBrownianFiltration n
    let K (i : Fin n) : Process (ConstructedLogBrownianSpace n) ℝ :=
      fun t ω => vectorPartial f i (X t ω)
    let hKa (i : Fin n) : StronglyAdapted F (K i) := fun t =>
      (vectorPartial_continuous f hf i).comp_stronglyMeasurable
        (constructedIndependentLogBrownian_adapted θ x t)
    let hKc (i : Fin n) := Eventually.of_forall (f := ae (constructedLogBrownianMeasure n))
      fun ω => (vectorPartial_continuous f hf i).comp (constructedIndependentLogBrownian_continuous θ x ω)
    (fun ω => f (X T ω) - f (X 0 ω) -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), glLogBaseGenerator θ f (X r.toNNReal ω))
      =ᵐ[constructedLogBrownianMeasure n]
      fun ω => ∑ i, driverIto (logBrownianFamily n) i (K i) (hKa i) (hKc i) T ω := by
  dsimp only
  let X := constructedIndependentLogBrownian θ x
  let F := constructedLogBrownianFiltration n
  let P := constructedLogBrownianMeasure n
  let B := LogBrownianDrivers n
  let hB := logBrownianFamily n
  let a : Process (ConstructedLogBrownianSpace n) (Fin n → ℝ) := fun _ _ _ => glLogDrift θ n
  let σ (i j : Fin n) : Process (ConstructedLogBrownianSpace n) ℝ :=
    fun _ _ => if j = i then 1 else 0
  have hXa := constructedIndependentLogBrownian_adapted θ x
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    Eventually.of_forall (constructedIndependentLogBrownian_continuous θ x)
  have hA (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t :=
    Eventually.of_forall fun _ _ _ => intervalIntegrable_const
  have hσa (i j : Fin n) : StronglyAdapted F (σ i j) := fun _ => stronglyMeasurable_const
  have hσc (i j : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => σ i j t ω) :=
    Eventually.of_forall fun _ => continuous_const
  have hXI (i : Fin n) (S : Time) : (fun ω => X S ω i - X 0 ω i -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) =ᵐ[P] fun ω =>
      ∑ j, driverIto hB j (σ i j) (hσa i j) (hσc i j) S ω := by
    have hconst (j : Fin n) :
        driverIto hB j (σ i j) (hσa i j) (hσc i j) S =ᵐ[P]
          fun ω => if j = i then B j ω S - B j ω 0 else 0 := by
      by_cases hji : j = i
      · subst j
        have he : σ i i = fun _ _ => 1 := by funext t ω; simp [σ]
        unfold driverIto
        rw [MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
          _ _ _ _ _ _ _ (fun _ => stronglyMeasurable_const) _ (ae_of_all _ fun _ => continuous_const) he]
        simpa [P, F, B] using
          (continuousLocalIto_one (hB.2.2.1 i) F (isBrownianFamily_stronglyAdapted hB i)
            (isBrownianFamily_increment_indep hB i) S).symm
      · exact (continuousLocalIto_of_zero (hB.2.2.1 j) F
          (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j)
          (σ i j) (hσa i j) (hσc i j) (fun _ _ => ite_eq_right hji)).mono fun _ hω => by
          simpa only [driverIto, ite_eq_right hji] using hω S
    filter_upwards [ae_all_iff.mpr hconst] with ω hω
    rw [Finset.sum_congr rfl (fun j _ => hω j)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change X S ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (S : ℝ), glLogDrift θ n) = _
    have hzero : X 0 ω = x := constructedIndependentLogBrownian_zero θ x ω
    rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le S.coe_nonneg, sub_zero,
      smul_eq_mul, hzero]
    change x i + glLogDrift θ n * (S : ℝ) + constructedLogBrownianDriver n i S ω - x i -
      (S : ℝ) * glLogDrift θ n = _
    change _ = constructedLogBrownianDriver n i S ω - constructedLogBrownianDriver n i 0 ω
    rw [constructedLogBrownianDriver_zero]
    ring
  have h := continuous_vector_ito_C2_fixedTime (fun j t ω => B j ω t) hB.2.2.1 F
    (isBrownianFamily_stronglyAdapted hB) (isBrownianFamily_increment_indep hB)
    (fun i j hij s t _ => isBrownianFamily_cross_increment_indep hB hij s t)
    (fun i j _ s t hst => isBrownianFamily_joint_increment_indep hB i j s t hst)
    X a σ hXa hXc hA hσa hσc hXI f hf T
  let L (i : Fin n) : Process (ConstructedLogBrownianSpace n) ℝ :=
    fun t ω => vectorPartial f i (X t ω)
  have hLa (i : Fin n) : StronglyAdapted F (L i) := fun t =>
    (vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)
  have hLc (i : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => L i t ω) :=
    Eventually.of_forall fun ω =>
      (vectorPartial_continuous f hf i).comp (constructedIndependentLogBrownian_continuous θ x ω)
  have hJ (i j : Fin n) :
      partialIto (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j)
        (isBrownianFamily_increment_indep hB j) X hXa hXc
        (σ i j) (hσa i j) (hσc i j) f hf i T =ᵐ[P]
      fun ω => if j = i then driverIto hB j (L i) (hLa i) (hLc i) T ω else 0 := by
    by_cases hij : j = i
    · simp only [ite_eq_left hij]
      unfold partialIto weightedLocalIto driverIto
      rw [MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
        _ _ _ _ _ _ _ (hLa i) _ (hLc i)
        (show (fun t ω => L i t ω * σ i j t ω) = L i by
          funext t ω
          simp [σ, hij])]
    · simp only [ite_eq_right hij, partialIto, weightedLocalIto]
      exact (continuousLocalIto_of_zero (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j)
        (isBrownianFamily_increment_indep hB j) _ _ _
        (fun t ω => by simp [σ, hij])).mono fun _ hω => hω T
  filter_upwards [h, ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hJ i j] with ω hω hIto
  have hi (i j : Fin n) (r : ℝ) : (∑ k, σ i k r.toNNReal ω * σ j k r.toNNReal ω) =
      if j = i then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hji : j = i
      · subst j
        simp [σ]
      · simp [σ, hji, Ne.symm hji]
    · intro k _ hk
      simp [σ, hk]
    · simp
  have hsum (i : Fin n) :
      (∑ j, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorSecondPartial f i j (X r.toNNReal ω) * ∑ k, σ i k r.toNNReal ω * σ j k r.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorSecondPartial f i i (X r.toNNReal ω) := by
    simp_rw [hi]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  simp_rw [hIto, hsum] at hω
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hω
  have hG :
      (∫ r in Ioc (0 : ℝ) (T : ℝ), glLogBaseGenerator θ f (X r.toNNReal ω)) =
      (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial f i (X r.toNNReal ω) * a r.toNNReal ω i) +
      1 / 2 * ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorSecondPartial f i i (X r.toNNReal ω) := by
    have hc : Continuous (fun r : ℝ => X r.toNNReal ω) :=
      (constructedIndependentLogBrownian_continuous θ x ω).comp continuous_real_toNNReal
    let p (i : Fin n) (r : ℝ) := glLogDrift θ n * vectorPartial f i (X r.toNNReal ω)
    let q (i : Fin n) (r : ℝ) := vectorSecondPartial f i i (X r.toNNReal ω)
    have hp (i : Fin n) : Continuous (p i) :=
      ((vectorPartial_continuous f hf i).comp hc).const_mul _
    have hq (i : Fin n) : Continuous (q i) := (vectorSecondPartial_continuous f hf i i).comp hc
    have hi' (g : ℝ → ℝ) (hg : Continuous g) :
        IntegrableOn g (Ioc 0 (T : ℝ)) :=
      (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    change (∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, (p i r + 1 / 2 * q i r)) = _
    have hI (i : Fin n) : IntegrableOn (fun r => p i r + 1 / 2 * q i r) (Ioc 0 (T : ℝ)) :=
      hi' _ ((hp i).add ((hq i).const_mul _))
    calc
      _ = ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), p i r + 1 / 2 * q i r :=
        integral_finsetSum _ (fun i _ => hI i)
      _ = _ := by
        have hs (i : Fin n) : (∫ r in Ioc (0 : ℝ) (T : ℝ), p i r + 1 / 2 * q i r) =
            (∫ r in Ioc (0 : ℝ) (T : ℝ), p i r) +
              1 / 2 * ∫ r in Ioc (0 : ℝ) (T : ℝ), q i r := by
          rw [integral_add (hi' _ (hp i)) (hi' _ ((hq i).const_mul _)), integral_const_mul (1 / 2 : ℝ)]
        simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [p, q, a, mul_comm (glLogDrift θ n)]
  rw [hG]
  change f (X T ω) - f (X 0 ω) - _ = _
  linarith only [hω]

end GLNSpde
