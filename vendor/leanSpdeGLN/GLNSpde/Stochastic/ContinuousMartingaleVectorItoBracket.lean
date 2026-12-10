import GLNSpde.Stochastic.ContinuousMartingaleVectorIto
import ISDE.Probability.ContinuousMartingaleIntegralBracket

/-! Mixed brackets of two smooth observations of bounded vector martingale
characteristics, using the same predictable dyadic integrals as the Itô formula. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Interval

namespace GLNSpde

open ISDE LaguerreGeneral.Internal

local notation "Time" => ℝ≥0

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Filtration Time mΩ} {X : Time → Ω → ι → ℝ}

/-- The drift integral for a smooth real observation of a vector process. -/
def vectorItoDrift (D : BoundedContinuousSemimartingale F P X)
    (f : (ι → ℝ) → ℝ) (t : Time) (p : Ω) : ℝ :=
  (∑ i, ∫ r in (0 : ℝ)..(t : ℝ), vectorPartial f i (X r.toNNReal p) * D.drift i r p) +
    (1 / 2 : ℝ) * ∑ i, ∑ j, ∫ r in (0 : ℝ)..(t : ℝ),
      vectorSecondPartial f i j (X r.toNNReal p) * D.covariance i j r p

/-- The observation increment with its Itô drift removed. -/
def vectorItoResidual (D : BoundedContinuousSemimartingale F P X)
    (f : (ι → ℝ) → ℝ) (t : Time) (p : Ω) : ℝ :=
  f (X t p) - f (X 0 p) - vectorItoDrift D f t p

/-- The mixed bracket integral of two smooth real observations. -/
def vectorItoMixedBracket (D : BoundedContinuousSemimartingale F P X)
    (f g : (ι → ℝ) → ℝ) (t : Time) (p : Ω) : ℝ :=
  ∑ i, ∑ j, ∫ r in (0 : ℝ)..(t : ℝ),
    (vectorPartial f i (X r.toNNReal p) * vectorPartial g j (X r.toNNReal p)) *
      D.covariance i j r p

/-- A finite sum of real martingales is a martingale in the same filtration. -/
theorem martingale_finsetSum [IsFiniteMeasure P] {J : Type} {s : Finset J}
    (Y : J → Time → Ω → ℝ) (hY : ∀ j ∈ s, Martingale (Y j) F P) :
    Martingale (fun t p => ∑ j ∈ s, Y j t p) F P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact martingale_zero ℝ F P
  | @insert j s hjs ih =>
    simp only [Finset.sum_insert hjs]
    exact (hY j (Finset.mem_insert_self j s)).add
      (ih fun k hk => hY k (Finset.mem_insert_of_mem hk))

variable [IsProbabilityMeasure P]

/-- The smooth observations have exact terminal residuals and an
all-time mixed bracket for their continuous stochastic integral
martingales at the same deterministic horizon. -/
theorem continuous_martingale_vector_ito_C2_pair_fixedTime
    (D : BoundedContinuousSemimartingale F P X)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ p ∂P, Continuous (fun t => X t p))
    (f g : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (Cf₁ Cf₂ Cg₁ Cg₂ : ℝ≥0)
    (hf₁ : ∀ i x, ‖vectorPartial f i x‖ ≤ (Cf₁ : ℝ))
    (hf₂ : ∀ i j x, ‖vectorSecondPartial f i j x‖ ≤ (Cf₂ : ℝ))
    (hg₁ : ∀ i x, ‖vectorPartial g i x‖ ≤ (Cg₁ : ℝ))
    (hg₂ : ∀ i j x, ‖vectorSecondPartial g i j x‖ ≤ (Cg₂ : ℝ))
    (T : Time) :
    ∃ L N Q : Time → Ω → ℝ,
      Martingale L F P ∧ Martingale N F P ∧
      (∀ᵐ p ∂P, Continuous (fun t => L t p) ∧ Continuous (fun t => N t p)) ∧
      (∀ᵐ p ∂P, L 0 p = 0 ∧ N 0 p = 0) ∧
      L T =ᵐ[P] vectorItoResidual D f T ∧ N T =ᵐ[P] vectorItoResidual D g T ∧
      StronglyAdapted F Q ∧
      (∀ᵐ p ∂P, ∀ t, Q t p = vectorItoMixedBracket D f g (min t T) p) ∧
      Martingale (fun t p => L t p * N t p - Q t p) F P := by
  obtain ⟨I, hI, hEqf⟩ := continuous_martingale_vector_ito_C2_fixedTime_with_integrals D
    hXa hXc f hf Cf₁ Cf₂ hf₁ hf₂ T
  obtain ⟨J, hJ, hEqg⟩ := continuous_martingale_vector_ito_C2_fixedTime_with_integrals D
    hXa hXc g hg Cg₁ Cg₂ hg₁ hg₂ T
  let H (i : ι) (t : Time) (p : Ω) := vectorPartial f i (X t p)
  let K (j : ι) (t : Time) (p : Ω) := vectorPartial g j (X t p)
  have hHa (i : ι) : StronglyAdapted F (H i) :=
    fun t => (vectorPartial_continuous f hf i).comp_stronglyMeasurable (hXa t)
  have hKa (j : ι) : StronglyAdapted F (K j) :=
    fun t => (vectorPartial_continuous g hg j).comp_stronglyMeasurable (hXa t)
  have hHc (i : ι) : ∀ᵐ p ∂P, Continuous (fun t => H i t p) :=
    hXc.mono fun _ hp => (vectorPartial_continuous f hf i).comp hp
  have hKc (j : ι) : ∀ᵐ p ∂P, Continuous (fun t => K j t p) :=
    hXc.mono fun _ hp => (vectorPartial_continuous g hg j).comp hp
  have hM₂ (i : ι) (t : Time) : MemLp (D.noise i t) 2 P :=
    (memLp_const (D.noiseBound i : ℝ)).mono
      (((D.noise_martingale i).stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable
      (ae_of_all _ fun p => (D.noise_bounded i t p).trans (le_abs_self _))
  choose A hAa hAeq hAprod using fun (i j : ι) =>
    exists_martingaleDyadicIntegral_limit_product_compensated F
      (D.noise i) (D.noise j) (fun t p => ∫ r in (0 : ℝ)..(t : ℝ), D.covariance i j r p)
      (H i) (K j) (D.covariance i j)
      (D.noise_martingale i) (D.noise_martingale j) (hM₂ i) (hM₂ j) (D.product_martingale i j)
      (ae_of_all _ fun _ _ => rfl) (ae_of_all _ (D.covariance_integrable i j))
      (hHa i) (hKa j) (hHc i) (hKc j) Cf₁ Cg₁ (D.covarianceBound i j) T
      (ae_of_all _ fun p t => hf₁ i (X t p)) (ae_of_all _ fun p t => hg₁ j (X t p))
      (ae_of_all _ (D.covariance_bounded i j)) (I i) (J j) (hI i).1 (hJ j).1
      (hI i).2.2.2.1 (hJ j).2.2.2.1
  let L (t : Time) (p : Ω) := ∑ i, I i t p
  let N (t : Time) (p : Ω) := ∑ j, J j t p
  let Q (t : Time) (p : Ω) := ∑ i, ∑ j, A i j t p
  refine ⟨L, N, Q, martingale_finsetSum I (fun i _ => (hI i).1),
    martingale_finsetSum J (fun i _ => (hJ i).1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr (fun i => (hI i).2.1),
      ae_all_iff.mpr (fun i => (hJ i).2.1)] with p hp hq
    exact ⟨continuous_finsetSum _ (fun i _ => hp i),
      continuous_finsetSum _ (fun i _ => hq i)⟩
  · filter_upwards [ae_all_iff.mpr (fun i => (hI i).2.2.1),
      ae_all_iff.mpr (fun i => (hJ i).2.2.1)] with p hp hq
    exact ⟨Finset.sum_eq_zero (fun i _ => hp i), Finset.sum_eq_zero (fun i _ => hq i)⟩
  · filter_upwards [hEqf] with p hp
    change f (X T p) - f (X 0 p) = _ at hp
    rw [Finset.sum_add_distrib] at hp
    simp only [vectorItoResidual, vectorItoDrift, L]
    linarith only [hp]
  · filter_upwards [hEqg] with p hp
    change g (X T p) - g (X 0 p) = _ at hp
    rw [Finset.sum_add_distrib] at hp
    simp only [vectorItoResidual, vectorItoDrift, N]
    linarith only [hp]
  · intro t
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      Finset.stronglyMeasurable_fun_sum _ fun j _ => hAa i j t
  · filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hAeq i))] with p hp t
    simp only [Q, vectorItoMixedBracket, hp, continuousMartingaleWeightedCompensator, H, K]
  · have h := martingale_finsetSum (fun i t p => ∑ j, (I i t p * J j t p - A i j t p))
      (s := Finset.univ) (fun i _ => martingale_finsetSum
        (fun j t p => I i t p * J j t p - A i j t p) (s := Finset.univ) (fun j _ => hAprod i j))
    have he : (fun t p => L t p * N t p - Q t p) =
        (fun t p => ∑ i, ∑ j, (I i t p * J j t p - A i j t p)) := by
      funext t p
      simp only [L, N, Q, Finset.sum_sub_distrib]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    rw [he]
    exact h

end GLNSpde
