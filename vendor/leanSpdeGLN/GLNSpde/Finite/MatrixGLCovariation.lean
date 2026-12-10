module

public import GLNSpde.Finite.MatrixGLGramIto
public import MatrixBougerol.ContinuousFiniteBilinearCovariation

/-! Actual complex bilinear left-Gram mesh covariation. This specializes the
checked finite-driver covariation theorem and retains the unconjugated
complex convention of the paper, including all diagonal cases. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.MatrixProcessItoProduct

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

private def complexBilinearWeight (r a b : Bool) : ℝ :=
  if r then (if a = b then 0 else 1) else (if a = b then (if a then -1 else 1) else 0)

private theorem bool_sub (b : Bool) (u₁ u₀ v₁ v₀ : ℝ) :
    (if b then u₁-u₀ else v₁-v₀) = (if b then u₁ else v₁) - (if b then u₀ else v₀) := by
  cases b <;> rfl

private theorem complexBilinearWeight_expansion (r : Bool) (z w : ℂ) :
    (∑ p : Bool × Bool, complexBilinearWeight r p.1 p.2 *
      ((if p.1 then z.im else z.re) * (if p.2 then w.im else w.re))) =
      (if r then (z*w).im else (z*w).re) := by
  cases r <;> simp [complexBilinearWeight, Fintype.sum_prod_type,
    Fintype.sum_bool, Complex.mul_re, Complex.mul_im] <;> ring

/-- Unconjugated complex quadratic-variation sum on the checked uniform mesh. -/
noncomputable def glGramCovariationSum {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (i j k l : Fin n) (T : Time) (m : ℕ) (ω : Ω) : ℂ :=
  ∑ q ∈ Finset.range (m+1),
    (glLeftGram (M (uniformItoTime T m (q+1)) ω) i j -
      glLeftGram (M (uniformItoTime T m q) ω) i j) *
    (glLeftGram (M (uniformItoTime T m (q+1)) ω) k l -
      glLeftGram (M (uniformItoTime T m q) ω) k l)

/-- Actual bilinear complex entry covariation of the left Gram process.
It holds at every fixed time and for every entry pair, including coincident
indices and repeated or zero singular values. -/
theorem glMatrix_leftGram_covariation {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : MatrixDriver n → Time → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (F : Filtration Time mΩ) (hBa : ∀ a, StronglyAdapted F (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (F s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (F s) P)
    (M : Process Ω (ComplexMatrix n)) (hMa : StronglyAdapted F M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (θ : ℝ)
    (hMI : ∀ i j T, TendstoInMeasure P (fun m => rawGLMatrixItoSum M B i j T m) atTop
      (fun ω => M T ω i j - M 0 ω i j - timeIntegral (fun t => (θ : ℂ) * M t ω i j) T))
    (i j k l : Fin n) (T : Time) :
    TendstoInMeasure P (fun m => glGramCovariationSum M i j k l T m) atTop
      (fun ω => timeIntegral (fun t => 4 * glLeftGram (M t ω) i l * glLeftGram (M t ω) k j) T) := by
  let R := fun t ω => glLeftGram (M t ω)
  let A := fun t ω => (2*(θ : ℂ) + 2*(n : ℂ)) • R t ω
  let G := fun q t ω => glLeftGramDiffusion q (M t ω)
  have hcR : Continuous (glLeftGram (n := n)) := by unfold glLeftGram; fun_prop
  have hRa : StronglyAdapted F R := fun t => hcR.comp_stronglyMeasurable (hMa t)
  have hRc : ∀ᵐ ω ∂P, Continuous (fun t => R t ω) := hMc.mono fun _ hc => hcR.comp hc
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) :=
    hRc.mono fun _ hc => hc.const_smul (2*(θ : ℂ) + 2*(n : ℂ))
  have hGa := glLeftGramDiffusion_adapted F M hMa
  have hGc := glLeftGramDiffusion_continuous M hMc
  have hRI := glMatrix_leftGram_ito B hB F hBa hind hcross hjoint M hMa hMc θ hMI
  have hCI (u v : Fin n) (r : Bool) (S : Time) :
      (fun ω => matrixEntryCoordinate R r u v S ω - matrixEntryCoordinate R r u v 0 ω -
        ∫ x in Ioc (0 : ℝ) (S : ℝ), matrixEntryCoordinate A r u v x.toNNReal ω) =ᵐ[P]
      fun ω => ∑ q, continuousLocalIto (hB q) F (hBa q) (hind q)
        (matrixEntryCoordinate (G q) r u v)
        (matrixEntryCoordinate_adapted F (G q) (hGa q) r u v)
        (matrixEntryCoordinate_continuous (G q) (hGc q) r u v) S ω := by
    filter_upwards [hRI] with ω hω
    have hh := hω S r u v
    unfold MatrixBougerol.VariationIto.coordinateItoSum at hh
    linarith
  have hcont (u v : Fin n) (r : Bool) :
      ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
        (fun x : ℝ => matrixEntryCoordinate A r u v x.toNNReal ω) volume s t :=
    (matrixEntryCoordinate_continuous A hAc r u v).mono fun _ hc s t =>
      (hc.comp continuous_real_toNNReal).intervalIntegrable s t
  have hcov (r : Bool) :=
    MatrixBougerol.ContinuousFiniteBilinearCovariation.continuous_finite_bilinear_covariation_tendstoInMeasure
      B hB F hBa hind hcross hjoint (complexBilinearWeight r)
      (fun a => matrixEntryCoordinate R a i j) (fun a => matrixEntryCoordinate A a i j)
      (fun b => matrixEntryCoordinate R b k l) (fun b => matrixEntryCoordinate A b k l)
      (fun a => matrixEntryCoordinate_adapted F R hRa a i j)
      (fun b => matrixEntryCoordinate_adapted F R hRa b k l)
      (hcont i j) (hcont k l)
      (fun a q => matrixEntryCoordinate (G q) a i j)
      (fun b q => matrixEntryCoordinate (G q) b k l)
      (fun a q => matrixEntryCoordinate_adapted F (G q) (hGa q) a i j)
      (fun b q => matrixEntryCoordinate_adapted F (G q) (hGa q) b k l)
      (fun a q => matrixEntryCoordinate_continuous (G q) (hGc q) a i j)
      (fun b q => matrixEntryCoordinate_continuous (G q) (hGc q) b k l)
      (fun a S => hCI i j a S) (fun b S => hCI k l b S) T
  have hdensity (r : Bool) (t : Time) (ω : Ω) :
      (∑ p : Bool × Bool, complexBilinearWeight r p.1 p.2 * ∑ q,
        matrixEntryCoordinate (G q) p.1 i j t ω * matrixEntryCoordinate (G q) p.2 k l t ω) =
      (if r then (4*R t ω i l*R t ω k j).im else (4*R t ω i l*R t ω k j).re) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have he (q) := complexBilinearWeight_expansion r (G q t ω i j) (G q t ω k l)
    simp only [matrixEntryCoordinate, complexCoordinate] at *
    simp_rw [he]
    have hh := glLeftGram_bilinear_covariation (M t ω) i j k l
    cases r <;> simp only [Bool.false_eq_true, ↓reduceIte, ← Complex.re_sum, ← Complex.im_sum] at * <;>
      rw [hh]
  have hMm (t) : Measurable (fun ω => R t ω i j) := by
    have hc : Continuous (fun V : ComplexMatrix n => V i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact (hc.comp_stronglyMeasurable ((hRa t).mono (F.le t))).measurable
  have hNm (t) : Measurable (fun ω => R t ω k l) := by
    have hc : Continuous (fun V : ComplexMatrix n => V k l) :=
      (continuous_apply l).comp (continuous_apply k)
    exact (hc.comp_stronglyMeasurable ((hRa t).mono (F.le t))).measurable
  have hmeshM (m) : Measurable (glGramCovariationSum M i j k l T m) := by
    unfold glGramCovariationSum
    apply Finset.measurable_sum
    intro q _
    exact ((hMm _).sub (hMm _)).mul ((hNm _).sub (hNm _))
  have hp (r : Bool) : TendstoInMeasure P
      (fun m ω => if r then (glGramCovariationSum M i j k l T m ω).im
        else (glGramCovariationSum M i j k l T m ω).re) atTop
      (fun ω => if r then (timeIntegral (fun t => 4*R t ω i l*R t ω k j) T).im
        else (timeIntegral (fun t => 4*R t ω i l*R t ω k j) T).re) := by
    apply (hcov r).congr
    · intro m
      exact Eventually.of_forall fun ω => by
        unfold glGramCovariationSum
        cases r <;> simp only [Bool.false_eq_true, ↓reduceIte, Complex.re_sum, Complex.im_sum]
        all_goals apply Finset.sum_congr rfl; intro q _
        all_goals
          let z := glLeftGram (M (uniformItoTime T m (q+1)) ω) i j -
            glLeftGram (M (uniformItoTime T m q) ω) i j
          let w := glLeftGram (M (uniformItoTime T m (q+1)) ω) k l -
            glLeftGram (M (uniformItoTime T m q) ω) k l
          first
          | simpa only [z, w, matrixEntryCoordinate, complexCoordinate, R, Complex.sub_re,
              Complex.sub_im, bool_sub, Bool.false_eq_true, ↓reduceIte] using complexBilinearWeight_expansion false z w
          | simpa only [z, w, matrixEntryCoordinate, complexCoordinate, R, Complex.sub_re,
              Complex.sub_im, bool_sub, ↓reduceIte] using complexBilinearWeight_expansion true z w
    · filter_upwards [hRc] with ω hc
      have hf : Continuous (fun t => 4*R t ω i l*R t ω k j) :=
        (continuous_const.mul ((continuous_apply l).comp ((continuous_apply i).comp hc))).mul
          ((continuous_apply j).comp ((continuous_apply k).comp hc))
      simp_rw [hdensity]
      cases r <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [timeIntegral_re _ hf]
        simp only [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg]
      · rw [timeIntegral_im _ hf]
        simp only [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg]
  exact complex_tendstoInMeasure_of_parts _ _ hmeshM (hp false) (hp true)





theorem solvesGLMatrix_hasGramCovariation {n : ℕ} {θ : ℝ}
    {μ : PathLaw (ComplexMatrix n)} (h : solvesGLMatrix θ μ) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
      ∃ (P : ProbabilityMeasure Ω) (F : Filtration Time m)
        (Y : Ω → Path (ComplexMatrix n)) (B : MatrixDriver n → Ω → Path ℝ),
        Measurable Y ∧ (P : Measure Ω).map Y = (μ : Measure (Path (ComplexMatrix n))) ∧
        isBrownianFamily (P : Measure Ω) F B ∧
        ∀ i j k l T, TendstoInMeasure (P : Measure Ω)
          (fun q => glGramCovariationSum (fun t ω => Y ω t) i j k l T q) atTop
          (fun ω => timeIntegral (fun t => 4*glLeftGram (Y ω t) i l*glLeftGram (Y ω t) k j) T) := by
  rcases h with ⟨Ω, m, P, F, Y, B, hY, hmap, hYa, hB, _, hMI⟩
  letI : SecondCountableTopology (ComplexMatrix n) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  letI : TopologicalSpace.PseudoMetrizableSpace (ComplexMatrix n) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℂ))
  have hYsa : StronglyAdapted F (fun t ω => Y ω t) := fun t => (hYa t).stronglyMeasurable
  have hYc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => Y ω t) :=
    Eventually.of_forall fun ω => (Y ω).continuous
  have hraw (i j) (T : Time) : TendstoInMeasure (P : Measure Ω)
      (fun q => rawGLMatrixItoSum (fun t ω => Y ω t) (fun a t ω => B a ω t) i j T q) atTop
      (fun ω => Y ω T i j - Y ω 0 i j - timeIntegral (fun t => (θ : ℂ) * Y ω t i j) T) :=
    (hMI i j T).congr (fun q => Eventually.of_forall fun ω =>
      (rawGLMatrixItoSum_eq Y B i j T q ω).symm) EventuallyEq.rfl
  refine ⟨Ω, m, P, F, Y, B, hY, hmap, hB, ?_⟩
  intro i j k l T
  exact glMatrix_leftGram_covariation (fun a t ω => B a ω t) hB.2.2.1 F
    (isBrownianFamily_stronglyAdapted hB)
    (isBrownianFamily_increment_indep hB)
    (fun a b hab s t _ => isBrownianFamily_cross_increment_indep hB hab s t)
    (fun a b _ s t hst => isBrownianFamily_joint_increment_indep hB a b s t hst)
    (fun t ω => Y ω t) hYsa hYc θ hraw i j k l T

end GLNSpde
