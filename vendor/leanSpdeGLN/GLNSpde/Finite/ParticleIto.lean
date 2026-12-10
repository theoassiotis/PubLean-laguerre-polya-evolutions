module

public import GLNSpde.Finite.Polynomial
public import GLNSpde.Stochastic.CanonicalIto
import MatrixBougerol.JointInMeasureConvergence
import MatrixBougerol.DeterministicExponentialIto

/-! Transfer the finite GL weak SDE from dyadic sums to the actual local
integral on the same Brownian realization. The edge normalization preserves
the SDE because its coefficients are homogeneous. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal
open LaguerreGeneral.Internal

namespace GLNSpde

open Draft

variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ}
  {B : Fin n → Ω → Path ℝ}

/-- The canonical real stochastic integral against a selected member of the
finite Brownian family. -/
noncomputable def driverIto (hB : isBrownianFamily P F B)
    (j : Fin n) (K : Process Ω ℝ) (hKa : StronglyAdapted F K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) : Process Ω ℝ :=
  continuousLocalIto (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j)
    (isBrownianFamily_increment_indep hB j) K hKa hKc

/-- Embed a scalar coordinate of the SDE into its diagonal diffusion matrix. -/
def diagonalDiffusion (X : Process Ω (Fin n → ℝ)) (i j : Fin n) (t : Time) (ω : Ω) : ℝ :=
  if j = i then X t ω i else 0

theorem diagonalDiffusion_adapted {X : Process Ω (Fin n → ℝ)}
    (hXa : StronglyAdapted F X) (i j : Fin n) :
    StronglyAdapted F (diagonalDiffusion X i j) := by
  by_cases h : j = i
  · have heq : diagonalDiffusion X i j = fun t ω => X t ω i := by
      funext t ω
      simp only [diagonalDiffusion, ite_eq_left h]
    rw [heq]
    exact fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t)
  · have heq : diagonalDiffusion X i j = fun _ _ => 0 := by
      funext t ω
      simp only [diagonalDiffusion, ite_eq_right h]
    rw [heq]
    exact fun _ => stronglyMeasurable_const

omit [IsProbabilityMeasure P] in
theorem diagonalDiffusion_continuous {X : Process Ω (Fin n → ℝ)}
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (i j : Fin n) :
    ∀ᵐ ω ∂P, Continuous (fun t => diagonalDiffusion X i j t ω) := by
  by_cases h : j = i
  · apply hXc.mono
    intro ω hω
    simp only [diagonalDiffusion, ite_eq_left h]
    exact (continuous_apply i).comp hω
  · simp only [diagonalDiffusion, ite_eq_right h, continuous_const, eventually_true]

theorem intervalIntegrable_timeExtension {g : Time → ℝ}
    (hg : ∀ T : Time, IntervalIntegrable (fun r : ℝ => g r.toNNReal) volume 0 (T : ℝ))
    (a b : ℝ) : IntervalIntegrable (fun r : ℝ => g r.toNNReal) volume a b := by
  let A := min (min a b) 0
  let T : Time := (max a b).toNNReal
  have hneg : IntervalIntegrable (fun r : ℝ => g r.toNNReal) volume A 0 := by
    apply (intervalIntegrable_const (c := g 0)).congr_uIoo
    intro r hr
    have hr' : r ≤ 0 := by
      rw [uIoo_of_le (min_le_right _ _)] at hr
      exact hr.2.le
    simp only [Real.toNNReal_of_nonpos hr']
  have ha₁ : A ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hb₁ : A ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have ha₂ : a ≤ (T : ℝ) := (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  have hb₂ : b ≤ (T : ℝ) := (le_max_right _ _).trans (Real.le_coe_toNNReal _)
  have h := hneg.trans (hg T)
  apply h.mono_set
  rw [uIcc_of_le (ha₁.trans ha₂)]
  exact uIcc_subset_Icc ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩

private theorem dyadicSum_mul {K D : Process Ω ℝ} (T : Time) (m : ℕ) (c : ℝ) :
    itoSum (fun t ω => c * K t ω) D T m = fun ω => c * itoSum K D T m ω := by
  funext ω
  unfold itoSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem dyadicSum_measurable {K D : Process Ω ℝ}
    (hK : StronglyAdapted F K) (hD : StronglyAdapted F D) (T : Time) (m : ℕ) :
    Measurable (itoSum K D T m) := by
  unfold itoSum
  exact Finset.measurable_sum _ fun j _ =>
    ((hK _).mono (F.le _)).measurable.mul
      (((hD _).mono (F.le _)).measurable.sub ((hD _).mono (F.le _)).measurable)

theorem scaledRow_eq_inv_mul (x : Fin n → ℝ) (i : Fin n) :
    scaledRow x i = (n : ℝ)⁻¹ * x i := by rw [scaledRow, div_eq_inv_mul]

theorem glFiniteDrift_scaledRow (θ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    glFiniteDrift θ (scaledRow x) i = (n : ℝ)⁻¹ * glFiniteDrift θ x i := by
  rw [show scaledRow x = (fun j => (n : ℝ)⁻¹ * x j) from funext (scaledRow_eq_inv_mul x)]
  exact glFiniteDrift_mul θ (n : ℝ)⁻¹ x i

theorem stronglyAdapted_scaledRow (X : Ω → Path (WPlus n))
    (hX : ∀ t, @Measurable Ω (WPlus n) (F t) (borel (WPlus n)) (fun ω => X ω t)) :
    StronglyAdapted F (fun t ω => scaledRow (X ω t).1) := by
  intro t
  have h : Continuous (fun x : WPlus n => scaledRow x.1) :=
    continuous_pi (fun i => ((continuous_apply i).comp continuous_subtype_val).div_const _)
  have hXt : Measurable[F t] (fun ω => X ω t) := by
    rw [BorelSpace.measurable_eq (α := WPlus n)]
    exact hX t
  exact (h.measurable.comp hXt).stronglyMeasurable

theorem continuous_scaledRow_path (X : Ω → Path (WPlus n)) (ω : Ω) :
    Continuous (fun t => scaledRow (X ω t).1) :=
  continuous_pi fun i => (((continuous_apply i).comp continuous_subtype_val).comp
    (X ω).continuous).div_const _

/-- The edge-scaled coordinate residual agrees at a fixed time with the
canonical local Itô integral along that coordinate's Brownian driver. -/
theorem scaledGLSDE_diagonal_residual
    (θ : ℝ) (Y : Ω → Path (WPlus n)) (hB : isBrownianFamily P F B)
    (hY : ∀ t, @Measurable Ω (WPlus n) (F t) (borel (WPlus n)) (fun ω => Y ω t))
    (hSDE : ∀ i t, TendstoInMeasure P
      (fun m => itoSum (fun r ω => (Y ω r).1 i) (fun r ω => B i ω r) t m) atTop
      (fun ω => (Y ω t).1 i - (Y ω 0).1 i -
        timeIntegral (fun r => glFiniteDrift θ (Y ω r).1 i) t))
    (i : Fin n) (T : Time) :
    let U : Process Ω ℝ := fun t ω => scaledRow (Y ω t).1 i
    let hUa : StronglyAdapted F U := fun t =>
      (continuous_apply i).comp_stronglyMeasurable (stronglyAdapted_scaledRow Y hY t)
    let hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := ae_of_all _ fun ω =>
      (continuous_apply i).comp (continuous_scaledRow_path Y ω)
    (fun ω => U T ω - U 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), glFiniteDrift θ (scaledRow (Y ω r.toNNReal).1) i) =ᵐ[P]
      driverIto hB i U hUa hUc T := by
  dsimp only
  let X : Process Ω (Fin n → ℝ) := fun t ω => scaledRow (Y ω t).1
  let R : Process Ω ℝ := fun t ω => (Y ω t).1 i
  let a : Process Ω ℝ := fun t ω => glFiniteDrift θ (Y ω t).1 i
  have hRa : StronglyAdapted F R := by
    intro t
    have hYt : Measurable[F t] (fun ω => Y ω t) := by
      rw [BorelSpace.measurable_eq (α := WPlus n)]
      exact hY t
    exact (((continuous_apply i).comp continuous_subtype_val).measurable.comp
      hYt).stronglyMeasurable
  let D : Process Ω ℝ := fun t ω => B i ω t
  have hscaled := MatrixBougerol.JointInMeasureConvergence.continuous_comp_tendstoInMeasure
    (fun m => itoSum R D T m)
    (fun ω => R T ω - R 0 ω - timeIntegral (fun r => a r ω) T)
    (fun m => (dyadicSum_measurable hRa (isBrownianFamily_stronglyAdapted hB i) T m).aestronglyMeasurable)
    (hSDE i T) (fun r => (n : ℝ)⁻¹ * r) (continuous_const.mul continuous_id)
  have hdyad : TendstoInMeasure P
      (fun m => itoSum (fun t ω => X t ω i) D T m) atTop
      (fun ω => X T ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (T : ℝ), glFiniteDrift θ (X r.toNNReal ω) i) := by
    apply TendstoInMeasure.congr _ _ hscaled
    · intro m
      apply Eventually.of_forall
      intro ω
      simpa only [X, scaledRow_eq_inv_mul] using congrFun (dyadicSum_mul (K := R) (D := D) T m
        (n : ℝ)⁻¹).symm ω
    · apply Eventually.of_forall
      intro ω
      simp only [X, R, a, glFiniteDrift_scaledRow, scaledRow_eq_inv_mul, timeIntegral,
        intervalIntegral.integral_of_le T.coe_nonneg, integral_const_mul]
      ring
  have hXa := stronglyAdapted_scaledRow Y hY
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    Eventually.of_forall (continuous_scaledRow_path Y)
  exact dyadicItoSum_ae_eq_continuousLocalIto (hB.2.2.1 i) F
    (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
    (fun t ω => X t ω i)
    (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
    (hXc.mono (fun _ hω => (continuous_apply i).comp hω)) T hdyad

/-- Every particle residual of the edge-scaled weak equation agrees at a
fixed time with the sum of the checked local Itô integrals across the
diagonal diffusion matrix, including paths with zero coordinates. -/
theorem scaledGLSDE_residual
    (θ : ℝ) (Y : Ω → Path (WPlus n)) (hB : isBrownianFamily P F B)
    (hY : ∀ t, @Measurable Ω (WPlus n) (F t) (borel (WPlus n)) (fun ω => Y ω t))
    (hSDE : ∀ i t, TendstoInMeasure P
      (fun m => itoSum (fun r ω => (Y ω r).1 i) (fun r ω => B i ω r) t m) atTop
      (fun ω => (Y ω t).1 i - (Y ω 0).1 i -
        timeIntegral (fun r => glFiniteDrift θ (Y ω r).1 i) t))
    (i : Fin n) (T : Time) :
    let X : Process Ω (Fin n → ℝ) := fun t ω => scaledRow (Y ω t).1
    let hXa := stronglyAdapted_scaledRow Y hY
    let hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
      Eventually.of_forall (continuous_scaledRow_path Y)
    (fun ω => X T ω i - X 0 ω i -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), glFiniteDrift θ (X r.toNNReal ω) i) =ᵐ[P]
      (fun ω => ∑ j, driverIto hB j (diagonalDiffusion X i j)
        (diagonalDiffusion_adapted hXa i j) (diagonalDiffusion_continuous hXc i j) T ω) := by
  dsimp only
  let X : Process Ω (Fin n → ℝ) := fun t ω => scaledRow (Y ω t).1
  let hXa := stronglyAdapted_scaledRow Y hY
  let hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    Eventually.of_forall (continuous_scaledRow_path Y)
  have hI := scaledGLSDE_diagonal_residual θ Y hB hY hSDE i T
  have hzero (j : Fin n) : ∀ᵐ ω ∂P, j ≠ i →
      driverIto hB j (diagonalDiffusion X i j) (diagonalDiffusion_adapted hXa i j)
        (diagonalDiffusion_continuous hXc i j) T ω = 0 := by
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have hz := MatrixBougerol.DeterministicExponentialIto.continuousLocalIto_of_zero
      (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j)
      (isBrownianFamily_increment_indep hB j) (diagonalDiffusion X i j)
      (diagonalDiffusion_adapted hXa i j) (diagonalDiffusion_continuous hXc i j)
      (by intro t ω; simp only [diagonalDiffusion, ite_eq_right hj])
    exact hz.mono (fun _ h _ => h T)
  refine hI.trans ?_
  filter_upwards [ae_all_iff.mpr hzero] with ω hω
  change continuousLocalIto _ F _ _ (fun t ω => X t ω i) _ _ T ω =
    ∑ j, driverIto hB j (diagonalDiffusion X i j) (diagonalDiffusion_adapted hXa i j)
      (diagonalDiffusion_continuous hXc i j) T ω
  rw [Finset.sum_eq_single i]
  · have he : diagonalDiffusion X i i = fun t ω => X t ω i := by
      funext t ω
      simp [diagonalDiffusion]
    simp only [driverIto, he]
  · exact fun j _ hj => hω j hj
  · simp

end GLNSpde
