module

public import GLNSpde.Finite.GLSymmetricGenerator
public import GLNSpde.Finite.CollisionOccupation
public import GLNSpde.Entire.GLResidual
public import GLNSpde.Stochastic.LocalItoMartingale
import LaguerreEvolution.Internal.AdaptedTimePrimitive
import MatrixBougerol.GeneralContinuousVectorIto
import MatrixBougerol.DeterministicExponentialIto

/-! Itô and canonical martingale identities for the finite symmetric
generator. The same fixed functional can then be tested on path limits. -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open LaguerreGeneral.Internal
open MatrixBougerol.GeneralContinuousVectorIto MatrixBougerol.LocalFiniteDriverItoSums

namespace GLNSpde

open Draft

variable {n : ℕ} {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time m} {B : Fin n → Ω → Path ℝ}

private theorem diagonalDiffusion_contract (X : Process Ω (Fin n → ℝ))
    (i j : Fin n) (t : Time) (ω : Ω) :
    (∑ k, diagonalDiffusion X i k t ω * diagonalDiffusion X j k t ω) =
      if i = j then (X t ω i) ^ 2 else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · simp [diagonalDiffusion, pow_two]
    · intro k _ hk
      simp [diagonalDiffusion, hk]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst k
      simp [diagonalDiffusion, h]
    · simp [diagonalDiffusion, hk]

private theorem glSymmetricGenerator_integral (θ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (hs : ∀ y (e : Equiv.Perm (Fin n)), f (fun k => y (e k)) = f y)
    (x : Time → Fin n → ℝ) (hxc : Continuous x) (T : Time)
    (hint : ∀ i, IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (x r.toNNReal) i) volume 0 (T : ℝ))
    (hties : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ i j, i ≠ j → x r.toNNReal i = x r.toNNReal j → x r.toNNReal i = 0) :
    timeIntegral (fun r => glSymmetricGenerator θ f (x r)) T =
      (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial f i (x r.toNNReal) *
        glFiniteDrift θ (x r.toNNReal) i) +
      (1 / 2 : ℝ) * ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorSecondPartial f i i (x r.toNNReal) * (x r.toNNReal i)^2 := by
  let s := Ioc (0 : ℝ) (T : ℝ)
  let A (i : Fin n) (r : ℝ) := vectorPartial f i (x r.toNNReal) * glFiniteDrift θ (x r.toNNReal) i
  let H (i : Fin n) (r : ℝ) := vectorSecondPartial f i i (x r.toNNReal) * (x r.toNNReal i)^2
  have hc := hxc.comp continuous_real_toNNReal
  have hA (i : Fin n) : IntegrableOn (A i) s := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    exact (hint i).continuousOn_mul ((vectorPartial_continuous f hf i).comp hc).continuousOn
  have hH (i : Fin n) : IntegrableOn (H i) s :=
    (((vectorSecondPartial_continuous f hf i i).comp hc).mul
      (((continuous_apply i).comp hc).pow 2)).integrableOn_Ioc
  rw [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg]
  change (∫ r in s, glSymmetricGenerator θ f (x r.toNNReal)) =
    (∑ i, ∫ r in s, A i r) + (1 / 2 : ℝ) * ∑ i, ∫ r in s, H i r
  rw [← integral_finsetSum Finset.univ (fun i _ => hA i), ← integral_finsetSum Finset.univ (fun i _ => hH i),
    ← integral_const_mul, ← integral_add (integrable_finsetSum _ fun i _ => hA i)
      ((integrable_finsetSum _ fun i _ => hH i).const_mul _)]
  apply integral_congr_ae
  filter_upwards [hties] with r hr
  rw [glSymmetricGenerator_eq θ f hf hs _ hr, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [A, H, mul_comm (vectorPartial f _ _)]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Read the exact unscaled finite GL residual as the diagonal-driver Itô integral. -/
theorem glFinite_diagonalParticle_residual (θ : ℝ) (Y : Ω → Path (WPlus n))
    (hB : isBrownianFamily P F B)
    (hY : ∀ t, Measurable[F t] (fun ω => Y ω t))
    (hSDE : ∀ i t, TendstoInMeasure P
      (fun k => itoSum (fun r ω => (Y ω r).val i) (fun r ω => B i ω r) t k) atTop
      (fun ω => (Y ω t).val i - (Y ω 0).val i - timeIntegral (fun r => glFiniteDrift θ (Y ω r).val i) t))
    (i : Fin n) (T : Time) :
    let X : Process Ω (Fin n → ℝ) := fun t ω => (Y ω t).val
    let hXa : StronglyAdapted F X := fun t => (measurable_subtype_coe.comp (hY t)).stronglyMeasurable
    let hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := ae_of_all _ fun ω =>
      continuous_subtype_val.comp (Y ω).continuous
    (fun ω => X T ω i - X 0 ω i - ∫ r in Ioc (0 : ℝ) (T : ℝ), glFiniteDrift θ (X r.toNNReal ω) i)
      =ᵐ[P] fun ω => ∑ j, driverIto hB j (diagonalDiffusion X i j)
        (diagonalDiffusion_adapted hXa i j) (diagonalDiffusion_continuous hXc i j) T ω := by
  dsimp only
  let X : Process Ω (Fin n → ℝ) := fun t ω => (Y ω t).val
  have hXa : StronglyAdapted F X := fun t => (measurable_subtype_coe.comp (hY t)).stronglyMeasurable
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := ae_of_all _ fun ω =>
    continuous_subtype_val.comp (Y ω).continuous
  have hI := dyadicItoSum_ae_eq_continuousLocalIto (hB.2.2.1 i) F
    (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
    (fun t ω => X t ω i) (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ hω => (continuous_apply i).comp hω) T (hSDE i T)
  have hzero (j : Fin n) : ∀ᵐ ω ∂P, j ≠ i →
      driverIto hB j (diagonalDiffusion X i j) (diagonalDiffusion_adapted hXa i j)
        (diagonalDiffusion_continuous hXc i j) T ω = 0 := by
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    unfold driverIto
    have hz := MatrixBougerol.DeterministicExponentialIto.continuousLocalIto_of_zero
      (hB.2.2.1 j) F (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j)
      (diagonalDiffusion X i j) (diagonalDiffusion_adapted hXa i j) (diagonalDiffusion_continuous hXc i j)
      (by intro t ω; simp only [diagonalDiffusion, ite_eq_right hj])
    exact hz.mono fun _ h _ => h T
  simp only [timeIntegral, intervalIntegral.integral_of_le T.coe_nonneg] at hI
  refine hI.trans ?_
  filter_upwards [ae_all_iff.mpr hzero] with ω hz
  change continuousLocalIto _ F _ _ (fun t ω => X t ω i) _ _ T ω =
    ∑ j, driverIto hB j (diagonalDiffusion X i j) (diagonalDiffusion_adapted hXa i j)
      (diagonalDiffusion_continuous hXc i j) T ω
  rw [Finset.sum_eq_single i]
  · have he : diagonalDiffusion X i i = fun t ω => X t ω i := by ext; simp [diagonalDiffusion]
    simp only [driverIto, he]
  · exact fun j _ hj => hz j hj
  · simp

set_option backward.isDefEq.respectTransparency true in
/-- Subtract the initial observation and integrated generator from the
continuous observation of a state path. -/
def stateDynkinResidual {S : Type} [TopologicalSpace S] (obs generator : C(S, ℝ)) (p : Path S) : Path ℝ :=
  ⟨fun t : Time => obs (p t) - obs (p (0 : Time)) - timeIntegral (fun r => generator (p r)) t,
    ((obs.continuous.comp p.continuous).sub continuous_const).sub
      ((continuous_path_timeIntegral generator.continuous).comp
        ((continuous_const (y := p)).prodMk continuous_id))⟩

set_option backward.isDefEq.respectTransparency true in
/-- The time-zero-subtracted Dynkin residual for the symmetric finite GL test. -/
def glSymmetricResidual (θ : ℝ) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (p : Path (WPlus n)) : Path ℝ :=
  stateDynkinResidual ⟨fun y : WPlus n => f y.val, hf.continuous.comp continuous_subtype_val⟩
    ⟨fun y : WPlus n => glSymmetricGenerator θ f y.val,
      (continuous_glSymmetricGenerator θ f hf).comp continuous_subtype_val⟩ p

theorem glSymmetricResidual_continuous (θ : ℝ) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (glSymmetricResidual θ f hf) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hObs := hf.continuous.comp (continuous_subtype_val (p := fun x : Fin n → ℝ =>
    Antitone x ∧ ∀ i, 0 ≤ x i))
  have hL := (continuous_glSymmetricGenerator θ f hf).comp (continuous_subtype_val (p := fun x : Fin n → ℝ =>
    Antitone x ∧ ∀ i, 0 ≤ x i))
  exact ((hObs.comp continuous_eval).sub (hObs.comp ((continuous_eval_const 0).comp
    continuous_fst))).sub (continuous_path_timeIntegral hL)

theorem glSymmetricResidual_adapted (θ : ℝ) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (t : Time) :
    Measurable[pathFiltration t] (fun p => glSymmetricResidual θ f hf p t) := by
  let obs (y : WPlus n) := f y.val
  let ℓ (y : WPlus n) := glSymmetricGenerator θ f y.val
  have ho : Continuous obs := hf.continuous.comp continuous_subtype_val
  have hc : Continuous ℓ := (continuous_glSymmetricGenerator θ f hf).comp continuous_subtype_val
  exact ((ho.measurable.comp (pathFiltration_measurable_eval t t le_rfl)).sub
    (ho.measurable.comp (pathFiltration_measurable_eval 0 t (by positivity)))).sub
      (pathFiltration_measurable_timeIntegral hc t)

@[simp] theorem glSymmetricResidual_zero (θ : ℝ) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (p : Path (WPlus n)) : glSymmetricResidual θ f hf p 0 = 0 := by
  change f (p 0).val - f (p 0).val - timeIntegral (fun r => glSymmetricGenerator θ f (p r).val) 0 = 0
  simp [timeIntegral]

private def symmetricGeneratorDiffusion (f : (Fin n → ℝ) → ℝ) (a : Fin n × Fin n)
    (x : Fin n → ℝ) : ℝ :=
  vectorPartial f a.1 x * (if a.2 = a.1 then x a.1 else 0)

private theorem continuous_symmetricGeneratorDiffusion (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (a : Fin n × Fin n) : Continuous (symmetricGeneratorDiffusion f a) := by
  apply Continuous.mul (vectorPartial_continuous f hf a.1)
  by_cases h : a.2 = a.1
  · simpa only [ite_eq_left h] using (continuous_apply a.1 : Continuous (fun x : Fin n → ℝ => x a.1))
  · simpa only [ite_eq_right h] using (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℝ)))

/-- Every actual weak finite solution of (7) satisfies the canonical
Dynkin local martingale for every compactly supported symmetric C² test. -/
theorem finiteGL_glSymmetricResidual_isLocalMartingale (θ : ℝ) (μ : PathLaw (WPlus n))
    (hSDE : solvesSDE μ (fun x i => x.val i) (fun x i => x.val i) (fun x i => glFiniteDrift θ x.val i))
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : ∀ y (e : Equiv.Perm (Fin n)), f (fun k => y (e k)) = f y) :
    isLocalMartingale (μ : Measure (Path (WPlus n))) pathFiltration
      (fun t p => glSymmetricResidual θ f hf p t) := by
  obtain ⟨Ω, m, P, F, Y, B, hY, hμ, hYa, _, hB, hint, hSDE⟩ := hSDE
  let : MeasurableSpace Ω := m
  let X : Process Ω (Fin n → ℝ) := fun t ω => (Y ω t).val
  have hYa' (t : Time) : Measurable[F t] (fun ω => Y ω t) := by
    rw [BorelSpace.measurable_eq (α := WPlus n)]
    exact hYa t
  have hXa : StronglyAdapted F X := fun t => (measurable_subtype_coe.comp (hYa' t)).stronglyMeasurable
  have hXc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => X t ω) := ae_of_all _ fun ω =>
    continuous_subtype_val.comp (Y ω).continuous
  have hb (i : Fin n) : ∀ᵐ ω ∂(P : Measure Ω), ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (X r.toNNReal ω) i) volume s t := by
    filter_upwards [hint] with ω hω s t
    exact (hω i s).symm.trans (hω i t)
  have hXI := glFinite_diagonalParticle_residual θ Y hB hYa' hSDE
  let K (a : Fin n × Fin n) : Process Ω ℝ := fun t ω => symmetricGeneratorDiffusion f a (X t ω)
  have hKa (a : Fin n × Fin n) : StronglyAdapted F (K a) := fun t =>
    (continuous_symmetricGeneratorDiffusion f hf a).comp_stronglyMeasurable (hXa t)
  have hKc (a : Fin n × Fin n) : ∀ᵐ ω ∂(P : Measure Ω), Continuous fun t => K a t ω :=
    hXc.mono fun _ h => (continuous_symmetricGeneratorDiffusion f hf a).comp h
  have hEq (T : Time) : (fun ω => glSymmetricResidual θ f hf (Y ω) T) =ᵐ[(P : Measure Ω)]
      fun ω => ∑ a, driverIto hB a.2 (K a) (hKa a) (hKc a) T ω := by
    have h := continuous_vector_ito_C2_fixedTime (fun j t ω => B j ω t) hB.2.2.1 F
      (isBrownianFamily_stronglyAdapted hB) (isBrownianFamily_increment_indep hB)
      (fun _ _ h s t _ => isBrownianFamily_cross_increment_indep hB h s t)
      (fun i j _ => isBrownianFamily_joint_increment_indep hB i j)
      X (fun t ω => glFiniteDrift θ (X t ω)) (diagonalDiffusion X) hXa hXc hb
      (diagonalDiffusion_adapted hXa) (diagonalDiffusion_continuous hXc) hXI f hf T
    have ht := finiteGL_nonzero_ties_time_null hB θ X hXa hXc hb hXI T
    have hi (a : Fin n × Fin n) : partialIto (hB.2.2.1 a.2) F
        (isBrownianFamily_stronglyAdapted hB a.2) (isBrownianFamily_increment_indep hB a.2)
        X hXa hXc (diagonalDiffusion X a.1 a.2) (diagonalDiffusion_adapted hXa a.1 a.2)
        (diagonalDiffusion_continuous hXc a.1 a.2) f hf a.1 = driverIto hB a.2 (K a) (hKa a) (hKc a) := by
      unfold partialIto weightedLocalIto driverIto
      apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
      rfl
    filter_upwards [h, ht, hXc, hint] with ω hω hties hcont hInt
    have hdrift := glSymmetricGenerator_integral θ f hf hs (fun t => X t ω) hcont T
      (fun i => hInt i T) hties
    simp only [diagonalDiffusion_contract] at hω
    have hH (i : Fin n) : (∑ j, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        vectorSecondPartial f i j (X r.toNNReal ω) * (if i = j then (X r.toNNReal ω i) ^ 2 else 0)) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorSecondPartial f i i (X r.toNNReal ω) * (X r.toNNReal ω i)^2 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    simp only [hH] at hω
    rw [Fintype.sum_prod_type]
    let I (i j : Fin n) := partialIto (hB.2.2.1 j) F
      (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j)
      X hXa hXc (diagonalDiffusion X i j) (diagonalDiffusion_adapted hXa i j)
      (diagonalDiffusion_continuous hXc i j) f hf i
    have hsum : (∑ i, ∑ j, I i j T ω) =
        ∑ i, ∑ j, driverIto hB j (K (i, j)) (hKa (i, j)) (hKc (i, j)) T ω := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun H : Process Ω ℝ => H T ω) (hi (i, j))
    rw [← hsum]
    change f (X T ω) - f (X 0 ω) - timeIntegral (fun r => glSymmetricGenerator θ f (X r ω)) T = _
    rw [hdrift]
    linarith only [hω]
  have hbound (k : ℕ) : ∃ N : ℕ, ∀ᵐ ω ∂(P : Measure Ω), 0 < (k : Time) →
      ∀ a t, t ≤ (k : Time) → ‖K a t ω‖ ≤ (N : ℝ) := by
    have hcs (a : Fin n × Fin n) : HasCompactSupport (symmetricGeneratorDiffusion f a) :=
      (hc.fderiv_apply ℝ (Pi.single a.1 1)).mul_right
    choose C hC using fun a => (hcs a).exists_bound_of_continuous (continuous_symmetricGeneratorDiffusion f hf a)
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ a, |C a|)
    refine ⟨N, ae_of_all _ fun ω _ a t _ => ?_⟩
    exact (hC a (X t ω)).trans ((le_abs_self (C a)).trans
      ((Finset.single_le_sum (fun a _ => abs_nonneg (C a)) (Finset.mem_univ a)).trans hN))
  rw [← hμ]
  exact isLocalMartingale_map_of_finite_ito hY (pathFiltration_comap_le F Y hYa') hB Prod.snd K hKa hKc
    (fun t p => glSymmetricResidual θ f hf p t) (fun t => (glSymmetricResidual_adapted θ f hf t).stronglyMeasurable)
    (fun p => (glSymmetricResidual θ f hf p).continuous) (glSymmetricResidual_zero θ f hf) hEq
    (fun k _ => (k : Time)) (fun k => isStoppingTime_const _ (k : Time))
    (fun _ a b hab => by change (a : Time) ≤ (b : Time); exact_mod_cast hab)
    (fun _ k => eventually_atTop.mpr ⟨k, fun j hj => by exact_mod_cast hj⟩) hbound

end GLNSpde
