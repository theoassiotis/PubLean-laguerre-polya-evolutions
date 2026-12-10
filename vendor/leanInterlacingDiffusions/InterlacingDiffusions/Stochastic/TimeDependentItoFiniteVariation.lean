module
public import InterlacingDiffusions.Stochastic.VectorItoFiniteVariation
import Mathlib.Tactic

/-! Bounded time-dependent Itô calculus via an actual deterministic time coordinate.
The spatial canonical covariance assembly is reused from the bundled
LaguerreEvolution library and its finite-variation adapter.
No Brownian driver is introduced for physical time. The globally C² augmented
test hypothesis is an intermediate stronger regularity assumption. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Actual augmented state: deterministic physical time and spatial coordinates. -/
def timeSpaceState {Ω ι : Type*} (X : ℝ≥0 → Ω → ι → ℝ)
    (t : ℝ≥0) (ω : Ω) : (Unit ⊕ ι) → ℝ :=
  Sum.elim (fun _ => (t : ℝ)) (X t ω)

@[simp] theorem timeSpaceState_time {Ω ι : Type*} (X : ℝ≥0 → Ω → ι → ℝ)
    (t : ℝ≥0) (ω : Ω) : timeSpaceState X t ω (Sum.inl ()) = (t : ℝ) := rfl

@[simp] theorem timeSpaceState_space {Ω ι : Type*} (X : ℝ≥0 → Ω → ι → ℝ)
    (t : ℝ≥0) (ω : Ω) (i : ι) : timeSpaceState X t ω (Sum.inr i) = X t ω i := rfl

theorem timeSpaceState_stronglyAdapted {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ι → ℝ)
    (hXa : StronglyAdapted ℱ X) : StronglyAdapted ℱ (timeSpaceState X) := by
  intro t
  have hc : Continuous (fun x : ι → ℝ => Sum.elim (fun _ : Unit => (t : ℝ)) x) := by
    apply continuous_pi
    intro j
    cases j with
    | inl u => exact continuous_const
    | inr i => exact continuous_apply i
  exact hc.comp_stronglyMeasurable (hXa t)

theorem timeSpaceState_continuous {Ω ι : Type*} (X : ℝ≥0 → Ω → ι → ℝ)
    (ω : Ω) (hXc : Continuous (fun t => X t ω)) :
    Continuous (fun t => timeSpaceState X t ω) := by
  apply continuous_pi
  intro j
  cases j with
  | inl u => exact NNReal.continuous_coe
  | inr i => exact (continuous_apply i).comp hXc

/-- A bounded weight cannot turn the deterministic time/continuous-path mesh
cross increments into a second-order term. The estimate uses actual BV variation. -/
theorem weighted_time_cross_uniformIto_tendsto (g : ℝ≥0 → ℝ) (T : ℝ≥0)
    (hg : ContinuousOn g (Icc 0 T)) (w : ℕ → ℕ → ℝ) (C : ℝ≥0)
    (hw : ∀ n i, i < n + 1 → |w n i| ≤ (C : ℝ)) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), w n i *
      (((uniformItoTime T n (i + 1) : ℝ) - (uniformItoTime T n i : ℝ)) *
        (g (uniformItoTime T n (i + 1)) - g (uniformItoTime T n i))))
      atTop (𝓝 0) := by
  have hm : Monotone (fun t : ℝ≥0 => (t : ℝ)) := fun _ _ h => h
  have hb := (hm.monotoneOn (s := univ)).locallyBoundedVariationOn
    0 T (mem_univ _) (mem_univ _)
  simp only [univ_inter] at hb
  have h := Reflection.tendsto_uniformCrossSum_zero hb hg
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    (strictMono_nat_of_lt_succ (fun n => by omega)).tendsto_atTop
  have hz : Tendsto (fun n => (C : ℝ) *
      Reflection.uniformCrossSum (fun t : ℝ≥0 => (t : ℝ)) g T (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (h.comp hs).const_mul (C : ℝ)
  apply squeeze_zero_norm (fun n => ?_) hz
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), |w n i *
        (((uniformItoTime T n (i + 1) : ℝ) - (uniformItoTime T n i : ℝ)) *
          (g (uniformItoTime T n (i + 1)) - g (uniformItoTime T n i)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (C : ℝ) *
        |((uniformItoTime T n (i + 1) : ℝ) - (uniformItoTime T n i : ℝ)) *
          (g (uniformItoTime T n (i + 1)) - g (uniformItoTime T n i))| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hw n i (Finset.mem_range.mp hi)) (abs_nonneg _)
    _ = _ := by
      simp only [Reflection.uniformCrossSum, uniformItoTime_eq_uniformTime, Finset.mul_sum]

theorem time_uniformIto_square_tendsto (T : ℝ≥0) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n + 1),
      ((uniformItoTime T n (i + 1) : ℝ) - (uniformItoTime T n i : ℝ)) ^ 2)
      atTop (𝓝 0) := by
  simpa only [one_mul, pow_two] using
    weighted_time_cross_uniformIto_tendsto (fun t : ℝ≥0 => (t : ℝ)) T
      NNReal.continuous_coe.continuousOn (fun _ _ => 1) 1 (fun _ _ _ => by simp)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem timeDependent_ito_C2_bounded_finiteVariation_fixedTime {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (C : ι → ℝ≥0)
    (hKb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ (C i : ℝ))
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hkL0 : ∀ i, ∀ᵐ ω ∂P, kL i ω 0 = 0)
    (hkU0 : ∀ i, ∀ᵐ ω ∂P, kU i ω 0 = 0)
    (hRa : ∀ i, StronglyAdapted ℱ (fun t ω => kL i ω t - kU i ω t))
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        (fun ω => X S ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) - (kL i ω S - kU i ω S)) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (F : ((Unit ⊕ ι) → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ᵐ ω ∂P, ∀ t i, ‖vectorPartial F i (timeSpaceState X t ω)‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ᵐ ω ∂P, ∀ t i j, ‖vectorSecondPartial F i j (timeSpaceState X t ω)‖ ≤ (C₂ : ℝ)) (T : ℝ≥0) :
    ∃ H : ι → predictableL2Closure ℱ P,
      (∀ i, ((H i).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => vectorPartial F (Sum.inr i) (timeSpaceState X t ω) * K t ω i) T) ∧
      (fun ω => F (timeSpaceState X T ω) - F (timeSpaceState X 0 ω)) =ᵐ[P] fun ω =>
        (∑ i, itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H i) ω) +
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorPartial F (Sum.inl ()) (timeSpaceState X r.toNNReal ω)) +
        (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), vectorPartial F (Sum.inr i) (timeSpaceState X r.toNNReal ω) * a r.toNNReal ω i) +
        (∑ i, ((∫ t in Icc (0 : ℝ≥0) T, vectorPartial F (Sum.inr i) (timeSpaceState X t ω) ∂(kL i ω).measure) -
          (∫ t in Icc (0 : ℝ≥0) T, vectorPartial F (Sum.inr i) (timeSpaceState X t ω) ∂(kU i ω).measure))) +
        (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ),
          vectorSecondPartial F (Sum.inr i) (Sum.inr i) (timeSpaceState X r.toNNReal ω) * K r.toNNReal ω i ^ 2)
 := by
  classical
  let V := timeSpaceState X
  have hVa : StronglyAdapted ℱ V := timeSpaceState_stronglyAdapted ℱ X hXa
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) :=
    hXc.mono fun ω h => timeSpaceState_continuous X ω h
  let A : ι → ℝ≥0 → Ω → ℝ := fun i t ω => timeIntegralPrimitive (fun r : ℝ => a r.toNNReal ω i) t + (kL i ω t - kU i ω t)
  let M : ι → ℝ≥0 → Ω → ℝ := fun i t ω => X t ω i - X 0 ω i - A i t ω
  have hMI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        M i S =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    intro i S
    obtain ⟨H, hH, hM⟩ := hXI i S
    refine ⟨H, hH, ?_⟩
    simpa only [M, A, timeIntegralPrimitive, sub_add_eq_sub_sub] using hM
  let L : ι → ℝ≥0 → Ω → ℝ := fun i t ω => vectorPartial F (Sum.inr i) (V t ω)
  let W : ι → ι → ℝ≥0 → Ω → ℝ := fun i j t ω => vectorSecondPartial F (Sum.inr i) (Sum.inr j) (V t ω)
  have hLa (i) : StronglyAdapted ℱ (L i) := fun t => (vectorPartial_continuous F hF (Sum.inr i)).comp_stronglyMeasurable (hVa t)
  have hWa (i j) : StronglyAdapted ℱ (W i j) := fun t => (vectorSecondPartial_continuous F hF (Sum.inr i) (Sum.inr j)).comp_stronglyMeasurable (hVa t)
  have hLc (i) : ∀ᵐ ω ∂P, Continuous (fun t => L i t ω) := hVc.mono fun _ hc => (vectorPartial_continuous F hF (Sum.inr i)).comp hc
  have hWc (i j) : ∀ᵐ ω ∂P, Continuous (fun t => W i j t ω) := hVc.mono fun _ hc => (vectorSecondPartial_continuous F hF (Sum.inr i) (Sum.inr j)).comp hc
  have hLb (i) : ∀ᵐ ω ∂P, ∀ t, ‖L i t ω‖ ≤ (C₁ : ℝ) := h₁.mono fun _ hb t => hb t (Sum.inr i)
  have hWb (i j) : ∀ᵐ ω ∂P, ∀ t, ‖W i j t ω‖ ≤ (C₂ : ℝ) := h₂.mono fun _ hb t => hb t (Sum.inr i) (Sum.inr j)
  have hXi (i) : StronglyAdapted ℱ (fun t ω => X t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  let S : ι → ℕ → Ω → ℝ := fun i n ω => ∑ k ∈ Finset.range (n + 1), L i (uniformItoTime T n k) ω *
    (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i)
  have hSi (i) := bounded_ito_fv_process_weighted_sum_tendsto (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
    (fun t ω => X t ω i) (fun t ω => a t ω i) (L i) (fun t ω => K t ω i)
    (hXi i) (ha i) (hLa i) (hKa i) (hLc i) (hKc i) C₁ (C i) T (hLb i) (hKb i) (kL i) (kU i) (hkL i) (hkU i) (hXI i)
  choose H hH hS using hSi
  let I := fun i => itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H i)
  let D := fun i ω => (∫ r in Ioc (0 : ℝ) (T : ℝ), L i r.toNNReal ω * a r.toNNReal ω i) +
    ((∫ t in Icc (0 : ℝ≥0) T, L i t ω ∂(kL i ω).measure) -
      (∫ t in Icc (0 : ℝ≥0) T, L i t ω ∂(kU i ω).measure))
  let Z := fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), W i i r.toNNReal ω * K r.toNNReal ω i ^ 2
  have hXm (i t) : StronglyMeasurable (fun ω => X t ω i) := (hXi i t).mono (ℱ.le t)
  have hSm (i n) : StronglyMeasurable (S i n) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact ((hLa i _).mono (ℱ.le _)).mul ((hXm i _).sub (hXm i _))
  have hST := finite_sum_tendstoInMeasure Finset.univ S (fun i ω => I i ω + D i ω)
    (fun i _ n => (hSm i n).aestronglyMeasurable) (fun i _ => by simpa only [D, I, add_assoc] using hS i)
  let da : ι → ℕ → ℕ → Ω → ℝ := fun i n k ω => A i (uniformItoTime T n (k + 1)) ω - A i (uniformItoTime T n k) ω
  let dm : ι → ℕ → ℕ → Ω → ℝ := fun i n k ω => M i (uniformItoTime T n (k + 1)) ω - M i (uniformItoTime T n k) ω
  have hinc (i n k ω) : da i n k ω + dm i n k ω =
      X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i := by
    dsimp only [da, dm, M]
    ring
  let Var := fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω i ^ 2
  have hQM (i) : TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1), dm i n k ω ^ 2) atTop (Var i) :=
    bounded_ito_quadratic_variation_of_terminal (hB i) ℱ (hBa i) (hind i)
      (fun t ω => K t ω i) (hKa i) (hKc i) (C i) (hKb i) (M i) (hMI i) T
  have hQA (i) : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), da i n k ω ^ 2) atTop (nhds 0) :=
    by
      filter_upwards [ha i, hkL i, hkU i] with ω haω hkLω hkUω
      exact timePrimitive_add_stieltjesNet_uniformIto_square_tendsto
        (fun r : ℝ => a r.toNNReal ω i) haω (kL i ω) (kU i ω) hkLω hkUω T
  let Q : ι → ι → ℕ → Ω → ℝ := fun i j n ω => ∑ k ∈ Finset.range (n + 1), W i j (uniformItoTime T n k) ω *
    ((X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) *
      (X (uniformItoTime T n (k + 1)) ω j - X (uniformItoTime T n k) ω j))
  have hQm (i j n) : StronglyMeasurable (Q i j n) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact ((hWa i j _).mono (ℱ.le _)).mul (((hXm i _).sub (hXm i _)).mul ((hXm j _).sub (hXm j _)))
  have hQref (i j) : TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1),
      W i j (uniformItoTime T n k) ω * (dm i n k ω * dm j n k ω)) atTop (fun ω => if j = i then Z i ω else 0) := by
    by_cases heq : j = i
    · subst j
      simpa only [ite_true, Z, dm, pow_two] using bounded_ito_weighted_quadratic_tendsto (hB i) ℱ (hBa i) (hind i)
        (W i i) (fun t ω => K t ω i) (hWa i i) (hKa i) (hWc i i) (hKc i) C₂ (C i) T
        (hWb i i) (hKb i) (M i) (hMI i)
    · simpa only [heq, ite_false] using (bounded_ito_weighted_cross_limits (hB i) (hB j) ℱ (hBa i) (hBa j)
        (hind i) (hind j) (hcross i j (Ne.symm heq)) (hjoint i j (Ne.symm heq))
        (fun t ω => K t ω i) (fun t ω => K t ω j) (hKa i) (hKa j) (hKc i) (hKc j)
        (C i) (C j) (hKb i) (hKb j) (M i) (M j) (hMI i) (hMI j) T
        (fun n k => W i j (uniformItoTime T n k)) (fun _ _ => hWa i j _) C₂
        (fun _ _ => (hWb i j).mono fun _ hb => hb _)).2
  have hQij (i j) : TendstoInMeasure P (Q i j) atTop (fun ω => if j = i then Z i ω else 0) := by
    have ht := weighted_bilinear_perturbation_inMeasure (da i) (da j) (dm i) (dm j)
      (fun n k => W i j (uniformItoTime T n k)) (fun n => n + 1) C₂
      ((hWb i j).mono fun ω hb n k _ => by simpa only [Real.norm_eq_abs] using hb (uniformItoTime T n k))
      (hQA i) (hQA j) (Var i) (Var j) (fun ω => if j = i then Z i ω else 0) (hQM i) (hQM j) (hQref i j)
      (fun n => by simpa only [hinc] using (hQm i j n).aestronglyMeasurable)
    simpa only [hinc] using ht
  let QR := fun i n ω => ∑ j, Q i j n ω
  have hQRm (i n) : StronglyMeasurable (QR i n) :=
    Finset.stronglyMeasurable_fun_sum _ (fun j _ => hQm i j n)
  have hQR (i) : TendstoInMeasure P (QR i) atTop (Z i) := by
    have h := finite_sum_tendstoInMeasure Finset.univ (Q i) (fun j ω => if j = i then Z i ω else 0)
      (fun j _ n => (hQm i j n).aestronglyMeasurable) (fun j _ => hQij i j)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  have hQT := finite_sum_tendstoInMeasure Finset.univ QR Z
    (fun i _ n => (hQRm i n).aestronglyMeasurable) (fun i _ => hQR i)
  have hVm (t : ℝ≥0) : StronglyMeasurable (V t) := (hVa t).mono (ℱ.le t)
  let QT := fun (j : Unit ⊕ ι) n ω => brownianQuadraticSum (fun t ω => V t ω j)
    (uniformItoTime T n) (n + 1) ω
  let ZT : (Unit ⊕ ι) → Ω → ℝ := Sum.elim (fun _ _ => 0)
    (fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω i ^ 2)
  have hQTi (j : Unit ⊕ ι) : TendstoInMeasure P (QT j) atTop (ZT j) := by
    cases j with
    | inl u =>
      cases u
      change TendstoInMeasure P (fun n (_ : Ω) => ∑ k ∈ Finset.range (n + 1),
        ((uniformItoTime T n (k + 1) : ℝ) - (uniformItoTime T n k : ℝ)) ^ 2) atTop (fun _ => 0)
      exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Filter.Eventually.of_forall fun ω => time_uniformIto_square_tendsto T)
    | inr i =>
      exact bounded_ito_fv_process_quadratic_tendsto (hB i) ℱ (hBa i) (hind i)
        (fun t ω => X t ω i) (fun t ω => a t ω i) (fun t ω => K t ω i)
        (hXi i) (ha i) (hKa i) (hKc i) (C i) (hKb i)
        (kL i) (kU i) (hkL i) (hkU i) (hXI i) T
  have hQTm (j n) : AEStronglyMeasurable (QT j n) P := by
    apply StronglyMeasurable.aestronglyMeasurable
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact (((continuous_apply j).comp_stronglyMeasurable (hVm _)).sub
      ((continuous_apply j).comp_stronglyMeasurable (hVm _))).pow 2
  have hQTotal := finite_sum_tendstoInMeasure Finset.univ QT ZT
    (fun j _ n => hQTm j n) (fun j _ => hQTi j)
  have hRT : TendstoInMeasure P (fun n ω => vectorTaylorSum F
      (fun k => V (uniformItoTime T n k) ω) (n + 1)) atTop (fun _ => 0) := by
    apply vector_taylor_remainder_tendstoInMeasure V hVm hVc F hF T (fun ω => ∑ j, ZT j ω)
    have he : (fun n ω => ∑ j, QT j n ω) = (fun n ω => ∑ k ∈ Finset.range (n + 1),
        ∑ j, (V (uniformItoTime T n (k + 1)) ω j - V (uniformItoTime T n k) ω j) ^ 2) := by
      funext n ω
      exact Finset.sum_comm
    rw [he] at hQTotal
    exact hQTotal
  let LT := fun t ω => vectorPartial F (Sum.inl ()) (V t ω)
  let ST := uniformTimeWeightSum LT T
  let DT := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), LT r.toNNReal ω
  have hSTime : ∀ᵐ ω ∂P, Tendsto (fun n => ST n ω) atTop (𝓝 (DT ω)) := by
    filter_upwards [hVc] with ω hv
    exact uniformTimeWeightSum_tendsto LT T ω ((vectorPartial_continuous F hF (Sum.inl ())).comp hv)
  let WW := fun (i j : Unit ⊕ ι) t ω => vectorSecondPartial F i j (V t ω)
  let dt := fun n k => (uniformItoTime T n (k + 1) : ℝ) - uniformItoTime T n k
  let dx := fun i n k ω => X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i
  let E := fun n ω =>
    (∑ k ∈ Finset.range (n + 1), WW (Sum.inl ()) (Sum.inl ()) (uniformItoTime T n k) ω * (dt n k * dt n k)) +
    (∑ i, ∑ k ∈ Finset.range (n + 1), WW (Sum.inl ()) (Sum.inr i) (uniformItoTime T n k) ω * (dt n k * dx i n k ω)) +
    (∑ i, ∑ k ∈ Finset.range (n + 1), WW (Sum.inr i) (Sum.inl ()) (uniformItoTime T n k) ω * (dt n k * dx i n k ω))
  have hE : ∀ᵐ ω ∂P, Tendsto (fun n => E n ω) atTop (𝓝 0) := by
    filter_upwards [hXc, h₂] with ω hx hb
    have hw (i j : Unit ⊕ ι) (n k : ℕ) : |WW i j (uniformItoTime T n k) ω| ≤ (C₂ : ℝ) := by
      simpa only [WW, V, Real.norm_eq_abs] using hb (uniformItoTime T n k) i j
    have h00 := weighted_time_cross_uniformIto_tendsto (fun t : ℝ≥0 => (t : ℝ)) T
      NNReal.continuous_coe.continuousOn
      (fun n k => WW (Sum.inl ()) (Sum.inl ()) (uniformItoTime T n k) ω) C₂
      (fun n k _ => hw _ _ n k)
    have h0i (i : ι) := weighted_time_cross_uniformIto_tendsto (fun t => X t ω i) T
      (((continuous_apply i).comp hx).continuousOn)
      (fun n k => WW (Sum.inl ()) (Sum.inr i) (uniformItoTime T n k) ω) C₂
      (fun n k _ => hw _ _ n k)
    have hi0 (i : ι) := weighted_time_cross_uniformIto_tendsto (fun t => X t ω i) T
      (((continuous_apply i).comp hx).continuousOn)
      (fun n k => WW (Sum.inr i) (Sum.inl ()) (uniformItoTime T n k) ω) C₂
      (fun n k _ => hw _ _ n k)
    have h0s := tendsto_finsetSum Finset.univ (fun i _ => h0i i)
    have hs0 := tendsto_finsetSum Finset.univ (fun i _ => hi0 i)
    simpa only [E, dt, dx, Finset.sum_const_zero, add_zero] using (h00.add h0s).add hs0
  obtain ⟨φ, hφ, hSa⟩ := hST.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hQa⟩ := (hQT.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨χ, hχ, hRemAE⟩ := (hRT.comp (hφ.comp hψ).tendsto_atTop).exists_seq_tendsto_ae
  let ns := (φ ∘ ψ) ∘ χ
  refine ⟨H, hH, ?_⟩
  filter_upwards [hSa, hQa, hRemAE, hSTime, hE] with ω hSω hQω hRω hTω hEω
  have hS' := hSω.comp (hψ.comp hχ).tendsto_atTop
  have hQ' := hQω.comp hχ.tendsto_atTop
  have hT' := hTω.comp ((hφ.comp hψ).comp hχ).tendsto_atTop
  have hE' := hEω.comp ((hφ.comp hψ).comp hχ).tendsto_atTop
  have heq (n) : F (V T ω) - F (V 0 ω) = (∑ i, S i n ω) + ST n ω +
      (1 / 2 : ℝ) * ((∑ i, QR i n ω) + E n ω) +
        vectorTaylorSum F (fun k => V (uniformItoTime T n k) ω) (n + 1) := by
    have ht := finite_vector_taylor_mesh_identity F (fun k => V (uniformItoTime T n k) ω) (n + 1)
    rw [uniformItoTime_last, uniformItoTime_zero] at ht
    have hs : (∑ k ∈ Finset.range (n + 1), ∑ i : Unit ⊕ ι,
        (V (uniformItoTime T n (k + 1)) ω i - V (uniformItoTime T n k) ω i) *
          fderiv ℝ F (V (uniformItoTime T n k) ω) (Pi.single i 1)) =
        (∑ i, S i n ω) + ST n ω := by
      rw [Finset.sum_comm]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [S, L, ST, LT, uniformTimeWeightSum, vectorPartial, V, timeSpaceState,
        Sum.elim_inl, Sum.elim_inr]
      simp only [mul_comm]
      ring
    have hq : (∑ k ∈ Finset.range (n + 1), ∑ i : Unit ⊕ ι, ∑ j : Unit ⊕ ι,
        (V (uniformItoTime T n (k + 1)) ω i - V (uniformItoTime T n k) ω i) *
          (V (uniformItoTime T n (k + 1)) ω j - V (uniformItoTime T n k) ω j) *
            fderiv ℝ (fderiv ℝ F) (V (uniformItoTime T n k) ω) (Pi.single i 1) (Pi.single j 1)) =
        (∑ i, QR i n ω) + E n ω := by
      calc
        _ = ∑ i : Unit ⊕ ι, ∑ j : Unit ⊕ ι, ∑ k ∈ Finset.range (n + 1),
            (V (uniformItoTime T n (k + 1)) ω i - V (uniformItoTime T n k) ω i) *
              (V (uniformItoTime T n (k + 1)) ω j - V (uniformItoTime T n k) ω j) *
                fderiv ℝ (fderiv ℝ F) (V (uniformItoTime T n k) ω) (Pi.single i 1) (Pi.single j 1) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = _ := by
          simp only [Fintype.sum_sum_type, Fintype.sum_unique, Finset.sum_add_distrib]
          simp only [QR, Q, W, E, dt, dx, WW, vectorSecondPartial, V, timeSpaceState,
            Sum.elim_inl, Sum.elim_inr]
          simp only [mul_comm, mul_assoc]
          ring
    rw [hs, hq] at ht
    exact ht
  have hlim := ((hS'.add hT').add ((hQ'.add hE').const_mul (1 / 2 : ℝ))).add hRω
  have hc : Tendsto (fun _ : ℕ => F (V T ω) - F (V 0 ω)) atTop
      (nhds ((∑ i, I i ω) + (∑ i, D i ω) + DT ω + (1 / 2 : ℝ) * ∑ i, Z i ω)) := by
    have h := hlim.congr' (Filter.Eventually.of_forall fun n => (heq (ns n)).symm)
    simpa only [add_zero, Finset.sum_add_distrib] using h
  have hfinal := tendsto_nhds_unique tendsto_const_nhds hc
  simp only [I, D, DT, LT, Z, L, W, V, Finset.sum_add_distrib] at hfinal
  linarith only [hfinal]

end InterlacingDiffusions.Stochastic
