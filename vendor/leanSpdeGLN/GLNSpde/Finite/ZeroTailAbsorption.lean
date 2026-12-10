module

public import GLNSpde.Finite.ZeroTailDrift
public import GLNSpde.Finite.ZeroTailDiscount

/-! A zero terminal block remains zero under every supplied weak finite
particle law of (7) in arXiv:2605.06429v1. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open LaguerreGeneral.Internal MatrixBougerol.LocalFiniteDriverItoSums
open MatrixBougerol.DeterministicExponentialIto

namespace GLNSpde

open Draft

variable {n : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ}
  {B : Fin n → Ω → Path ℝ}

private def tailDiffusion (k : ℕ) (X : Process Ω (Fin n → ℝ)) (j : Fin n) : Process Ω ℝ :=
  fun t ω => if k ≤ j.val then X t ω j else 0

private theorem tailDiffusion_adapted (k : ℕ) (X : Process Ω (Fin n → ℝ))
    (ha : StronglyAdapted F X) (j : Fin n) : StronglyAdapted F (tailDiffusion k X j) := by
  by_cases hj : k ≤ j.val
  · have he : tailDiffusion k X j = fun t ω => X t ω j := by
      funext t ω
      exact ite_eq_left hj
    rw [he]
    exact fun t => (continuous_apply j).comp_stronglyMeasurable (ha t)
  · have he : tailDiffusion k X j = fun _ _ => 0 := by
      funext t ω
      exact ite_eq_right hj
    rw [he]
    exact fun _ => stronglyMeasurable_const

omit [IsProbabilityMeasure P] in
private theorem tailDiffusion_continuous (k : ℕ) (X : Process Ω (Fin n → ℝ))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (j : Fin n) :
    ∀ᵐ ω ∂P, Continuous (fun t => tailDiffusion k X j t ω) := by
  by_cases hj : k ≤ j.val
  · simpa only [tailDiffusion, ite_eq_left hj, Function.comp_def] using
      hc.mono fun _ hc => (continuous_apply j).comp hc
  · simp only [tailDiffusion, ite_eq_right hj, continuous_const, eventually_true]

private theorem driverIto_tail (k : ℕ) (hB : isBrownianFamily P F B)
    (X : Process Ω (Fin n → ℝ)) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (j : Fin n) :
    ∀ᵐ ω ∂P, ∀ t,
      driverIto hB j (tailDiffusion k X j) (tailDiffusion_adapted k X hXa j)
        (tailDiffusion_continuous k X hXc j) t ω =
      if k ≤ j.val then driverIto hB j (fun t ω => X t ω j)
        (fun t => (continuous_apply j).comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (continuous_apply j).comp hc) t ω else 0 := by
  by_cases hj : k ≤ j.val
  · have he : driverIto hB j (tailDiffusion k X j) (tailDiffusion_adapted k X hXa j)
        (tailDiffusion_continuous k X hXc j) =
      driverIto hB j (fun t ω => X t ω j)
        (fun t => (continuous_apply j).comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ hc => (continuous_apply j).comp hc) := by
      unfold driverIto
      apply MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
      funext t ω
      exact ite_eq_left hj
    exact ae_of_all _ fun ω t => by rw [he, ite_eq_left hj]
  · have hz := continuousLocalIto_of_zero (hB.2.2.1 j) F
      (isBrownianFamily_stronglyAdapted hB j) (isBrownianFamily_increment_indep hB j)
      (tailDiffusion k X j) (tailDiffusion_adapted k X hXa j)
      (tailDiffusion_continuous k X hXc j) (fun _ _ => ite_eq_right hj)
    exact hz.mono fun _ hω t => by simpa only [driverIto, ite_eq_right hj] using hω t

private theorem finiteGL_tail_residual (θ : ℝ) (k : ℕ) (Y : Ω → Path (WPlus n))
    (hB : isBrownianFamily P F B)
    (hint : ∀ᵐ ω ∂P, ∀ i t,
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (Y ω r.toNNReal).1 i) volume 0 (t : ℝ))
    (hSDE : ∀ i t, TendstoInMeasure P
      (fun m => itoSum (fun r ω => (Y ω r).1 i) (fun r ω => B i ω r) t m) atTop
      (fun ω => (Y ω t).1 i - (Y ω 0).1 i -
        timeIntegral (fun r => glFiniteDrift θ (Y ω r).1 i) t))
    (X : Process Ω (Fin n → ℝ)) (hX : X = fun t ω => (Y ω t).1)
    (hXa : StronglyAdapted F X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (T : Time) :
    (fun ω => glTailMass k (X T ω) - glTailMass k (X 0 ω) -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i ∈ glTailIndices n k, glFiniteDrift θ (X r.toNNReal ω) i) =ᵐ[P]
      fun ω => ∑ j, driverIto hB j (tailDiffusion k X j) (tailDiffusion_adapted k X hXa j)
        (tailDiffusion_continuous k X hXc j) T ω := by
  have hcoord (i : Fin n) := dyadicItoSum_ae_eq_continuousLocalIto (hB.2.2.1 i) F
    (isBrownianFamily_stronglyAdapted hB i) (isBrownianFamily_increment_indep hB i)
    (fun t ω => X t ω i) (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ hc => (continuous_apply i).comp hc) T (by simpa only [hX] using hSDE i T)
  filter_upwards [hint, ae_all_iff.mpr hcoord, ae_all_iff.mpr (driverIto_tail k hB X hXa hXc)]
    with ω hi hcoordω htail
  have hint' (i : Fin n) : IntegrableOn (fun r : ℝ => glFiniteDrift θ (X r.toNNReal ω) i)
      (Ioc 0 (T : ℝ)) := by
    rw [hX]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (hi i T)
  have hIntegral : (∫ r in Ioc (0 : ℝ) (T : ℝ),
      ∑ i ∈ glTailIndices n k, glFiniteDrift θ (X r.toNNReal ω) i) =
      ∑ i ∈ glTailIndices n k, ∫ r in Ioc (0 : ℝ) (T : ℝ), glFiniteDrift θ (X r.toNNReal ω) i :=
    integral_finsetSum _ fun i _ => hint' i
  rw [hIntegral, glTailMass, glTailMass, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hc (i : Fin n) : X T ω i - X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), glFiniteDrift θ (X r.toNNReal ω) i) =
        driverIto hB i (fun t ω => X t ω i)
          (fun t => (continuous_apply i).comp_stronglyMeasurable (hXa t))
          (hXc.mono fun _ hc => (continuous_apply i).comp hc) T ω := by
    simpa only [hX, timeIntegral, driverIto, intervalIntegral.integral_of_le T.coe_nonneg]
      using hcoordω i
  simp_rw [hc, htail]
  simp only [glTailIndices, Finset.sum_filter]

/-- Every weak law of (7) preserves its initially zero terminal block,
including repeated zero coordinates and arbitrary real drift parameter. -/
theorem finiteGL_zero_tail_absorbing (θ : ℝ) {n : ℕ} (μ : PathLaw (WPlus n))
    (x : WPlus n) (hstart : startsAt μ x)
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => x.1 i) (fun x i => glFiniteDrift θ x.1 i))
    (k : ℕ) (hxzero : ∀ i, k ≤ i.val → x.val i = 0) :
    ∀ᵐ p ∂(μ : Measure (Path (WPlus n))), ∀ t i, k ≤ i.val → (p t).val i = 0 := by
  obtain ⟨Ω, mΩ, P, F, Y, B, hY, hYlaw, hYa, _, hB, hint, hSDE⟩ := hSDE
  let : MeasurableSpace Ω := mΩ
  let X : Process Ω (Fin n → ℝ) := fun t ω => (Y ω t).val
  let S : Process Ω ℝ := fun t ω => glTailMass k (X t ω)
  let b : Process Ω ℝ := fun t ω => ∑ i ∈ glTailIndices n k, glFiniteDrift θ (X t ω) i
  let K (j : Fin n) : Process Ω ℝ := tailDiffusion k X j
  have hXa : StronglyAdapted F X := by
    intro t
    have hYt : Measurable[F t] (fun ω => Y ω t) := by
      rw [BorelSpace.measurable_eq (α := WPlus n)]
      exact hYa t
    exact (measurable_subtype_coe.comp hYt).stronglyMeasurable
  have hXc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => X t ω) :=
    ae_of_all _ fun ω => continuous_subtype_val.comp (Y ω).continuous
  have hSa : StronglyAdapted F S := fun t =>
    Finset.stronglyMeasurable_fun_sum _ fun i _ => (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hSc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => S t ω) :=
    hXc.mono fun _ hc => continuous_finsetSum _ fun i _ => (continuous_apply i).comp hc
  have hb : ∀ᵐ ω ∂(P : Measure Ω), ∀ s t,
      IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t := by
    filter_upwards [hint] with ω hi s t
    have hh := IntervalIntegrable.sum (glTailIndices n k) (fun i _ =>
      intervalIntegrable_timeExtension (g := fun t => glFiniteDrift θ (X t ω) i)
        (fun T : Time => hi i T) s t)
    change IntervalIntegrable (fun r => ∑ i ∈ glTailIndices n k,
      glFiniteDrift θ (X r.toNNReal ω) i) volume s t
    convert hh using 1
    funext r
    exact (Finset.sum_apply (M := fun _ : ℝ => ℝ) r (glTailIndices n k)
      (fun i => fun u => glFiniteDrift θ (X u.toNNReal ω) i)).symm
  have hKa (j : Fin n) : StronglyAdapted F (K j) := tailDiffusion_adapted k X hXa j
  have hKc (j : Fin n) : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => K j t ω) :=
    tailDiffusion_continuous k X hXc j
  have hSI := finiteGL_tail_residual θ k Y hB hint hSDE X rfl hXa hXc
  have hSnonneg : ∀ᵐ ω ∂(P : Measure Ω), ∀ t, 0 ≤ S t ω :=
    ae_of_all _ fun ω t => glTailMass_nonneg k (Y ω t)
  have hYstart : ∀ᵐ ω ∂(P : Measure Ω), Y ω 0 = x := by
    have h : ∀ᵐ p ∂(μ : Measure (Path (WPlus n))), p 0 = x := hstart
    rw [← hYlaw] at h
    exact ae_of_ae_map hY.aemeasurable h
  have hS0 : S 0 =ᵐ[(P : Measure Ω)] 0 := by
    filter_upwards [hYstart] with ω h0
    change glTailMass k (Y ω 0).val = 0
    rw [h0]
    exact (glTailMass_eq_zero_iff k x).mpr hxzero
  have hle : ∀ᵐ ω ∂(P : Measure Ω), ∀ t, b t ω ≤ θ / 2 * S t ω :=
    ae_of_all _ fun ω t => sum_glFiniteDrift_tail_le θ k (Y ω t)
  let C : Ω → Path ℝ := fun ω => ⟨fun t => Real.exp (-(θ / 2) * (t : ℝ)) * ∑ i, X t ω i,
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_subtype_val.comp (Y ω).continuous))⟩
  have hCa (t : Time) : Measurable[F t] (fun ω => C ω t) :=
    (Finset.measurable_sum _ (fun i _ => ((continuous_apply i).comp_stronglyMeasurable (hXa t)).measurable)).const_mul _
  let τ (l : ℕ) (ω : Ω) := amplitudeExit (C ω) l
  have hbound (l : ℕ) : ∃ N : ℕ, ∀ᵐ ω ∂(P : Measure Ω), 0 < τ l ω →
      ∀ j t, t ≤ τ l ω → ‖expScale (-(θ / 2)) (K j) t ω‖ ≤ (N : ℝ) := by
    refine ⟨l, ae_of_all _ fun ω hpos j t ht => ?_⟩
    have hcontrol := amplitudeExit_through (C ω) l hpos ht
    change ‖Real.exp (-(θ / 2) * (t : ℝ)) * (if k ≤ j.val then X t ω j else 0)‖ ≤ (l : ℝ)
    by_cases hj : k ≤ j.val
    · rw [ite_eq_left hj, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) ((Y ω t).property.2 j))]
      have hsingle : X t ω j ≤ ∑ i, X t ω i :=
        Finset.single_le_sum (fun i _ => (Y ω t).property.2 i) (Finset.mem_univ j)
      exact (mul_le_mul_of_nonneg_left hsingle (Real.exp_nonneg _)).trans
        ((Real.le_norm_self _).trans hcontrol)
    · simp [hj]
  have hz := scalarIto_eq_zero_of_nonneg_drift_le (θ / 2) hB S b hSa hSc hb K hKa hKc hSI
    hSnonneg hS0 hle τ (fun l => isStoppingTime_amplitudeExit C hCa l) hbound
    (fun ω t => amplitudeExit_eventually_ge (C ω) t)
  rw [← hYlaw]
  apply (ae_map_iff hY.aemeasurable ?_).mpr
  · filter_upwards [hz] with ω hω t i hi
    exact (glTailMass_eq_zero_iff k (Y ω t)).mp (hω t) i hi
  · apply IsClosed.measurableSet
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_eval_const t))) continuous_const

/-- The zero row supports only the constant path under any supplied weak
finite GL law. -/
theorem finiteGL_zero_start_constant (θ : ℝ) {n : ℕ} (μ : PathLaw (WPlus n))
    (x : WPlus n) (hstart : startsAt μ x)
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => x.1 i) (fun x i => glFiniteDrift θ x.1 i))
    (hxzero : ∀ i, x.val i = 0) :
    ∀ᵐ p ∂(μ : Measure (Path (WPlus n))), p = ContinuousMap.const Time x := by
  filter_upwards [finiteGL_zero_tail_absorbing θ μ x hstart hSDE 0 (fun i _ => hxzero i)] with p hp
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  funext i
  exact (hp t i (Nat.zero_le _)).trans (hxzero i).symm

/-- The law from the zero row is the Dirac probability on its constant
path, conditional only on the supplied weak equation. -/
theorem finiteGL_zero_start_law (θ : ℝ) {n : ℕ} (μ : PathLaw (WPlus n))
    (x : WPlus n) (hstart : startsAt μ x)
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => x.1 i) (fun x i => glFiniteDrift θ x.1 i))
    (hxzero : ∀ i, x.val i = 0) :
    (μ : Measure (Path (WPlus n))) = Measure.dirac (ContinuousMap.const Time x) := by
  have he := finiteGL_zero_start_constant θ μ x hstart hSDE hxzero
  calc
    _ = (μ : Measure (Path (WPlus n))).map id := Measure.map_id.symm
    _ = (μ : Measure (Path (WPlus n))).map (fun _ => ContinuousMap.const Time x) :=
      Measure.map_congr he
    _ = _ := by rw [Measure.map_const, measure_univ, one_smul]

end GLNSpde
