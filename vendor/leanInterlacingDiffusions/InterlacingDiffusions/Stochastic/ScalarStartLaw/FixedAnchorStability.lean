module

public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.GlobalScalarProducer
public import MatrixBougerol.GeneralSDEInitialStabilitySource

/-! Scalar initial-state stability on a common Brownian basis. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.GeneralSDEInitialStability MatrixBougerol.L2PicardMomentProfile

namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

/-- With a single Lipschitz diffusion coefficient and shared Brownian input,
deterministic starts approaching (x) give convergence in probability at
each deterministic time. The estimate uses the actual canonical equations. -/
theorem globalScalarSolutions_tendstoInMeasure_of_start
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ : ℝ → ℝ} {L : ℝ≥0} (hσ : LipschitzWith L σ)
    (Z : ∀ x : ℝ, GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous x)
    {xs : ℕ → ℝ} {x : ℝ} (hx : Tendsto xs atTop (𝓝 x)) (t : ℝ≥0) :
    TendstoInMeasure P (fun n => (Z (xs n)).path t) atTop ((Z x).path t) := by
  let σV := fun z : Fin 1 → ℝ => fun _ _ : Fin 1 => σ (z 0)
  let ZV := fun y : ℝ => fun s ω => fun _ : Fin 1 => (Z y).path s ω
  have heval : LipschitzWith 1 (fun z : Fin 1 → ℝ => z 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [dist_eq_norm, Pi.sub_apply, NNReal.coe_one, one_mul] using
      norm_le_pi_norm (z - w) 0
  have hσV : ∀ i j, LipschitzWith L (fun z => σV z i j) := fun _ _ => by
    simpa only [σV, Function.comp_def, mul_one] using hσ.comp heval
  have hZa (y : ℝ) : StronglyAdapted ℱ (ZV y) := fun s =>
    (continuous_pi fun _ : Fin 1 => (continuous_id : Continuous (fun r : ℝ => r))).comp_stronglyMeasurable ((Z y).adapted s)
  have hZc (y : ℝ) : ∀ᵐ ω ∂P, Continuous (fun s => ZV y s ω) :=
    Eventually.of_forall fun ω => continuous_pi fun _ => (Z y).continuous_path ω
  have hEq (y : ℝ) (i : Fin 1) (S : ℝ≥0) :
      (fun ω => ZV y S ω i) =ᵐ[P] fun ω => y +
        (∫ _ in Ioc (0 : ℝ) (S : ℝ), (0 : ℝ)) +
        ∑ j : Fin 1, continuousLocalIto hB ℱ hBa hind
          (fun s ω => σV (ZV y s ω) i j)
          (fun s => (hσV i j).continuous.comp_stronglyMeasurable (hZa y s))
          ((hZc y).mono fun _ hc => (hσV i j).continuous.comp hc) S ω := by
    exact (Z y).equation.mono fun ω h => by
      simpa only [ZV, σV, integral_zero, add_zero, Fin.sum_univ_one] using h S
  have hbV : ∀ i : Fin 1, LipschitzWith 0 (fun _ : Fin 1 → ℝ => (0 : ℝ)) :=
    fun _ => by simp
  have hcross : ∀ j k : Fin 1, j ≠ k → ∀ s u : ℝ≥0, s ≤ u →
      IndepFun (fun ω => B u ω - B s ω) (fun ω => B u ω - B s ω) P :=
    fun _ _ hjk => (hjk (Subsingleton.elim _ _)).elim
  have hjoint : ∀ j k : Fin 1, j ≠ k → ∀ s u : ℝ≥0, s ≤ u →
      Indep (MeasurableSpace.comap
        (fun ω => (B u ω - B s ω, B u ω - B s ω)) inferInstance) (ℱ s) P :=
    fun _ _ hjk => (hjk (Subsingleton.elim _ _)).elim
  have hLp (y : ℝ) : MemLp ((Z y).path t) 2 P := by
    have hUv := globally_lipschitz_solution_uniformL2
      1 1 (fun _ => B) (fun _ => hB) ℱ (fun _ => hBa) (fun _ => hind) hcross hjoint
      (fun _ _ => 0) σV 0 L hbV hσV (fun _ => y) (ZV y) (hZa y) (hZc y) (hEq y)
    exact (hUv.1 t).eval 0
  have hbound (y : ℝ) :
      (∫ ω, ((Z y).path t ω - (Z x).path t ω)^2 ∂P) ≤
        4 * (y - x)^2 * Real.exp (finiteDriverPicardRate 1 1 0 0 0 L t * t) := by
    have h := globally_lipschitz_initial_stability
      1 1 (fun _ => B) (fun _ => hB) ℱ (fun _ => hBa) (fun _ => hind) hcross hjoint
      (fun _ _ => 0) σV 0 L hbV hσV (fun _ => y) (fun _ => x)
      (ZV y) (ZV x) (hZa y) (hZa x) (hZc y) (hZc x)
      (hEq y) (hEq x) t t le_rfl
    simpa only [ZV, Pi.sub_def, pi_norm_const, Real.norm_eq_abs,
      sq_abs, Nat.cast_one, mul_one] using h
  have hStart : Tendsto (fun n => (xs n - x)^2) atTop (𝓝 0) := by
    simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using
      (hx.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))).pow 2
  have hLimit : Tendsto
      (fun n => ∫ ω, ((Z (xs n)).path t ω - (Z x).path t ω)^2 ∂P) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => hbound (xs n))
    simpa only [mul_zero, zero_mul] using
      (hStart.const_mul 4).mul_const (Real.exp (finiteDriverPicardRate 1 1 0 0 0 L t * t))
  exact real_tendstoInMeasure_of_mean_square_tendsto
    (fun n => (Z (xs n)).path t) ((Z x).path t) (fun n => (hLp (xs n)).sub (hLp x)) hLimit

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
