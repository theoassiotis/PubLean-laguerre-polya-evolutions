module

public import HuaPickrell.ScalarEndpoint
public import HuaPickrell.PathComparison
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! # Actual independent scalar Hua–Pickrell product transitions

The ambient product uses the same supplied Brownian filtration. Its canonical
kernel is assembled from actual scalar solutions and their deterministic-time
endpoint restarts, before any scalar transition density is assumed.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace HuaPickrell.ProductScalar

open EndpointSemigroup

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- One coordinate of the original Brownian basis, with its entire supplied
filtration retained. -/
def coordinateBasis (D : BrownianBasis n Ω μ) (i : Fin n) : BrownianBasis 1 Ω μ where
  filtration := D.filtration
  B := fun _ => D.B i
  brownian := fun _ => D.brownian i
  adapted := fun _ => D.adapted i
  independentPaths := iIndepFun.of_subsingleton
  incrementIndependent := by
    intro r t hrt
    apply indep_of_indep_of_le_left (D.coordinateIncrementIndependent i r t hrt)
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun x : ℝ => fun _ : Fin 1 => x) (by fun_prop) rfl
  coordinateIncrementIndependent := fun _ => D.coordinateIncrementIndependent i

/-- Restrict a time-first field to one scalar coordinate. -/
def coordinateField (i : Fin n) (W : BrownianField n) : BrownianField 1 :=
  fun t _ => W t i

theorem measurable_coordinateField (i : Fin n) : Measurable (coordinateField i) := by
  unfold coordinateField
  fun_prop

/-- The coordinatewise actual scalar endpoint evaluator. -/
def endpoint (c d : ℝ) (t : Time) (p : (Fin n → ℝ) × BrownianField n) : Fin n → ℝ :=
  fun i => ScalarEndpoint.endpoint c d t (p.1 i, coordinateField i p.2)

theorem measurable_endpoint (c d : ℝ) (t : Time) : Measurable (@endpoint n c d t) := by
  apply Measurable.of_eval
  intro i
  exact (ScalarEndpoint.measurable_endpoint c d t).comp
    ((measurable_fst.eval).prodMk ((measurable_coordinateField i).comp measurable_snd))

/-- The literal independent scalar system on a supplied vector Brownian basis. -/
def IsProductSolution (D : BrownianBasis n Ω μ) (c d : ℝ) (x : Fin n → ℝ)
    (X : Time → Ω → Fin n → ℝ) : Prop :=
  ∀ i : Fin n, IsScalarSolution (fun z => c * z + d) (coordinateBasis D i) (x i)
    (fun t ω => X t ω i)

theorem productSolution_adapted (D : BrownianBasis n Ω μ) (c d : ℝ)
    {x : Fin n → ℝ} {X : Time → Ω → Fin n → ℝ} (hX : IsProductSolution D c d x X) :
    StronglyAdapted D.filtration X := by
  intro t
  apply Measurable.stronglyMeasurable
  apply (@measurable_pi_iff Ω (Fin n) (fun _ => ℝ) (D.filtration t) _ (X t)).mpr
  intro i
  exact ((hX i).adapted t).measurable

theorem productSolution_continuous (D : BrownianBasis n Ω μ) (c d : ℝ)
    {x : Fin n → ℝ} {X : Time → Ω → Fin n → ℝ} (hX : IsProductSolution D c d x X) :
    ∀ᵐ ω ∂μ, Continuous (fun t => X t ω) := by
  have hc : ∀ᵐ ω ∂μ, ∀ i : Fin n, Continuous (fun t => X t ω i) :=
    ae_all_iff.mpr fun i => (hX i).continuous
  filter_upwards [hc] with ω hω
  exact continuous_pi hω

/-- Coordinate restart identities hold simultaneously over the actual finite
index set. They therefore give the vector endpoint trajectory. -/
theorem isEndpointTrajectory (D : BrownianBasis n Ω μ) (c d : ℝ)
    {x : Fin n → ℝ} {X : Time → Ω → Fin n → ℝ} (hX : IsProductSolution D c d x X) :
    IsEndpointTrajectory D (endpoint c d) x X := by
  have hE (i : Fin n) := ScalarEndpoint.isEndpointTrajectory
    (coordinateBasis D i) c d (x i) (fun t ω => X t ω i) (hX i)
  refine ⟨fun t => (productSolution_adapted D c d hX t).measurable, ?_, ?_⟩
  · have hh := ae_all_iff.mpr fun i => (hE i).initial
    filter_upwards [hh] with ω hω
    exact funext hω
  · intro r t
    have hh := ae_all_iff.mpr fun i => (hE i).restart r t
    filter_upwards [hh] with ω hω
    funext i
    exact hω i

theorem productSolution_initial (D : BrownianBasis n Ω μ) (c d : ℝ)
    {x : Fin n → ℝ} {X : Time → Ω → Fin n → ℝ} (hX : IsProductSolution D c d x X) :
    X 0 =ᵐ[μ] fun _ => x := (isEndpointTrajectory D c d hX).initial

theorem exists_productSolution (D : BrownianBasis n Ω μ) (c d : ℝ) (x : Fin n → ℝ) :
    ∃ X : Time → Ω → Fin n → ℝ, IsProductSolution D c d x X := by
  have h (i : Fin n) := exists_unique_scalarSolution_affine (coordinateBasis D i) c d (x i)
  choose X hX huniq using h
  exact ⟨fun t ω i => X i t ω, hX⟩

theorem exists_endpointTrajectory (D : BrownianBasis n Ω μ) (c d : ℝ) (x : Fin n → ℝ) :
    ∃ X : Time → Ω → Fin n → ℝ, IsEndpointTrajectory D (endpoint c d) x X := by
  obtain ⟨X, hX⟩ := exists_productSolution D c d x
  exact ⟨X, isEndpointTrajectory D c d hX⟩

/-- Actual ambient product Markov semigroup of independent affine scalar
Hua–Pickrell diffusions. Chapman–Kolmogorov comes from actual endpoint restart. -/
def semigroup (n : ℕ) (c d : ℝ) : MarkovSemigroup (Fin n → ℝ) :=
  canonicalMarkovSemigroup (endpoint c d) (measurable_endpoint c d)
    (exists_endpointTrajectory (referenceBasis n) c d)

theorem semigroup_kernel (c d : ℝ) (t : Time) :
    (semigroup n c d).kernel t = endpointKernel (endpoint c d) t := rfl

theorem hasTransitionLaw (D : BrownianBasis n Ω μ) (c d : ℝ)
    {x : Fin n → ℝ} {X : Time → Ω → Fin n → ℝ} (hX : IsProductSolution D c d x X) :
    HasTransitionLaw D (semigroup n c d) X :=
  hasTransitionLaw_canonical_of_endpoint (endpoint c d) (measurable_endpoint c d)
    (exists_endpointTrajectory (referenceBasis n) c d) D (isEndpointTrajectory D c d hX)

/-- The scalar marginal of the vector field endpoint is the actual scalar
semigroup kernel, on every supplied vector Brownian basis. -/
theorem coordinate_endpoint_law (D : BrownianBasis n Ω μ) (c d : ℝ)
    (t : Time) (x : ℝ) (i : Fin n) :
    μ.map (fun ω => ScalarEndpoint.endpoint c d t (x, coordinateField i (field D ω))) =
      (ScalarEndpoint.semigroup c d).kernel t x := by
  rw [ScalarEndpoint.semigroup_kernel, endpointKernel_apply _ (ScalarEndpoint.measurable_endpoint c d)]
  rw [← map_field_eq_fieldLaw (coordinateBasis D i)]
  have he : Measurable (fun f : BrownianField 1 => ScalarEndpoint.endpoint c d t (x, f)) :=
    (ScalarEndpoint.measurable_endpoint c d t).comp measurable_prodMk_left
  rw [Measure.map_map he (measurable_field (coordinateBasis D i))]
  rfl

/-- The full endpoint law is the product of the actual scalar endpoint laws.
Independence is inherited from the original coordinate Brownian paths. -/
theorem endpoint_law_eq_pi (D : BrownianBasis n Ω μ) (c d : ℝ)
    (t : Time) (x : Fin n → ℝ) :
    μ.map (fun ω => endpoint c d t (x, field D ω)) =
      Measure.pi (fun i => (ScalarEndpoint.semigroup c d).kernel t (x i)) := by
  let g := fun (i : Fin n) (w : Time → ℝ) =>
    ScalarEndpoint.endpoint c d t (x i, fun u _ => w u)
  have hg (i : Fin n) : Measurable (g i) := by
    apply (ScalarEndpoint.measurable_endpoint c d t).comp
    exact measurable_const.prodMk (Measurable.of_eval fun u => Measurable.of_eval fun _ => measurable_pi_apply u)
  have h_ind := D.independentPaths.comp g hg
  have hmeas (i : Fin n) : Measurable (fun ω => g i (fun u => D.B i u ω)) :=
    (hg i).comp (Measurable.of_eval fun u => ((D.adapted i u).mono (D.filtration.le u)).measurable)
  have hh := iIndepFun.map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable) h_ind
  change μ.map (fun ω i => g i (fun u => D.B i u ω)) = _
  rw [hh]
  congr 1
  funext i
  exact coordinate_endpoint_law D c d t (x i) i

/-- The actual product semigroup has precisely the finite Pi kernel. -/
theorem semigroup_apply_eq_pi (c d : ℝ) (t : Time) (x : Fin n → ℝ) :
    (semigroup n c d).kernel t x =
      Measure.pi (fun i => (ScalarEndpoint.semigroup c d).kernel t (x i)) := by
  rw [semigroup_kernel, endpointKernel_apply _ (measurable_endpoint c d),
    ← map_field_eq_fieldLaw (referenceBasis n)]
  have he : Measurable (fun f : BrownianField n => endpoint c d t (x, f)) :=
    (measurable_endpoint c d t).comp measurable_prodMk_left
  rw [Measure.map_map he (measurable_field (referenceBasis n))]
  exact endpoint_law_eq_pi (referenceBasis n) c d t x

/-- Arbitrary finite coordinate permutations commute with the actual product
transition law. -/
theorem semigroup_permutation (c d : ℝ) (t : Time) (x : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) :
    (semigroup n c d).kernel t (x ∘ e) =
      ((semigroup n c d).kernel t x).map (fun y => y ∘ e) := by
  have hMarkov := (ScalarEndpoint.semigroup c d).isMarkov t
  simp only [semigroup_apply_eq_pi]
  have hh := Measure.pi_map_piCongrLeft e.symm
    (fun i => (ScalarEndpoint.semigroup c d).kernel t (x (e i)))
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm :
      (Fin n → ℝ) → (Fin n → ℝ)) = (fun y => y ∘ e) := by
    funext y i
    have hv := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) e.symm y (e i)
    simpa only [Equiv.symm_apply_apply, Function.comp_apply] using hv
  rw [he] at hh
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using hh.symm

/-- The swap covariance used by the first-contact cancellation theorem. -/
theorem semigroup_swap (c d : ℝ) (t : Time) (i j : Fin n) (x : Fin n → ℝ) :
    (semigroup n c d).kernel t (x ∘ Equiv.swap i j) =
      ((semigroup n c d).kernel t x).map (fun y => y ∘ Equiv.swap i j) :=
  semigroup_permutation c d t x (Equiv.swap i j)

private theorem particleDrift_scalar (c d : ℝ) (z : Chamber 1) (i : Fin 1) :
    particleDrift (ScalarEndpoint.parameter c d) 1 i z = c * z.val i + d := by
  have he : (Finset.univ : Finset (Fin 1)).erase i = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr
      (fun j hj => (Finset.ne_of_mem_erase hj) (Subsingleton.elim _ _))
  simp only [particleDrift, he, Finset.sum_empty, add_zero, drift, ScalarEndpoint.parameter,
    ]
  norm_num
  ring

/-- The actual affine scalar path is the level-one Hua–Pickrell path for the
corresponding parameter. This supplies synchronous Lamperti stability. -/
theorem scalarSolution_lift (D : BrownianBasis 1 Ω μ) (c d : ℝ)
    {x : ℝ} {X : Time → Ω → ℝ} (hX : IsScalarSolution (fun z => c * z + d) D x X) :
    IsHPSolution (ScalarEndpoint.parameter c d) D (scalarChamber x)
      (fun t ω => scalarChamber (X t ω)) := by
  refine ⟨⟨hX.initial.mono (fun _ hz => congrArg scalarChamber hz),
    (fun t => continuous_scalarChamber.comp_stronglyMeasurable (hX.adapted t)),
    hX.continuous.mono (fun _ hz => continuous_scalarChamber.comp hz),
    hX.integrandAdapted, hX.integrandContinuous, ?_, ?_⟩,
    Eventually.of_forall (fun _ => Eventually.of_forall (fun _ => ?_))⟩
  · filter_upwards [hX.driftIntegrable] with ω hw
    intro t i
    simpa only [particleDrift_scalar, scalarChamber] using hw t i
  · filter_upwards [hX.equation] with ω hw
    intro t i
    simpa only [particleDrift_scalar, scalarChamber] using hw t i
  · intro i j hij
    exact ((ne_of_lt hij) (Subsingleton.elim i j)).elim

/-- A uniform synchronous bound in scalar Lamperti coordinates, for all
actual solutions and all times on the original Brownian basis. -/
theorem scalar_synchronous (c d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : BrownianBasis 1 Ω μ) {x y : ℝ}
      {X Y : Time → Ω → ℝ},
      IsScalarSolution (fun z => c * z + d) D x X →
      IsScalarSolution (fun z => c * z + d) D y Y →
      ∀ᵐ ω ∂μ, ∀ t : Time,
        (Real.arsinh (X t ω) - Real.arsinh (Y t ω)) ^ 2 ≤
          (Real.arsinh x - Real.arsinh y) ^ 2 * Real.exp (C * (t : ℝ)) := by
  obtain ⟨C, hC, hcmp⟩ := isHPSolution_synchronous (ScalarEndpoint.parameter c d) 1
  refine ⟨C, hC, ?_⟩
  intro D x y X Y hX hY
  have hh := hcmp D (scalarSolution_lift D c d hX) (scalarSolution_lift D c d hY)
  filter_upwards [hh] with ω hω
  intro t
  simpa only [Fin.sum_univ_one, arsinhChamber, scalarChamber] using hω t

/-- Simultaneous coordinate stability for product solutions on one Brownian
basis. The exceptional set is shared by every coordinate and every time. -/
theorem productSolution_synchronous (c d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : BrownianBasis n Ω μ) {x y : Fin n → ℝ}
      {X Y : Time → Ω → Fin n → ℝ}, IsProductSolution D c d x X →
      IsProductSolution D c d y Y → ∀ᵐ ω ∂μ, ∀ t : Time, ∀ i : Fin n,
        (Real.arsinh (X t ω i) - Real.arsinh (Y t ω i)) ^ 2 ≤
          (Real.arsinh (x i) - Real.arsinh (y i)) ^ 2 * Real.exp (C * (t : ℝ)) := by
  obtain ⟨C, hC, hcmp⟩ := scalar_synchronous (Ω := Ω) (μ := μ) c d
  refine ⟨C, hC, ?_⟩
  intro D x y X Y hX hY
  have hh := ae_all_iff.mpr fun i => hcmp (coordinateBasis D i) (hX i) (hY i)
  filter_upwards [hh] with ω hω
  exact fun t i => hω i t

/-- Actual product trajectories compute the canonical kernel action. -/
theorem integral_eq_kernelAction (D : BrownianBasis n Ω μ) (c d : ℝ)
    {x : Fin n → ℝ} {X : Time → Ω → Fin n → ℝ} (hX : IsProductSolution D c d x X)
    (f : (Fin n → ℝ) →ᵇ ℝ) (t : Time) :
    (∫ ω, f (X t ω) ∂μ) = kernelAction ((semigroup n c d).kernel t) f x := by
  have hlaw := hasTransitionLaw D c d hX
  have hinit := productSolution_initial D c d hX
  have hm : Measurable (X t) := ((productSolution_adapted D c d hX t).mono (D.filtration.le t)).measurable
  rw [kernelAction, ← measure_map_eq_kernel_of_initial hlaw hinit t]
  exact (integral_map hm.aemeasurable f.continuous.aestronglyMeasurable).symm

/-- Every bounded continuous payoff has a jointly continuous action in time
and starting row. Countably many actual scalar systems are coupled to the
same Brownian basis, using synchronous Lamperti stability. -/
theorem continuous_kernelAction (n : ℕ) (c d : ℝ) (f : (Fin n → ℝ) →ᵇ ℝ) :
    Continuous (fun p : Time × (Fin n → ℝ) =>
      kernelAction ((semigroup n c d).kernel p.1) f p.2) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_seq_tendsto.mpr
  intro a ha
  let D := referenceBasis n
  obtain ⟨X, hX⟩ := exists_productSolution D c d p.2
  choose Y hY using fun k : ℕ => exists_productSolution D c d (a k).2
  obtain ⟨C, _, hcmp⟩ := productSolution_synchronous
    (n := n) (Ω := Fin n → Time → ℝ) (μ := referenceMeasure n) c d
  have hTime : Tendsto (fun k => (a k).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp ha
  have hStart : Tendsto (fun k => (a k).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp ha
  have hYlimit : ∀ᵐ ω ∂referenceMeasure n,
      Tendsto (fun k => Y k (a k).1 ω) atTop (𝓝 (X p.1 ω)) := by
    filter_upwards [productSolution_continuous D c d hX,
      ae_all_iff.mpr (fun k => hcmp D (hY k) hX)] with ω hc hcmpω
    apply tendsto_pi_nhds.mpr
    intro i
    let E := fun k : ℕ => (Real.arsinh ((a k).2 i) - Real.arsinh (p.2 i)) ^ 2 *
      Real.exp (C * ((a k).1 : ℝ))
    have hE : Tendsto E atTop (𝓝 0) := by
      have he := (Real.continuous_arsinh.continuousAt.tendsto.comp
        ((continuous_apply i).continuousAt.tendsto.comp hStart)).sub_const (Real.arsinh (p.2 i))
      have ht := Real.continuous_exp.continuousAt.tendsto.comp
        ((NNReal.continuous_coe.continuousAt.tendsto.comp hTime).const_mul C)
      simpa only [E, Function.comp_def, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using (he.pow 2).mul ht
    let F := fun k : ℕ => Real.arsinh (Y k (a k).1 ω i) - Real.arsinh (X (a k).1 ω i)
    have hF : Tendsto F atTop (𝓝 0) := by
      have hle (k : ℕ) : ‖F k‖ ≤ Real.sqrt (E k) := by
        have hb : F k ^ 2 ≤ E k := hcmpω k (a k).1 i
        have hn := (sq_nonneg (F k)).trans hb
        apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hn]
        exact hb
      apply squeeze_zero_norm hle
      simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hE
    have hBase : Tendsto (fun k => Real.arsinh (X (a k).1 ω i)) atTop
        (𝓝 (Real.arsinh (X p.1 ω i))) :=
      (Real.continuous_arsinh.comp ((continuous_apply i).comp hc)).continuousAt.tendsto.comp hTime
    have hsum := hF.add hBase
    simp only [F, sub_add_cancel, zero_add] at hsum
    have hh := Real.continuous_sinh.continuousAt.tendsto.comp hsum
    simpa only [Function.comp_def, Real.sinh_arsinh] using hh
  have hLim : Tendsto (fun k => ∫ ω, f (Y k (a k).1 ω) ∂referenceMeasure n) atTop
      (𝓝 (∫ ω, f (X p.1 ω) ∂referenceMeasure n)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · intro k
      exact (f.continuous.measurable.comp
        (((productSolution_adapted D c d (hY k)) (a k).1).mono
          (D.filtration.le (a k).1)).measurable).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      exact Eventually.of_forall fun ω => f.norm_coe_le_norm _
    · exact hYlimit.mono fun ω hh => f.continuous.continuousAt.tendsto.comp hh
  have hInt (k : ℕ) : (∫ ω, f (Y k (a k).1 ω) ∂referenceMeasure n) =
      kernelAction ((semigroup n c d).kernel (a k).1) f (a k).2 :=
    integral_eq_kernelAction D c d (hY k) f (a k).1
  rw [integral_eq_kernelAction D c d hX f] at hLim
  exact hLim.congr fun k => hInt k

/-- The backward action required for first-contact cancellation is jointly
continuous, including its terminal-time value. -/
theorem continuous_backwardAction (n : ℕ) (c d : ℝ) (T : Time)
    (f : (Fin n → ℝ) →ᵇ ℝ) :
    Continuous (fun p : Time × (Fin n → ℝ) =>
      kernelAction ((semigroup n c d).kernel (T - p.1)) f p.2) :=
by
  have hg : Continuous (fun p : Time × (Fin n → ℝ) => (T - p.1, p.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  simpa only [Function.comp_def] using (continuous_kernelAction n c d f).comp hg

end HuaPickrell.ProductScalar
