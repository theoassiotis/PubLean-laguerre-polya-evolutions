module

public import GLNSpde.Finite.LogBrownianIto
public import GLNSpde.Finite.LogDoobDensities
public import GLNSpde.Finite.ZeroTailDiscount
public import GLNSpde.Stochastic.BoundedLocalMartingale
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! The stopped discounted Dynkin martingale on the actual reference
Brownian sample space. The test and its derivatives are compactly supported. -/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions
open LaguerreGeneral.Internal MatrixBougerol.DeterministicExponentialIto
open scoped NNReal ENNReal BigOperators

namespace GLNSpde

open Draft

variable {n : ℕ}

theorem glLogBaseGenerator_compactSupport (θ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    HasCompactSupport (glLogBaseGenerator θ f) := by
  apply hs.mono'
  intro z hz
  by_contra hn
  have hp (i : Fin n) : vectorPartial f i z = 0 := by
    apply notMem_support.mp
    intro h
    exact hn ((tsupport_fderiv_apply_subset ℝ (Pi.single i 1)) (subset_closure h))
  have hq (i : Fin n) : vectorSecondPartial f i i z = 0 := by
    rw [← vectorPartial_iterated hf]
    apply notMem_support.mp
    intro h
    exact hn ((tsupport_fderiv_apply_subset ℝ (Pi.single i 1))
      ((tsupport_fderiv_apply_subset ℝ (Pi.single i 1)) (subset_closure h)))
  exact hz (by simp [glLogBaseGenerator, hp, hq])

/-- Discounted generator of an ambient smooth test on the independent
log Brownian reference realization. -/
def glLogDiscountedGenerator (θ : ℝ) (x : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  Real.exp (-glVandermondeRate θ n * (t : ℝ)) *
    (glLogBaseGenerator θ f (constructedIndependentLogBrownian θ x t ω) -
      glVandermondeRate θ n * f (constructedIndependentLogBrownian θ x t ω))

/-- Reference Dynkin residual, before the first-collision stopping. -/
def glLogRefDynkin (θ : ℝ) (x : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (t : Time) (ω : ConstructedLogBrownianSpace n) : ℝ :=
  Real.exp (-glVandermondeRate θ n * (t : ℝ)) *
    f (constructedIndependentLogBrownian θ x t ω) - f x -
    ∫ r in Ioc (0 : ℝ) (t : ℝ), glLogDiscountedGenerator θ x f r.toNNReal ω

private theorem pos_exp_discount_bound (c : ℝ) {s T : Time} (hsT : s ≤ T) :
    ‖Real.exp (-c * (s : ℝ))‖ ≤ Real.exp (|c| * (T : ℝ)) := by
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (neg_le_abs c) s.coe_nonneg).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hsT) (abs_nonneg _))

/-- The true martingale obtained by stopping the discounted ambient
Dynkin residual at first collision, with any fixed finite cap. -/
theorem glLogRefDynkin_collisionStopped_martingale (θ : ℝ) (x : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (T : Time) :
    Martingale
      (stoppedProcess (glLogRefDynkin θ x f)
        (fun ω => (cappedCollisionTime (constructedIndependentLogBrownian θ x) T ω : WithTop Time)))
      (constructedLogBrownianFiltration n) (constructedLogBrownianMeasure n) := by
  let X := constructedIndependentLogBrownian θ x
  let P := constructedLogBrownianMeasure n
  let F := constructedLogBrownianFiltration n
  let H := glLogRefDynkin θ x f
  let c := glVandermondeRate θ n
  let S : Process (ConstructedLogBrownianSpace n) ℝ := fun t ω => f (X t ω)
  let b := fun t ω => glLogBaseGenerator θ f (X t ω)
  let R := glLogDiscountedGenerator θ x f
  let K (j : Fin n) : Process (ConstructedLogBrownianSpace n) ℝ :=
    fun t ω => vectorPartial f j (X t ω)
  have hXa := constructedIndependentLogBrownian_adapted θ x
  have hXc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => X t ω) :=
    constructedIndependentLogBrownian_continuous θ x ω
  have hSc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => S t ω) :=
    hf.continuous.comp (hXc ω)
  have hSa : StronglyAdapted F S := fun t => hf.continuous.comp_stronglyMeasurable (hXa t)
  have hbc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => b t ω) :=
    (continuous_glLogBaseGenerator θ f hf).comp (hXc ω)
  have hba : StronglyAdapted F b := fun t =>
    (continuous_glLogBaseGenerator θ f hf).comp_stronglyMeasurable (hXa t)
  have hb : ∀ᵐ ω ∂P, ∀ u v, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume u v :=
    ae_of_all _ fun ω _ _ => ((hbc ω).comp continuous_real_toNNReal).intervalIntegrable _ _
  have hKa (j : Fin n) : StronglyAdapted F (K j) := fun t =>
    (vectorPartial_continuous f hf j).comp_stronglyMeasurable (hXa t)
  have hKc (j : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t => K j t ω) :=
    ae_of_all _ fun ω => (vectorPartial_continuous f hf j).comp (hXc ω)
  have hSI (u : Time) : (fun ω => S u ω - S 0 ω -
      ∫ r in Ioc (0 : ℝ) (u : ℝ), b r.toNNReal ω) =ᵐ[P] fun ω =>
        ∑ j, driverIto (logBrownianFamily n) j (K j) (hKa j) (hKc j) u ω :=
    constructedLogBrownian_ito θ x f hf u
  have he := discounted_scalar_residual c (logBrownianFamily n) S b hSa
    (ae_of_all _ hSc) hb K hKa hKc hSI
  have hEq (u : Time) : H u =ᵐ[P] fun ω => ∑ j, driverIto (logBrownianFamily n) j
      (expScale (-c) (K j)) (expScale_adapted F (-c) (K j) (hKa j))
      (expScale_continuous (-c) (K j) (hKc j)) u ω := by
    filter_upwards [he] with ω hω
    have h0 : S 0 ω = f x := congrArg f (constructedIndependentLogBrownian_zero θ x ω)
    have h := hω u
    rw [h0] at h
    change expScale (-c) S u ω - f x = _ +
      ∫ r in Ioc (0 : ℝ) (u : ℝ), R r.toNNReal ω at h
    change expScale (-c) S u ω - f x - ∫ r in Ioc (0 : ℝ) (u : ℝ), R r.toNNReal ω = _
    rw [h, add_sub_cancel_right]
  have hRc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => R t ω) :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      ((hbc ω).sub ((hSc ω).const_mul _))
  have hRa : StronglyAdapted F R := fun t =>
    (((hba t).sub ((hSa t).const_mul _)).const_mul _)
  have hpr : (fun (t : Time) (ω : ConstructedLogBrownianSpace n) =>
      ∫ r in Ioc (0 : ℝ) (t : ℝ), R r.toNNReal ω) = adaptedTimePrimitive R := by
    funext t ω
    exact (adaptedTimePrimitive_eq_integral R ω (hRc ω) t).symm
  have hHa : StronglyAdapted F H := by
    intro t
    have hI := congrFun hpr t
    change StronglyMeasurable[F t] (fun ω => expScale (-c) S t ω - f x -
      (fun ω => ∫ r in Ioc (0 : ℝ) (t : ℝ), R r.toNNReal ω) ω)
    rw [hI]
    exact (((expScale_adapted F (-c) S hSa) t).sub stronglyMeasurable_const).sub
      ((adaptedTimePrimitive_stronglyAdapted F R hRa) t)
  have hHc (ω : ConstructedLogBrownianSpace n) : Continuous (fun t => H t ω) := by
    apply ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (hSc ω)).sub continuous_const |>.sub
    exact timeIntegralPrimitive_continuous _ fun a b =>
      ((hRc ω).comp continuous_real_toNNReal).intervalIntegrable a b
  have hH0 (ω : ConstructedLogBrownianSpace n) : H 0 ω = 0 := by
    simp [H, glLogRefDynkin]
  have hF0 (u : Time) : (F u).comap id ≤ F u := by rw [MeasurableSpace.comap_id]
  have hboundK (k : ℕ) : ∃ N : ℕ, ∀ᵐ ω ∂P,
      0 < (k : Time) → ∀ j t, t ≤ (k : Time) → ‖expScale (-c) (K j) t ω‖ ≤ (N : ℝ) := by
    choose C hC using fun j : Fin n =>
      (hfc.fderiv_apply ℝ (Pi.single j 1)).exists_bound_of_continuous
        (vectorPartial_continuous f hf j)
    let CS := ∑ j, |C j|
    obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp (|c| * (k : Time)) * CS)
    refine ⟨N, ae_of_all _ fun ω _ j t ht => ?_⟩
    have hCj : ‖K j t ω‖ ≤ CS := (hC j (X t ω)).trans
      ((le_abs_self (C j)).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ j)))
    calc
      _ = ‖Real.exp (-c * (t : ℝ))‖ * ‖K j t ω‖ := norm_mul _ _
      _ ≤ Real.exp (|c| * (k : Time)) * CS :=
        mul_le_mul (pos_exp_discount_bound c ht) hCj (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ _ := hN
  have hloc : isLocalMartingale P F H := by
    have h := isLocalMartingale_map_of_finite_ito (Z := id) measurable_id hF0
      (logBrownianFamily n) id (fun j => expScale (-c) (K j))
      (fun j => expScale_adapted F (-c) (K j) (hKa j))
      (fun j => expScale_continuous (-c) (K j) (hKc j))
      H hHa hHc hH0 hEq (fun k _ => (k : Time))
      (fun k => isStoppingTime_const F (k : Time))
      (fun _ a b hab => by
        change (a : Time) ≤ (b : Time)
        exact_mod_cast hab)
      (fun _ k => eventually_atTop.mpr ⟨k, fun j hj => by exact_mod_cast hj⟩) hboundK
    simpa only [Measure.map_id] using h
  have hτ := cappedCollisionTime_isStoppingTime F X hXa hXc T
  obtain ⟨Cf, hCf⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨Cg, hCg⟩ := (glLogBaseGenerator_compactSupport θ f hf hfc).exists_bound_of_continuous
    (continuous_glLogBaseGenerator θ f hf)
  let E := Real.exp (|c| * (T : ℝ))
  let CR := E * (|Cg| + |c| * |Cf|)
  have hRbound (ω : ConstructedLogBrownianSpace n) (t : Time) (ht : t ≤ T) : ‖R t ω‖ ≤ CR := by
    change ‖Real.exp (-c * (t : ℝ)) * (b t ω - c * S t ω)‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul (pos_exp_discount_bound c ht) _ (norm_nonneg _) (Real.exp_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add ((hCg _).trans (le_abs_self _))
      (by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hCf _).trans (le_abs_self _)) (abs_nonneg _)))
  refine martingale_stoppedLocal_of_uniformBound hHa hHc hloc hτ
    (E * |Cf| + |Cf| + (T : ℝ) * CR) ?_
  intro ω t ht
  have htT : t ≤ T := (WithTop.coe_le_coe.mp ht).trans (cappedCollisionTime_le X T ω)
  have hInt : ‖∫ r in Ioc (0 : ℝ) (t : ℝ), R r.toNNReal ω‖ ≤ (T : ℝ) * CR := by
    have hb : ∀ r ∈ Ioc (0 : ℝ) (t : ℝ), ‖R r.toNNReal ω‖ ≤ CR := by
      intro r hr
      exact hRbound ω r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans htT)
    rw [← intervalIntegral.integral_of_le t.coe_nonneg]
    have hb' : ∀ r ∈ uIoc (0 : ℝ) (t : ℝ), ‖R r.toNNReal ω‖ ≤ CR := by
      rwa [uIoc_of_le t.coe_nonneg]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hb').trans (by
      rw [sub_zero, abs_of_nonneg t.coe_nonneg, mul_comm CR]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast htT) (by positivity))
  change ‖Real.exp (-c * (t : ℝ)) * S t ω - f x -
      ∫ r in Ioc (0 : ℝ) (t : ℝ), R r.toNNReal ω‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_
    ((hCf x).trans (le_abs_self _)))) hInt)
  rw [norm_mul]
  exact mul_le_mul (pos_exp_discount_bound c htT) ((hCf _).trans (le_abs_self _))
    (norm_nonneg _) (Real.exp_nonneg _)

end GLNSpde
