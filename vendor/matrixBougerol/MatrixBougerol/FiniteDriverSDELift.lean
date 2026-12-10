module

public import LaguerreEvolution.Internal.BoundedLipschitzVectorGlobalSDE
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# A finite-driver lift of bounded globally Lipschitz SDEs

This is generic bounded-coefficient infrastructure. A coordinate of the
physical state is the sum of its driver-indexed lifted coordinates. The
upstream diagonal theorem permits repeated Brownian drivers; no cross-driver
independence is needed for this existence construction. This file does not
claim wellposedness of the paper's unbounded matrix coefficients.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators

namespace MatrixBougerol.FiniteDriverSDELift

/-- Sum the driver-indexed contributions to each physical state coordinate. -/
def liftSum (n m : ℕ) (y : Fin (n * m) → ℝ) : Fin n → ℝ :=
  fun i => ∑ a : Fin m, y (finProdFinEquiv (i, a))

theorem lipschitzWith_liftSum (n m : ℕ) :
    LipschitzWith (m : ℝ≥0) (liftSum n m) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖(∑ a : Fin m, x (finProdFinEquiv (i, a))) -
    ∑ a : Fin m, y (finProdFinEquiv (i, a))‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a : Fin m, ‖x (finProdFinEquiv (i, a)) - y (finProdFinEquiv (i, a))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a : Fin m, ‖x - y‖ := by
      apply Finset.sum_le_sum
      intro a _
      exact norm_le_pi_norm (x - y) (finProdFinEquiv (i, a))
    _ = _ := by simp

/-- Place the entire drift in one driver coordinate. -/
def liftDrift {n m : ℕ} (a₀ : Fin m) (b : (Fin n → ℝ) → Fin n → ℝ)
    (y : Fin (n * m) → ℝ) (k : Fin (n * m)) : ℝ :=
  if (finProdFinEquiv.symm k).2 = a₀ then
    b (liftSum n m y) (finProdFinEquiv.symm k).1 else 0

/-- Each lifted coordinate has one selected Brownian driver. -/
def liftDiffusion {n m : ℕ} (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
    (y : Fin (n * m) → ℝ) (k : Fin (n * m)) : ℝ :=
  σ (liftSum n m y) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Split an initial state into the same distinguished driver coordinate. -/
def liftInitial {n m : ℕ} (a₀ : Fin m) (x : Fin n → ℝ) (k : Fin (n * m)) : ℝ :=
  if (finProdFinEquiv.symm k).2 = a₀ then x (finProdFinEquiv.symm k).1 else 0

theorem liftSum_liftInitial {n m : ℕ} (a₀ : Fin m) (x : Fin n → ℝ) :
    liftSum n m (liftInitial a₀ x) = x := by
  funext i
  simp [liftSum, liftInitial]

theorem liftSum_liftDrift {n m : ℕ} (a₀ : Fin m)
    (b : (Fin n → ℝ) → Fin n → ℝ) (y : Fin (n * m) → ℝ) :
    liftSum n m (liftDrift a₀ b y) = b (liftSum n m y) := by
  funext i
  simp [liftSum, liftDrift]

theorem lipschitzWith_liftDrift {n m : ℕ} (a₀ : Fin m)
    (b : (Fin n → ℝ) → Fin n → ℝ) (L : ℝ≥0)
    (hb : ∀ i, LipschitzWith L (fun x => b x i)) (k : Fin (n * m)) :
    LipschitzWith (L * m) (fun y => liftDrift a₀ b y k) := by
  by_cases ha : (finProdFinEquiv.symm k).2 = a₀
  · simpa only [liftDrift, ha, ite_true, Function.comp_def] using
      (hb (finProdFinEquiv.symm k).1).comp (lipschitzWith_liftSum n m)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [liftDrift, ha, ite_false, dist_self]
    positivity

theorem lipschitzWith_liftDiffusion {n m : ℕ}
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ) (L : ℝ≥0)
    (hσ : ∀ i a, LipschitzWith L (fun x => σ x i a)) (k : Fin (n * m)) :
    LipschitzWith (L * m) (fun y => liftDiffusion σ y k) :=
  (hσ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).comp
    (lipschitzWith_liftSum n m)

theorem norm_liftDrift_le {n m : ℕ} (a₀ : Fin m)
    (b : (Fin n → ℝ) → Fin n → ℝ) (C : ℝ≥0)
    (hb : ∀ x i, ‖b x i‖ ≤ (C : ℝ)) (y : Fin (n * m) → ℝ) (k : Fin (n * m)) :
    ‖liftDrift a₀ b y k‖ ≤ (C : ℝ) := by
  unfold liftDrift
  split_ifs
  · exact hb _ _
  · simpa only [norm_zero] using C.coe_nonneg

theorem norm_liftDiffusion_le {n m : ℕ}
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ) (C : ℝ≥0)
    (hσ : ∀ x i a, ‖σ x i a‖ ≤ (C : ℝ))
    (y : Fin (n * m) → ℝ) (k : Fin (n * m)) :
    ‖liftDiffusion σ y k‖ ≤ (C : ℝ) := hσ _ _ _

theorem continuous_liftInitial {n m : ℕ} (a₀ : Fin m) :
    Continuous (liftInitial (n := n) a₀) := by
  apply continuous_pi
  intro k
  by_cases ha : (finProdFinEquiv.symm k).2 = a₀
  · simpa only [liftInitial, ha, ite_true] using continuous_apply (finProdFinEquiv.symm k).1
  · simpa only [liftInitial, ha, ite_false] using
      (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℝ)))

/-- Actual existence for a bounded globally Lipschitz finite-driver equation.
The driver family need not be mutually independent for this result. Each
driver must retain the stated Brownian property relative to the common past.
The produced stochastic terms retain their own terminal integral classes. -/
theorem exists_bounded_lipschitz_finite_driver_sde
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n m : ℕ) (hm : 0 < m) (B : Fin m → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (b : (Fin n → ℝ) → Fin n → ℝ)
    (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ) (Lb Lσ : ℝ≥0)
    (hbL : ∀ i, LipschitzWith Lb (fun x => b x i))
    (hσL : ∀ i a, LipschitzWith Lσ (fun x => σ x i a))
    (Cb Cσ : ℝ≥0) (hb : ∀ x i, ‖b x i‖ ≤ (Cb : ℝ))
    (hσ : ∀ x i a, ‖σ x i a‖ ≤ (Cσ : ℝ))
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ2 : ∀ i, MemLp (fun ω => ξ ω i) 2 P) :
    ∃ X : ℝ≥0 → Ω → Fin n → ℝ,
    ∃ I : Fin n → Fin m → ℝ≥0 → Ω → ℝ,
      StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ i t, MemLp (fun ω => X t ω i) 2 P) ∧ (X 0 =ᵐ[P] ξ) ∧
      (∀ i a, StronglyAdapted ℱ (I i a) ∧ Martingale (I i a) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I i a t ω)) ∧
        (∀ t, MemLp (I i a t) 2 P) ∧
        ∀ S, ∃ H : LaguerreGeneral.Internal.predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            LaguerreGeneral.Internal.horizonIntegrand (fun t ω => σ (X t ω) i a) S ∧
          I i a S =ᵐ[P] LaguerreGeneral.Internal.itoTerminalIsometry
            (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) H) ∧
      (∀ᵐ ω ∂P, ∀ S i, X S ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (S : ℝ), b (X r.toNNReal ω) i) + ∑ a : Fin m, I i a S ω) := by
  classical
  let a₀ : Fin m := ⟨0, hm⟩
  have hξa' : StronglyMeasurable[ℱ 0] (fun ω => liftInitial a₀ (ξ ω)) :=
    (continuous_liftInitial a₀).comp_stronglyMeasurable hξa
  have hξ2' (k : Fin (n * m)) : MemLp (fun ω => liftInitial a₀ (ξ ω) k) 2 P := by
    by_cases ha : (finProdFinEquiv.symm k).2 = a₀
    · simpa only [liftInitial, ha, ite_true] using hξ2 (finProdFinEquiv.symm k).1
    · simpa only [liftInitial, ha, ite_false] using (memLp_const (0 : ℝ) : MemLp (fun _ : Ω => (0 : ℝ)) 2 P)
  obtain ⟨Y, J, hYa, hYc, hY2, hY0, hJa, hJc, hJcoord, hrec, _, _⟩ :=
    LaguerreGeneral.Internal.exists_bounded_lipschitz_vector_global_sde (n * m)
      (fun k => B (finProdFinEquiv.symm k).2)
      (fun k => hB (finProdFinEquiv.symm k).2) ℱ
      (fun k => hBa (finProdFinEquiv.symm k).2)
      (fun k => hind (finProdFinEquiv.symm k).2)
      (liftDrift a₀ b) (liftDiffusion σ) (Lb * m) (Lσ * m)
      (lipschitzWith_liftDrift a₀ b Lb hbL) (lipschitzWith_liftDiffusion σ Lσ hσL)
      Cb Cσ (norm_liftDrift_le a₀ b Cb hb) (norm_liftDiffusion_le σ Cσ hσ)
      (fun ω => liftInitial a₀ (ξ ω)) hξa' hξ2'
  let X : ℝ≥0 → Ω → Fin n → ℝ := fun t ω => liftSum n m (Y t ω)
  let I : Fin n → Fin m → ℝ≥0 → Ω → ℝ :=
    fun i a t ω => J t ω (finProdFinEquiv (i, a))
  have hXa : StronglyAdapted ℱ X := fun t =>
    (lipschitzWith_liftSum n m).continuous.comp_stronglyMeasurable (hYa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    hYc.mono fun _ h => (lipschitzWith_liftSum n m).continuous.comp h
  have hX2 (i t) : MemLp (fun ω => X t ω i) 2 P :=
    memLp_finsetSum _ (fun a _ => hY2 (finProdFinEquiv (i, a)) t)
  have hX0 : X 0 =ᵐ[P] ξ := by
    filter_upwards [hY0] with ω hω
    change liftSum n m (Y 0 ω) = ξ ω
    rw [hω]
    exact liftSum_liftInitial a₀ (ξ ω)
  refine ⟨X, I, hXa, hXc, hX2, hX0, ?_, ?_⟩
  · intro i a
    let k : Fin (n * m) := finProdFinEquiv (i, a)
    refine ⟨(fun t => (continuous_apply k).comp_stronglyMeasurable (hJa t)),
      (hJcoord k).1, hJc.mono (fun _ h => (continuous_apply k).comp h),
      (hJcoord k).2.1, ?_⟩
    intro S
    obtain ⟨H, hH, hJ⟩ := (hJcoord k).2.2.1 S
    refine ⟨H, ?_, ?_⟩
    · simpa only [liftDiffusion, k, Equiv.symm_apply_apply] using hH
    · simpa only [k, Equiv.symm_apply_apply] using hJ
  · filter_upwards [hrec] with ω hω S i
    change (∑ a : Fin m, Y S ω (finProdFinEquiv (i, a))) = _
    calc
      _ = ∑ a : Fin m, (liftInitial a₀ (ξ ω) (finProdFinEquiv (i, a)) +
          (∫ r in Ioc (0 : ℝ) (S : ℝ),
            liftDrift a₀ b (Y r.toNNReal ω) (finProdFinEquiv (i, a))) +
          J S ω (finProdFinEquiv (i, a))) :=
        Finset.sum_congr rfl fun a _ => hω S (finProdFinEquiv (i, a))
      _ = _ := by
        simp only [liftInitial, liftDrift, Equiv.symm_apply_apply,
          Finset.sum_add_distrib]
        have hi (a : Fin m) :
            (∫ r in Ioc (0 : ℝ) (S : ℝ),
              if a = a₀ then b (liftSum n m (Y r.toNNReal ω)) i else 0) =
            if a = a₀ then
              (∫ r in Ioc (0 : ℝ) (S : ℝ), b (liftSum n m (Y r.toNNReal ω)) i) else 0 := by
          by_cases ha : a = a₀ <;> simp only [ha, ite_true, ite_false, integral_zero]
        simp_rw [hi]
        simp [X, I]

end MatrixBougerol.FiniteDriverSDELift
