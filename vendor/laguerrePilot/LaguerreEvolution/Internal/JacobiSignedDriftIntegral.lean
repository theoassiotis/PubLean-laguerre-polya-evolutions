module

public import LaguerreEvolution.Internal.AbsoluteDriftLimit
public import LaguerreEvolution.Internal.JacobiDriftDissipativity
import Mathlib.Tactic

/-! The actual signed singular drift integrates to a nonpositive finite sum.
Positive-time a.e. injectivity is retained; no fixed-time separation is inferred. -/

public section

open Set Filter MeasureTheory
open scoped NNReal BigOperators

namespace LaguerreGeneral.Internal

lemma jacobi_signed_drift_integral_nonpos (n : ℕ) (a b θ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (x y : ℝ≥0 → Fin n → ℝ) (hxc : Continuous x) (hyc : Continuous y)
    (hx : ∀ t, x t ∈ Icc (0 : Fin n → ℝ) 1)
    (hy : ∀ t, y t ∈ Icc (0 : Fin n → ℝ) 1)
    (hxo : ∀ t, Monotone (x t)) (hyo : ∀ t, Monotone (y t))
    (hxs : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (x r.toNNReal))
    (hys : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (y r.toNNReal))
    (hxd : ∀ i s t, IntervalIntegrable (fun r : ℝ => jacobiItoDrift n a b θ (x r.toNNReal) i) volume s t)
    (hyd : ∀ i s t, IntervalIntegrable (fun r : ℝ => jacobiItoDrift n a b θ (y r.toNNReal) i) volume s t)
    (T : ℝ≥0) :
    (∀ i, IntegrableOn (fun r : ℝ => Real.sign (x r.toNNReal i - y r.toNNReal i) *
      (jacobiItoDrift n a b θ (x r.toNNReal) i - jacobiItoDrift n a b θ (y r.toNNReal) i)) (Ioc (0 : ℝ) (T : ℝ))) ∧
    (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (x r.toNNReal i - y r.toNNReal i) *
      (jacobiItoDrift n a b θ (x r.toNNReal) i - jacobiItoDrift n a b θ (y r.toNNReal) i)) ≤ 0 := by
  have hi (i) : IntegrableOn (fun r : ℝ => Real.sign (x r.toNNReal i - y r.toNNReal i) *
      (jacobiItoDrift n a b θ (x r.toNNReal) i - jacobiItoDrift n a b θ (y r.toNNReal) i)) (Ioc (0 : ℝ) (T : ℝ)) := by
    apply integrable_sign_mul
    · exact ((((continuous_apply i).comp hxc).sub ((continuous_apply i).comp hyc)).comp continuous_real_toNNReal).measurable
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp ((hxd i 0 T).sub (hyd i 0 T))
  refine ⟨hi, ?_⟩
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_nonpos_of_ae
  have hs : Ioc (0 : ℝ) (T : ℝ) ⊆ Ioi 0 := fun _ hr => hr.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hxs,
    ae_restrict_of_ae_restrict_of_subset hs hys] with r hxr hyr
  exact jacobiItoDrift_l1_dissipative n a b θ ha hb hθ _ _
    ((hxo _).strictMono_of_injective hxr) ((hyo _).strictMono_of_injective hyr) (hx _) (hy _)

lemma jacobi_signed_drift_integral_nonpos_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hXo : ∀ᵐ ω ∂P, ∀ t, Monotone (X t ω)) (hYo : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω))
    (hXs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (hYs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y r.toNNReal ω))
    (hXd : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X r.toNNReal ω) i) volume s t)
    (hYd : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) volume s t) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (X r.toNNReal ω i - Y r.toNNReal ω i) *
        (jacobiItoDrift n a b θ (X r.toNNReal ω) i - jacobiItoDrift n a b θ (Y r.toNNReal ω) i)) ≤ 0 := by
  filter_upwards [hXc, hYc, hX, hY, hXo, hYo, hXs, hYs, ae_all_iff.mpr hXd, ae_all_iff.mpr hYd]
    with ω hxc hyc hx hy hxo hyo hxs hys hxd hyd
  exact fun T => (jacobi_signed_drift_integral_nonpos n a b θ ha hb hθ _ _ hxc hyc hx hy hxo hyo hxs hys hxd hyd T).2

end LaguerreGeneral.Internal
