module

public import LaguerreEvolution.Internal.LaguerreTraceAlgebra
public import LaguerreEvolution.Internal.JacobiDriftDissipativity
public import LaguerreEvolution.Internal.AbsoluteDriftLimit
import Mathlib.Tactic

/-! L¹ dissipativity and coordinate comparison for the literal singular
Laguerre drift on the nonnegative ordered chamber. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal
namespace LaguerreGeneral.Internal

lemma laguerreItoDrift_cooperative (n : ℕ) (d θ : ℝ) (hθ : 0 ≤ θ)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxn : ∀ j, 0 ≤ x j) (hxy : x ≤ y) (i : Fin n) (hi : x i = y i) :
    laguerreItoDrift n d θ x i ≤ laguerreItoDrift n d θ y i := by
  have hq : 0 ≤ 2 * x i := mul_nonneg (by norm_num) (hxn i)
  have hsum : (∑ j ∈ Finset.univ.erase i, 2 * x i / (x i - x j)) ≤
      ∑ j ∈ Finset.univ.erase i, 2 * x i / (x i - y j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    have hp : 0 < (x i - x j) * (x i - y j) := by
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact mul_pos (sub_pos.mpr (hx hlt)) (sub_pos.mpr (by rw [hi]; exact hy hlt))
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx hgt))
          (sub_neg.mpr (by rw [hi]; exact hy hgt))
    exact div_le_div_same_sign _ _ _ hq (sub_le_sub_left (hxy j) _) hp
  unfold laguerreItoDrift
  rw [← hi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hsum]

lemma laguerreItoDrift_sign_difference_le_lattice (n : ℕ) (d θ : ℝ) (hθ : 0 ≤ θ)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxn : ∀ j, 0 ≤ x j) (hyn : ∀ j, 0 ≤ y j) (i : Fin n) :
    Real.sign (x i - y i) * (laguerreItoDrift n d θ x i - laguerreItoDrift n d θ y i) ≤
      laguerreItoDrift n d θ (fun j => max (x j) (y j)) i -
        laguerreItoDrift n d θ (fun j => min (x j) (y j)) i := by
  let u := fun j => min (x j) (y j)
  let v := fun j => max (x j) (y j)
  have hu := (strictMono_pointwise_min_max n x y hx hy).1
  have hv := (strictMono_pointwise_min_max n x y hx hy).2
  have hun : ∀ j, 0 ≤ u j := fun j => le_min (hxn j) (hyn j)
  have hux : u ≤ x := fun _ => min_le_left _ _
  have huy : u ≤ y := fun _ => min_le_right _ _
  have hxv : x ≤ v := fun _ => le_max_left _ _
  have hyv : y ≤ v := fun _ => le_max_right _ _
  rcases lt_trichotomy (x i) (y i) with h | h | h
  · rw [Real.sign_of_neg (sub_neg.mpr h), neg_one_mul]
    have h1 := laguerreItoDrift_cooperative n d θ hθ y v hy hv hyn hyv
      i (by dsimp [v]; rw [max_eq_right h.le])
    have h2 := laguerreItoDrift_cooperative n d θ hθ u x hu hx hun hux
      i (by dsimp [u]; rw [min_eq_left h.le])
    linarith only [h1,h2]
  · rw [h, sub_self, Real.sign_zero, zero_mul]
    have huv : u ≤ v := fun _ => (min_le_left _ _).trans (le_max_left _ _)
    have hi : u i = v i := by dsimp [u,v]; rw [h,min_self,max_self]
    have hm := laguerreItoDrift_cooperative n d θ hθ u v hu hv hun huv i hi
    linarith only [hm]
  · rw [Real.sign_of_pos (sub_pos.mpr h), one_mul]
    have h1 := laguerreItoDrift_cooperative n d θ hθ x v hx hv hxn hxv
      i (by dsimp [v]; rw [max_eq_left h.le])
    have h2 := laguerreItoDrift_cooperative n d θ hθ u y hu hy hun huy
      i (by dsimp [u]; rw [min_eq_right h.le])
    linarith only [h1,h2]

lemma laguerreItoDrift_l1_dissipative (n : ℕ) (d θ : ℝ) (hθ : 0 ≤ θ)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxn : ∀ j, 0 ≤ x j) (hyn : ∀ j, 0 ≤ y j) :
    (∑ i, Real.sign (x i - y i) *
      (laguerreItoDrift n d θ x i - laguerreItoDrift n d θ y i)) ≤ 0 := by
  have hu := (strictMono_pointwise_min_max n x y hx hy).1
  have hv := (strictMono_pointwise_min_max n x y hx hy).2
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    laguerreItoDrift_sign_difference_le_lattice n d θ hθ x y hx hy hxn hyn i)
  rw [Finset.sum_sub_distrib,laguerreItoDrift_sum n d θ _ hv.injective,
    laguerreItoDrift_sum n d θ _ hu.injective,sub_self] at hs
  exact hs

lemma laguerreItoDrift_positive_difference_le_max (n : ℕ) (d θ : ℝ) (hθ : 0 ≤ θ)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxn : ∀ j, 0 ≤ x j) (hyn : ∀ j, 0 ≤ y j) (i : Fin n) :
    (if y i < x i then laguerreItoDrift n d θ x i - laguerreItoDrift n d θ y i else 0) ≤
      laguerreItoDrift n d θ (fun j => max (x j) (y j)) i - laguerreItoDrift n d θ y i := by
  have hv := (strictMono_pointwise_min_max n x y hx hy).2
  by_cases h : y i < x i
  · rw [ite_eq_left h]
    have hm := laguerreItoDrift_cooperative n d θ hθ x _ hx hv hxn
      (fun _ => le_max_left _ _) i (by rw [max_eq_left h.le])
    linarith only [hm]
  · rw [ite_eq_right h]
    have hm := laguerreItoDrift_cooperative n d θ hθ y _ hy hv hyn
      (fun _ => le_max_right _ _) i (by rw [max_eq_right (le_of_not_gt h)])
    linarith only [hm]

lemma laguerreItoDrift_positive_part_dissipative (n : ℕ) (d θ : ℝ) (hθ : 0 ≤ θ)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxn : ∀ j, 0 ≤ x j) (hyn : ∀ j, 0 ≤ y j) :
    (∑ i, if y i < x i then
      laguerreItoDrift n d θ x i - laguerreItoDrift n d θ y i else 0) ≤ 0 := by
  have hv := (strictMono_pointwise_min_max n x y hx hy).2
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    laguerreItoDrift_positive_difference_le_max n d θ hθ x y hx hy hxn hyn i)
  rw [Finset.sum_sub_distrib,laguerreItoDrift_sum n d θ _ hv.injective,
    laguerreItoDrift_sum n d θ _ hy.injective,sub_self] at hs
  exact hs

lemma laguerreItoDiffusion_sum_sub_sq_le (n : ℕ) (x y : Fin n → ℝ)
    (hxn : ∀ j, 0 ≤ x j) (hyn : ∀ j, 0 ≤ y j) :
    (∑ i, (laguerreItoDiffusion (x i) - laguerreItoDiffusion (y i)) ^ 2) ≤
      4 * ∑ i, |x i - y i| := by
  simpa only [Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => laguerreItoDiffusion_sub_sq_le (x i) (y i) (hxn i) (hyn i))

lemma laguerre_coupled_coefficient_bounds (n : ℕ) (d θ : ℝ) (hθ : 0 ≤ θ)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxn : ∀ j, 0 ≤ x j) (hyn : ∀ j, 0 ≤ y j) :
    ((∑ i, Real.sign (x i - y i) *
      (laguerreItoDrift n d θ x i - laguerreItoDrift n d θ y i)) ≤ 0) ∧
    ((∑ i, (laguerreItoDiffusion (x i) - laguerreItoDiffusion (y i)) ^ 2) ≤
      4 * ∑ i, |x i - y i|) :=
  ⟨laguerreItoDrift_l1_dissipative n d θ hθ x y hx hy hxn hyn,
    laguerreItoDiffusion_sum_sub_sq_le n x y hxn hyn⟩

lemma laguerre_coupled_coefficient_bounds_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (d θ : ℝ) (hθ : 0 ≤ θ)
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXn : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (hYn : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ Y t ω i)
    (hXo : ∀ᵐ ω ∂P, ∀ t, Monotone (X t ω))
    (hYo : ∀ᵐ ω ∂P, ∀ t, Monotone (Y t ω))
    (hXs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      Function.Injective (X r.toNNReal ω))
    (hYs : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      Function.Injective (Y r.toNNReal ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ((∑ i, Real.sign (X r.toNNReal ω i - Y r.toNNReal ω i) *
        (laguerreItoDrift n d θ (X r.toNNReal ω) i -
          laguerreItoDrift n d θ (Y r.toNNReal ω) i)) ≤ 0) ∧
      ((∑ i, (laguerreItoDiffusion (X r.toNNReal ω i) -
        laguerreItoDiffusion (Y r.toNNReal ω i)) ^ 2) ≤
          4 * ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i|) := by
  filter_upwards [hXn,hYn,hXo,hYo,hXs,hYs] with ω hxn hyn hxo hyo hxs hys
  filter_upwards [hxs,hys] with r hxr hyr
  exact laguerre_coupled_coefficient_bounds n d θ hθ _ _
    ((hxo _).strictMono_of_injective hxr) ((hyo _).strictMono_of_injective hyr)
    (hxn _) (hyn _)

/-- Actual local drift integrability and positive-time a.e. separation suffice;
no fixed-time strictness or boundedness of the chamber is assumed. -/
lemma laguerre_signed_drift_integral_nonpos (n : ℕ) (d θ : ℝ) (hθ : 0 ≤ θ)
    (x y : ℝ≥0 → Fin n → ℝ) (hxc : Continuous x) (hyc : Continuous y)
    (hxn : ∀ t i, 0 ≤ x t i) (hyn : ∀ t i, 0 ≤ y t i)
    (hxo : ∀ t, Monotone (x t)) (hyo : ∀ t, Monotone (y t))
    (hxs : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (x r.toNNReal))
    (hys : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (y r.toNNReal))
    (hxd : ∀ i s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (x r.toNNReal) i) volume s t)
    (hyd : ∀ i s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (y r.toNNReal) i) volume s t)
    (T : ℝ≥0) :
    (∀ i, IntegrableOn (fun r : ℝ => Real.sign (x r.toNNReal i - y r.toNNReal i) *
      (laguerreItoDrift n d θ (x r.toNNReal) i - laguerreItoDrift n d θ (y r.toNNReal) i))
        (Ioc (0 : ℝ) (T : ℝ))) ∧
    (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (x r.toNNReal i - y r.toNNReal i) *
      (laguerreItoDrift n d θ (x r.toNNReal) i - laguerreItoDrift n d θ (y r.toNNReal) i)) ≤ 0 := by
  have hi (i) : IntegrableOn (fun r : ℝ => Real.sign (x r.toNNReal i - y r.toNNReal i) *
      (laguerreItoDrift n d θ (x r.toNNReal) i - laguerreItoDrift n d θ (y r.toNNReal) i))
        (Ioc (0 : ℝ) (T : ℝ)) := by
    apply integrable_sign_mul
    · exact ((((continuous_apply i).comp hxc).sub ((continuous_apply i).comp hyc)).comp
        continuous_real_toNNReal).measurable
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
        ((hxd i 0 T).sub (hyd i 0 T))
  refine ⟨hi, ?_⟩
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_nonpos_of_ae
  have hs : Ioc (0 : ℝ) (T : ℝ) ⊆ Ioi 0 := fun _ hr => hr.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hxs,
    ae_restrict_of_ae_restrict_of_subset hs hys] with r hxr hyr
  exact laguerreItoDrift_l1_dissipative n d θ hθ _ _
    ((hxo _).strictMono_of_injective hxr) ((hyo _).strictMono_of_injective hyr)
    (hxn _) (hyn _)

end LaguerreGeneral.Internal
