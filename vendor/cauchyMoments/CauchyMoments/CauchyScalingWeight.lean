module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The residual growing Cauchy weight tends uniformly to one away from zero. -/

public section
noncomputable section
open Set Filter Topology
namespace CauchyMoments

theorem one_sub_rpow_neg_bound (u a : ℝ) (hu : 0≤u) (ha : 0≤a) :
    |1-(1+u)^(-a)|≤a*u := by
  have hb : 0<1+u := by linarith
  have hle := Real.rpow_le_one_of_one_le_of_nonpos (show 1≤1+u by linarith) (neg_nonpos.mpr ha)
  rw [abs_of_nonneg (sub_nonneg.mpr hle),Real.rpow_def_of_pos hb]
  have hl := Real.log_le_sub_one_of_pos hb
  have he := Real.add_one_le_exp (Real.log (1+u)*(-a))
  have hm := mul_le_mul_of_nonneg_left hl ha
  nlinarith only [he,hm]

@[expose] def cauchyScalingWeight (s : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (1+((((N+1:ℕ):ℝ)*x)^2)⁻¹)^(-s-((N+1:ℕ):ℝ))

theorem tendstoUniformlyOn_cauchyScalingWeight_Ici (s δ : ℝ) (hs : 0≤s) (hδ : 0<δ) :
    TendstoUniformlyOn (cauchyScalingWeight s) (fun _ : ℝ => 1) atTop (Ici δ) := by
  have ht : Tendsto (fun N : ℕ => (s/(((N+1:ℕ):ℝ)^2)+1/((N+1:ℕ):ℝ))/δ^2) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hq := (((h.pow 2).const_mul s).add h).div_const (δ^2)
    convert hq using 1
    · funext N
      push_cast
      field_simp
    · norm_num
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually (eventually_lt_nhds hε)] with N hN x hx
  have hM : 0<((N+1:ℕ):ℝ) := by positivity
  have hx0 : 0<x := hδ.trans_le hx
  rw [Real.dist_eq]
  apply lt_of_le_of_lt ?_ hN
  change |1-(1+((((N+1:ℕ):ℝ)*x)^2)⁻¹)^(-s-((N+1:ℕ):ℝ))|≤
    (s/(((N+1:ℕ):ℝ)^2)+1/((N+1:ℕ):ℝ))/δ^2
  calc
    _ ≤ (s+((N+1:ℕ):ℝ))*((((N+1:ℕ):ℝ)*x)^2)⁻¹ := by
      rw [show -s-((N+1:ℕ):ℝ)= -(s+((N+1:ℕ):ℝ)) by ring]
      exact one_sub_rpow_neg_bound _ _ (by positivity) (by positivity)
    _ = (s/(((N+1:ℕ):ℝ)^2)+1/((N+1:ℕ):ℝ)) /x^2 := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ)
      (sq_le_sq₀ hδ.le hx0.le |>.mpr hx)

theorem tendstoUniformlyOn_cauchyScalingWeight (s : ℝ) (hs : 0≤s)
    (K : Set ℝ) (hK : IsCompact K) (hKpos : K⊆Ioi 0) :
    TendstoUniformlyOn (cauchyScalingWeight s) (fun _ : ℝ => 1) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact fun _ _ => Eventually.of_forall (fun _ _ hx => False.elim hx)
  obtain ⟨δ,hδ,hmin⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
  exact (tendstoUniformlyOn_cauchyScalingWeight_Ici s δ hs (hKpos hδ)).mono (fun _ hx => hmin hx)

theorem tendstoLocallyUniformlyOn_cauchyScalingWeight (s : ℝ) (hs : 0≤s) :
    TendstoLocallyUniformlyOn (cauchyScalingWeight s) (fun _ : ℝ => 1) atTop (Ioi 0) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi]
  intro K hKpos hK
  exact tendstoUniformlyOn_cauchyScalingWeight s hs K hK hKpos

end CauchyMoments
end
