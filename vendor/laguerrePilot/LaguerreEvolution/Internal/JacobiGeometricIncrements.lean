module

public import LaguerreEvolution.Internal.JacobiPathControlBounds
public import LaguerreEvolution.Internal.JacobiNoiseRegularization
public import LaguerreEvolution.Internal.ItoQuadraticEnergy
public import LaguerreEvolution.Internal.GeometricMartingaleControl
import Mathlib.Tactic

/-! Conditional path control for actual fast Jacobi families. The subsequent
initial-data constructor supplies every family, class and geometric estimate. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_fast_family_uniform_increments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (d : ℕ) (B : Fin d → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b θ δ : ℝ) (hδ : 0 < δ) (ε : ℕ → ℝ) (hε : ∀ k, 0 ≤ ε k)
    (X : ℕ → ℝ≥0 → Ω → Fin d → ℝ)
    (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX : ∀ k, ∀ᵐ ω ∂P, ∀ t, X k t ω ∈ Icc (0 : Fin d → ℝ) 1)
    (hL1 : ∀ (k : ℕ) (t : ℝ≥0), t ≤ ((k+1 : ℕ) : ℝ≥0) →
      (∫ ω,∑ i,|X (k+1) t ω i-X k t ω i| ∂P)<(1/4 : ℝ)^k)
    (N : ℕ → Fin d → ℝ≥0 → Ω → ℝ)
    (hNm : ∀ k i, Martingale (N k i) ℱ P)
    (hNc : ∀ k i, ∀ᵐ ω ∂P, Continuous (fun t => N k i t ω))
    (hN2 : ∀ k i t, MemLp (N k i t) 2 P)
    (hNH : ∀ k i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
        (fun t ω => jacobiNoiseRegularization (ε (k+1)) (X (k+1) t ω i)-
          jacobiNoiseRegularization (ε k) (X k t ω i)) S ∧
      N k i S=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hEq : ∀ k i, ∀ᵐ ω ∂P, ∀ S, X (k+1) S ω i-X k S ω i=
      (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization d a b θ δ (X (k+1) r.toNNReal ω) i-
        jacobiDriftRegularization d a b θ δ (X k r.toNNReal ω) i)+N k i S ω)
    (hNe : ∀ (k : ℕ) i (t : ℝ≥0), t ≤ ((k+1 : ℕ) : ℝ≥0) →
      (∫ ω,N k i t ω^2 ∂P)<(1/4 : ℝ)^k) :
    ∀ (m : ℕ) (i : Fin d), ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
      ‖X (k+2) t ω i-X (k+1) t ω i‖ ≤ 2*(3/4 : ℝ)^k := by
  intro m i
  let C : ℝ := ((d : ℝ)+1+4*m)*(4 : ℝ)^m
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hC1 : 1 ≤ C := by
    have ha : (1 : ℝ) ≤ d+1+4*m := by
      linarith only [show (0 : ℝ) ≤ d from Nat.cast_nonneg d,show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    have hp : (1 : ℝ) ≤ 4^m := one_le_pow₀ (by norm_num)
    exact (by simpa only [one_mul] using mul_le_mul ha hp (by norm_num) (by positivity))
  have hpref (k : ℕ) (hk : k ≤ m) : (d : ℝ)+1+4*m ≤ C*(1/4 : ℝ)^k := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/4) k)
    have he : (4 : ℝ)^k*(1/4 : ℝ)^k=1 := by rw [← mul_pow]; norm_num
    rw [he] at h
    calc
      _ = ((d : ℝ)+1+4*m)*1 := by ring
      _ ≤ ((d : ℝ)+1+4*m)*((4 : ℝ)^m*(1/4 : ℝ)^k) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by dsimp only [C]; ring
  have hlate (k : ℕ) (hk : m ≤ k) (s : ℝ≥0) (hs : s ≤ (m : ℝ≥0)) :
      s ≤ ((k+1 : ℕ) : ℝ≥0) := hs.trans (by exact_mod_cast hk.trans (Nat.le_succ k))
  have hUcap (k : ℕ) (s : ℝ≥0) : (∫ ω,∑ j,|X (k+1) s ω j-X k s ω j| ∂P) ≤ d := by
    have h := integral_mono_of_nonneg (μ:=P)
      (Eventually.of_forall fun ω => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (integrable_const (d : ℝ)) (by
        filter_upwards [hX (k+1),hX k] with ω hx hy
        exact (unitCube_l1_distance_bound d _ _ (hx s) (hy s)).2)
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hUr (k : ℕ) (s : ℝ≥0) (hs : s ≤ (m : ℝ≥0)) :
      (∫ ω,∑ j,|X (k+1) s ω j-X k s ω j| ∂P) ≤ C*(1/4 : ℝ)^k := by
    by_cases hk : m ≤ k
    · exact (hL1 k s (hlate k hk s hs)).le.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 (pow_nonneg (by norm_num) k))
    · calc
        _ ≤ (d : ℝ) := hUcap k s
        _ ≤ (d : ℝ)+1+4*(m : ℝ) := by linarith only [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
        _ ≤ _ := hpref k (Nat.le_of_lt (Nat.lt_of_not_ge hk))
  have hNglobal (k : ℕ) (s : ℝ≥0) : (∫ ω,N k i s ω^2 ∂P) ≤ 4*s := by
    obtain ⟨H,hH,hM⟩ := hNH k i s
    have hb : ∀ᵐ ω ∂P, ∀ t,
        ‖jacobiNoiseRegularization (ε (k+1)) (X (k+1) t ω i)-
          jacobiNoiseRegularization (ε k) (X k t ω i)‖ ≤ ((2 : ℝ≥0) : ℝ) := by
      apply Eventually.of_forall
      intro ω t
      change ‖jacobiNoiseRegularization (ε (k+1)) (X (k+1) t ω i)-
        jacobiNoiseRegularization (ε k) (X k t ω i)‖ ≤ (2 : ℝ)
      exact (norm_sub_le _ _).trans (by linarith only
        [jacobiNoiseRegularization_bound (ε (k+1)) (hε (k+1)) (X (k+1) t ω i),
          jacobiNoiseRegularization_bound (ε k) (hε k) (X k t ω i)])
    have h := bounded_cutoff_terminal_energy_le (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) _ 2 s hb H hH
    rw [← integral_congr_ae (hM.mono fun _ he => congrArg (fun z : ℝ => z^2) he)] at h
    simpa only [NNReal.coe_ofNat,show (2 : ℝ)^2=4 by norm_num] using h
  have hNr (k : ℕ) (s : ℝ≥0) (hs : s ≤ (m : ℝ≥0)) :
      (∫ ω,N k i s ω^2 ∂P) ≤ C*(1/4 : ℝ)^k := by
    by_cases hk : m ≤ k
    · exact (hNe k i s (hlate k hk s hs)).le.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 (pow_nonneg (by norm_num) k))
    · calc
        _ ≤ 4*(s : ℝ) := hNglobal k s
        _ ≤ 4*(m : ℝ) := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)
        _ ≤ (d : ℝ)+1+4*(m : ℝ) := by linarith only [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
        _ ≤ _ := hpref k (Nat.le_of_lt (Nat.lt_of_not_ge hk))
  have hnoise := ae_eventually_martingale_small_on_horizon ℱ (fun k => N k i)
    (fun k => hNm k i) (fun k => hNc k i) (fun k t => hN2 k i t) (m : ℝ≥0) C hC hNr
  let L : ℝ := 2*|θ| * (|a+b|+d*(6/δ^2+8/δ^4))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let V := fun k ω => ∫ r in Ioc (0 : ℝ) (m : ℝ),∑ j,|X (k+1) r.toNNReal ω j-X k r.toNNReal ω j|
  let F := fun k ω => L*V k ω
  have hV (k : ℕ) := unitCube_l1_time_primitive_energy ℱ d (X (k+1)) (X k)
    (hXa (k+1)) (hXa k) (hXc (k+1)) (hXc k) (hX (k+1)) (hX k) (m : ℝ≥0)
  have hVr (k : ℕ) : (∫ ω,V k ω^2 ∂P) ≤ d*(m : ℝ)^2*C*(1/4 : ℝ)^k := by
    have hi := integral_mono_of_nonneg (μ:=volume.restrict (Ioc (0 : ℝ) (m : ℝ)))
      (Eventually.of_forall fun r => integral_nonneg fun ω => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (integrable_const (C*(1/4 : ℝ)^k)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact hUr k r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2))
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (Nat.cast_nonneg m),sub_zero,smul_eq_mul] at hi
    calc
      _ ≤ d*(m : ℝ)*(∫ r in Ioc (0 : ℝ) (m : ℝ),∫ ω,∑ j,|X (k+1) r.toNNReal ω j-X k r.toNNReal ω j| ∂P) :=
        (hV k).2
      _ ≤ d*(m : ℝ)*(m*(C*(1/4 : ℝ)^k)) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by ring
  have hF2 (k : ℕ) : MemLp (F k) 2 P := (hV k).1.const_mul L
  let CF := L^2*d*(m : ℝ)^2*C
  have hCF : 0 ≤ CF := by dsimp only [CF]; positivity
  have hFr (k : ℕ) : (∫ ω,F k ω^2 ∂P) ≤ CF*(1/4 : ℝ)^k := by
    have h := mul_le_mul_of_nonneg_left (hVr k) (sq_nonneg L)
    simpa only [F,mul_pow,integral_const_mul,CF,mul_assoc] using h
  have hdrift := ae_eventually_norm_small_of_geometric_energy F hF2 CF hCF hFr
  filter_upwards [hdrift,hnoise,ae_all_iff.mpr (fun k => hEq k i),ae_all_iff.mpr hXc] with ω hFω hNω heq hxc
  have hadj : ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
      ‖X (k+1) t ω i-X k t ω i‖ ≤ 2*(3/4 : ℝ)^k := by
    filter_upwards [hFω,hNω] with k hFk hNk t ht
    have hd := jacobi_regularized_prefix_drift_bound d a b θ δ hδ
      (fun t => X (k+1) t ω) (fun t => X k t ω) (hxc (k+1)) (hxc k) (m : ℝ≥0) t ht i
    have hdb : ‖∫ r in Ioc (0 : ℝ) (t : ℝ),jacobiDriftRegularization d a b θ δ (X (k+1) r.toNNReal ω) i-
        jacobiDriftRegularization d a b θ δ (X k r.toNNReal ω) i‖ ≤ F k ω := by
      simpa only [NNReal.coe_natCast,Real.norm_eq_abs,F,V,L] using hd
    rw [heq k t]
    calc
      _ ≤ ‖∫ r in Ioc (0 : ℝ) (t : ℝ),jacobiDriftRegularization d a b θ δ (X (k+1) r.toNNReal ω) i-
          jacobiDriftRegularization d a b θ δ (X k r.toNNReal ω) i‖+‖N k i t ω‖ := norm_add_le _ _
      _ ≤ F k ω+(3/4 : ℝ)^k := add_le_add hdb (hNk t ht)
      _ ≤ ‖F k ω‖+(3/4 : ℝ)^k := add_le_add (by
          simpa only [Real.norm_eq_abs] using le_abs_self (F k ω)) le_rfl
      _ ≤ _ := by linarith only [hFk]
  obtain ⟨K,hK⟩ := eventually_atTop.mp hadj
  apply eventually_atTop.mpr
  refine ⟨K,?_⟩
  intro k hk t ht
  have h := hK (k+1) (hk.trans (Nat.le_succ k)) t ht
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  apply h.trans
  rw [pow_succ]
  nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/4) k]

end LaguerreGeneral.Internal
