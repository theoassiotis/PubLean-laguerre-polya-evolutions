module

public import OV.Factorisation
public import Mathlib.Topology.MetricSpace.Algebra

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

theorem quadraticProduct_entire {a : ℕ → ℝ} (ha : Summable (fun i => (a i) ^ 2)) :
    Differentiable ℂ (quadraticProduct a) := by
  have he : quadraticProduct a = fun z => canonicalProduct a z *
      Complex.exp (z ^ 2 / 2 * (↑(∑' i, (a i) ^ 2) : ℂ)) :=
    funext (quadraticProduct_eq_canonicalProduct ha)
  rw [he]
  exact (canonicalProduct_entire ha).mul (by fun_prop)

/-- Convergence of the two scalar moments gives local uniform convergence of
its exponential prefactor. -/
theorem prefactor_tendsto {g d : ℕ → ℝ} {γ δ : ℝ}
    (hg : Tendsto g atTop (𝓝 γ)) (hd : Tendsto d atTop (𝓝 δ)) :
    TendstoLocallyUniformlyOn
      (fun n (z : ℂ) => Complex.exp (-(g n : ℂ) * z - (d n : ℂ) / 2 * z ^ 2))
      (fun z : ℂ => Complex.exp (-(γ : ℂ) * z - (δ : ℂ) / 2 * z ^ 2)) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F (p : ℝ × ℝ) : C(K, ℂ) := ⟨fun z =>
    Complex.exp (-(p.1 : ℂ) * (z : ℂ) - (p.2 : ℂ) / 2 * (z : ℂ) ^ 2), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry F
    change Continuous (fun p : (ℝ × ℝ) × K =>
      Complex.exp (-(p.1.1 : ℂ) * (p.2 : ℂ) - (p.1.2 : ℂ) / 2 * (p.2 : ℂ) ^ 2))
    fun_prop
  have ht := hF.continuousAt.tendsto.comp (hg.prodMk_nhds hd)
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp ht

/-- Forward implication of Proposition 2.5, by cubic tail control rather than
Montel normality and Hadamard factorisation. -/
theorem Conditions.converges {size : ℕ → ℕ} {x : (N : ℕ) → Tuple (size N)} {ω : Parameters}
    (h : Conditions x ω) : Converges x ω := by
  have hC : 0 ≤ ω.delta + 1 := by have := ω.delta_nonneg; linarith
  have hbound : ∀ᶠ N in atTop, (x N).sumSq ≤ ω.delta + 1 :=
    h.2.2.2.eventually_le_const (lt_add_one _)
  have hp : TendstoLocallyUniformlyOn (fun N => quadraticProduct (x N).pos)
      (quadraticProduct ω.pos) atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    apply quadraticProduct_tendstoUniformlyOn hC h.1 _ hK
    filter_upwards [hbound] with N hN i
    exact ((x N).pos_rank_sq_le i).trans hN
  have hn : TendstoLocallyUniformlyOn (fun N => quadraticProduct (fun i => -(x N).neg i))
      (quadraticProduct (fun i => -ω.neg i)) atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    apply quadraticProduct_tendstoUniformlyOn hC (fun i => (h.2.1 i).neg) _ hK
    filter_upwards [hbound] with N hN i
    simpa only [neg_sq] using ((x N).neg_rank_sq_le i).trans hN
  have hg := prefactor_tendsto h.2.2.1 h.2.2.2
  have hnc : Summable (fun i => (-ω.neg i) ^ 2) := by simpa using ω.neg_sq_summable
  have hpc : ContinuousOn (quadraticProduct ω.pos) Set.univ := (quadraticProduct_entire ω.pos_sq_summable).continuous.continuousOn
  have hnc' : ContinuousOn (quadraticProduct (fun i => -ω.neg i)) Set.univ := (quadraticProduct_entire hnc).continuous.continuousOn
  have hgc : ContinuousOn
      (fun z : ℂ => Complex.exp (-(ω.gamma1 : ℂ) * z - (ω.delta : ℂ) / 2 * z ^ 2)) Set.univ :=
    (by fun_prop : Continuous _).continuousOn
  have ht := (hg.fun_mul₀ hp hgc hpc).fun_mul₀ hn (hgc.mul hpc) hnc'
  apply (ht.congr ?_).congr_right ?_
  · intro N z _
    exact ((x N).polynomial_eq_quadraticProduct z).symm
  · intro z _
    exact (E_eq_quadraticProduct ω z).symm

end OV
