module

public import OV.Proposition25
public import OV.StateSpaces
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Parameters as entire functions with the compact-open topology

The forward continuity used in Assiotis Proposition 5.6, arXiv:2202.03362v3.
The parameter topology is the existing coordinate topology on Omega-hat.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace OV
namespace Parameters

/-- Rank bound for either ordered nonnegative square-summable coordinate sequence. -/
theorem rank_sq_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hao : Antitone a)
    (has : Summable (fun i => (a i) ^ 2)) (i : ℕ) :
    ((i : ℝ) + 1) * (a i) ^ 2 ≤ ∑' j, (a j) ^ 2 := by
  calc
    _ = ∑ _j ∈ range (i + 1), (a i) ^ 2 := by simp
    _ ≤ ∑ j ∈ range (i + 1), (a j) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_pow_left₀ (ha i) (hao (by have := mem_range.mp hj; omega)) 2
    _ ≤ _ := has.sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem pos_rank_sq_le (ω : Parameters) (i : ℕ) :
    ((i : ℝ) + 1) * (ω.pos i) ^ 2 ≤ ω.delta := by
  have h := rank_sq_le ω.pos_nonneg ω.pos_ordered ω.pos_sq_summable i
  have hn : 0 ≤ ∑' j, (ω.neg j) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  linarith [ω.square_sum_le]

theorem neg_rank_sq_le (ω : Parameters) (i : ℕ) :
    ((i : ℝ) + 1) * (ω.neg i) ^ 2 ≤ ω.delta := by
  have h := rank_sq_le ω.neg_nonneg ω.neg_ordered ω.neg_sq_summable i
  have hp : 0 ≤ ∑' j, (ω.pos j) ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  linarith [ω.square_sum_le]

end Parameters

/-- Coordinate-convergent parameters give locally uniform convergence of the
explicit canonical products. Delta, rather than gamma2, is the continuous coordinate. -/
theorem E_tendstoLocallyUniformlyOn {ω : ℕ → Parameters} {ν : Parameters}
    (h : Tendsto ω atTop (𝓝 ν)) :
    TendstoLocallyUniformlyOn (fun n => E (ω n)) (E ν) atTop univ := by
  have hp (i : ℕ) := ((Parameters.continuous_pos i).tendsto ν).comp h
  have hn (i : ℕ) := ((Parameters.continuous_neg i).tendsto ν).comp h
  have hg := (Parameters.continuous_gamma1.tendsto ν).comp h
  have hd := (Parameters.continuous_delta.tendsto ν).comp h
  have hC : 0 ≤ ν.delta + 1 := by linarith [ν.delta_nonneg]
  have hb : ∀ᶠ n in atTop, (ω n).delta ≤ ν.delta + 1 :=
    hd.eventually_le_const (lt_add_one _)
  have hpos : TendstoLocallyUniformlyOn (fun n => quadraticProduct (ω n).pos)
      (quadraticProduct ν.pos) atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    apply quadraticProduct_tendstoUniformlyOn hC hp _ hK
    filter_upwards [hb] with n hnb i
    exact ((ω n).pos_rank_sq_le i).trans hnb
  have hneg : TendstoLocallyUniformlyOn (fun n => quadraticProduct (fun i => -(ω n).neg i))
      (quadraticProduct (fun i => -ν.neg i)) atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    apply quadraticProduct_tendstoUniformlyOn hC (fun i => (hn i).neg) _ hK
    filter_upwards [hb] with n hnb i
    simpa only [neg_sq, Function.comp_apply] using ((ω n).neg_rank_sq_le i).trans hnb
  have hnc : Summable (fun i => (-ν.neg i) ^ 2) := by simpa using ν.neg_sq_summable
  have hpc := (quadraticProduct_entire ν.pos_sq_summable).continuous.continuousOn (s := univ)
  have hnc' := (quadraticProduct_entire hnc).continuous.continuousOn (s := univ)
  have hgc : ContinuousOn
      (fun z : ℂ => Complex.exp (-(ν.gamma1 : ℂ) * z - (ν.delta : ℂ) / 2 * z ^ 2)) univ :=
    (by fun_prop : Continuous _).continuousOn
  have ht := ((prefactor_tendsto hg hd).fun_mul₀ hpos hgc hpc).fun_mul₀ hneg (hgc.mul hpc) hnc'
  apply (ht.congr ?_).congr_right ?_
  · intro n z _
    exact (E_eq_quadraticProduct (ω n) z).symm
  · intro z _
    exact (E_eq_quadraticProduct ν z).symm

/-- Equation (1) as a continuous function on C, with its usual compact-open topology. -/
noncomputable def EContinuous (ω : Parameters) : C(ℂ, ℂ) := ⟨E ω, (E_entire ω).continuous⟩

@[simp] theorem EContinuous_apply (ω : Parameters) (z : ℂ) : EContinuous ω z = E ω z := rfl

theorem continuous_EContinuous : Continuous EContinuous := by
  apply continuous_iff_seqContinuous.mpr
  intro ω ν h
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp
    (E_tendstoLocallyUniformlyOn h) K (subset_univ K) hK

/-- Both coordinate sequences and the first two derivatives determine all parameters. -/
theorem E_injective : Function.Injective E := by
  intro ω ν he
  obtain ⟨hp, hn⟩ := E_coordinates_injective he
  have hgC : -(ω.gamma1 : ℂ) = -(ν.gamma1 : ℂ) := by
    simpa only [(E_jet ω).first.deriv, (E_jet ν).first.deriv] using
      congrArg (fun f : ℂ → ℂ => deriv f 0) he
  have hg : ω.gamma1 = ν.gamma1 := by exact_mod_cast neg_injective hgC
  have hdC : (ω.gamma1 : ℂ) ^ 2 - (ω.delta : ℂ) =
      (ν.gamma1 : ℂ) ^ 2 - (ν.delta : ℂ) := by
    simpa only [(E_jet ω).second.deriv, (E_jet ν).second.deriv] using
      congrArg (fun f : ℂ → ℂ => deriv (deriv f) 0) he
  rw [hg] at hdC
  have hd' : (ω.delta : ℂ) = (ν.delta : ℂ) := sub_right_inj.mp hdC
  have hd : ω.delta = ν.delta := Complex.ofReal_injective hd'
  apply Parameters.coordinates_injective
  exact Prod.ext (Prod.ext hp hn) (Prod.ext hg hd)

theorem EContinuous_injective : Function.Injective EContinuous := by
  intro ω ν h
  apply E_injective
  exact congrArg (fun f : C(ℂ, ℂ) => (f : ℂ → ℂ)) h

end OV
