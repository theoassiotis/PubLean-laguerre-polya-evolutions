module

public import GLNSpde.Finite.ParticleIto
public import GLNSpde.Stochastic.StoppedMartingale

/-! Finite sums of canonical integrals give a local martingale on a target
law when the target supplies a common localizing sequence and the
integrands have deterministic bounds on its stopped prefixes. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open LaguerreGeneral.Internal

namespace GLNSpde

open Draft

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration Time mΩ}

theorem ae_eq_all_times_of_continuous {E : Type*} [TopologicalSpace E] [T2Space E]
    {X Y : Time → Ω → E} (hX : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hY : ∀ᵐ ω ∂P, Continuous (Y · ω))
    (he : ∀ t, X t =ᵐ[P] Y t) : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense Time
  let : Countable s := hs.to_subtype
  filter_upwards [hX, hY, ae_all_iff.mpr fun t : s => he t.1] with ω hxc hyc h
  have heq : EqOn (X · ω) (Y · ω) s := fun _ ht => h ⟨_, ht⟩
  have hc := heq.closure hxc hyc
  exact fun t => hc (hd.closure_eq.symm ▸ mem_univ t)

private theorem martingale_finsetSum {ι : Type} (s : Finset ι) [IsFiniteMeasure P]
    (G : ι → Process Ω ℝ) (hG : ∀ j ∈ s, Martingale (G j) F P) :
    Martingale (fun t ω => ∑ j ∈ s, G j t ω) F P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert martingale_zero ℝ F P using 1
    funext t ω
    simp only [Finset.sum_empty, Pi.zero_apply]
  | insert i s hi ih =>
    have h := (hG i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hG j (Finset.mem_insert_of_mem hj)))
    convert h using 1
    funext t ω
    simp only [Finset.sum_insert hi, Pi.add_apply]

/-- Stochastic localization on a pushed-forward law. The stopping times are
given on that law, while the integrands and their checked bounds are on the
Brownian realization. All positive stopped prefixes are bounded. At a
zero stopping time both the target and integrals start from zero. -/
theorem isLocalMartingale_map_of_finite_ito
    {n : ℕ} {B : Fin n → Ω → Path ℝ} [IsProbabilityMeasure P]
    {Ξ : Type} {mΞ : MeasurableSpace Ξ} {G : Filtration Time mΞ} {Z : Ω → Ξ}
    (hZ : Measurable Z) (hFil : ∀ t, (G t).comap Z ≤ F t)
    (hB : isBrownianFamily P F B) {ι : Type} [Fintype ι]
    (d : ι → Fin n) (K : ι → Process Ω ℝ) (hKa : ∀ j, StronglyAdapted F (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (M : Process Ξ ℝ) (hMa : StronglyAdapted G M)
    (hMc : ∀ ξ, Continuous (fun t => M t ξ)) (hM0 : ∀ ξ, M 0 ξ = 0)
    (hEq : ∀ t, (fun ω => M t (Z ω)) =ᵐ[P] fun ω =>
      ∑ j, driverIto hB (d j) (K j) (hKa j) (hKc j) t ω)
    (τ : ℕ → Ξ → Time)
    (hτ : ∀ k, IsStoppingTime G (fun ξ => (τ k ξ : WithTop Time)))
    (hmono : ∀ ξ, Monotone (fun k => τ k ξ))
    (horizon : ∀ ξ (k : ℕ), ∀ᶠ j in atTop, (k : Time) ≤ τ j ξ)
    (hbound : ∀ k, ∃ N : ℕ, ∀ᵐ ω ∂P, 0 < τ k (Z ω) →
      ∀ j t, t ≤ τ k (Z ω) → ‖K j t ω‖ ≤ (N : ℝ)) :
    isLocalMartingale (P.map Z) G M := by
  classical
  have hSpec (j : ι) := continuousLocalIto_spec (hB.2.2.1 (d j)) F
    (isBrownianFamily_stronglyAdapted hB (d j)) (isBrownianFamily_increment_indep hB (d j))
    (K j) (hKa j) (hKc j)
  have hJc : ∀ᵐ ω ∂P, Continuous (fun t => ∑ j,
      driverIto hB (d j) (K j) (hKa j) (hKc j) t ω) := by
    filter_upwards [ae_all_iff.mpr fun j => (hSpec j).2.1] with ω hω
    exact continuous_finsetSum _ fun j _ => hω j
  have heq := ae_eq_all_times_of_continuous
    (Eventually.of_forall fun ω => hMc (Z ω)) hJc hEq
  choose I hI hprefix using fun j => (hSpec j).2.2
  have hI0 (j : ι) (N : ℕ) : ∀ᵐ ω ∂P, I j N 0 ω = 0 := by
    obtain ⟨U, hU, hIU⟩ := (hI j N).2.2.2.2 0
    exact hIU.trans (ito_terminal_cutoff_zero (hB.2.2.1 (d j)).toIsPreBrownianReal F
      (isBrownianFamily_stronglyAdapted hB (d j)) (isBrownianFamily_increment_indep hB (d j)) _ U hU)
  use fun k ξ => (τ k ξ : WithTop Time)
  refine ⟨hτ, Eventually.of_forall fun ξ => ⟨?_, ?_⟩, ?_⟩
  · exact fun a b hab => WithTop.coe_le_coe.mpr (hmono ξ hab)
  · exact fun k => (horizon ξ k).mono fun _ h => WithTop.coe_le_coe.mpr h
  intro k
  let σ : Ξ → WithTop Time := fun ξ => (τ k ξ : WithTop Time)
  let σ' : Ω → WithTop Time := σ ∘ Z
  have hσ' : IsStoppingTime F σ' := by
    intro t
    exact hFil t _ ⟨{ξ | σ ξ ≤ t}, hτ k t, rfl⟩
  have hMa' : StronglyAdapted F (fun t ω => M t (Z ω)) := fun t =>
    (hMa t).comp_measurable (measurable_iff_comap_le.mpr (hFil t))
  obtain ⟨N, hb⟩ := hbound k
  let C : Process Ω ℝ := fun t ω => ∑ j, I j N t ω
  have hCm : Martingale C F P := martingale_finsetSum _ (fun j => I j N) (fun j _ => (hI j N).2.1)
  have hCc : ∀ᵐ ω ∂P, Continuous (C · ω) := by
    filter_upwards [ae_all_iff.mpr fun j => (hI j N).2.2.1] with ω hc
    exact continuous_finsetSum _ (fun j _ => hc j)
  have hStop (t : Time) : stoppedProcess C σ' t =ᵐ[P]
      stoppedProcess (fun t ω => M t (Z ω)) σ' t := by
    filter_upwards [hb, heq, ae_all_iff.mpr hprefix, ae_all_iff.mpr fun j => hI0 j N]
      with ω hboundω heqω hp hz
    have hs : (min (t : WithTop Time) (σ' ω)).untopA = min t (τ k (Z ω)) := by
      simp only [σ', Function.comp_apply, σ, ← WithTop.coe_min,
        WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    simp only [stoppedProcess, hs]
    by_cases h : τ k (Z ω) = 0
    · simp [h, C, hM0, hz]
    have hpos : 0 < τ k (Z ω) := pos_iff_ne_zero.mpr h
    rw [heqω (min t (τ k (Z ω)))]
    apply Finset.sum_congr rfl
    intro j _
    exact (hp j (τ k (Z ω)) N (hboundω hpos j) _ (min_le_right _ _)).symm
  exact martingale_of_map hZ hFil (hMa.stoppedProcess hMc (hτ k))
    (martingale_stoppedProcess_of_ae_eq hMa' (fun ω => hMc (Z ω)) hCm hCc hσ' hStop)

end GLNSpde
