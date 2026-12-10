module

public import LaguerrePolyaEvolutions.SignedDual
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.WithTop

/-! The signed-dual exit times in Lemma 3.2 of Assiotis–Li, arXiv:2611.08073v1.
The amplitude threshold is expressed by a coordinate attaining it, as in
the finite maximum of absolute values in the paper. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open GLNSpde.Draft
open scoped NNReal Topology

namespace LaguerrePolyaEvolutions

/-- The first time outside the prescribed sign chamber or at the amplitude
threshold. The infimum of no exit times is `⊤`. -/
def signedDualExit {n : ℕ} (ℓ : Fin (n + 1)) (p : Path (Fin n → ℝ)) (m : ℕ) : WithTop Time :=
  sInf {a | ∃ t : Time, a = (t : WithTop Time) ∧
    (p t ∉ signedDualChamber ℓ ∨ ∃ i : Fin n, (m : ℝ) ≤ |p t i|)}

theorem signedDualExit_mono {n : ℕ} (ℓ : Fin (n + 1)) (p : Path (Fin n → ℝ)) :
    Monotone (signedDualExit ℓ p) := by
  intro m k hmk
  apply sInf_le_sInf
  rintro _ ⟨t, rfl, h⟩
  exact ⟨t, rfl, h.imp id (fun ⟨i, hi⟩ => ⟨i, (Nat.cast_le.mpr hmk).trans hi⟩)⟩

theorem signedDualExit_eq_top_iff {n : ℕ} (ℓ : Fin (n + 1)) (p : Path (Fin n → ℝ)) (m : ℕ) :
    signedDualExit ℓ p m = ⊤ ↔ ∀ t : Time, p t ∈ signedDualChamber ℓ ∧ ∀ i : Fin n, |p t i| < (m : ℝ) := by
  constructor
  · intro h t
    have hno : ¬ (p t ∉ signedDualChamber ℓ ∨ ∃ i : Fin n, (m : ℝ) ≤ |p t i|) := by
      intro ht
      have hle : signedDualExit ℓ p m ≤ (t : WithTop Time) := sInf_le ⟨t, rfl, ht⟩
      rw [h] at hle
      exact (WithTop.coe_lt_top t).not_ge hle
    exact ⟨not_not.mp (fun hc => hno (Or.inl hc)),
      fun i => lt_of_not_ge fun hi => hno (Or.inr ⟨i, hi⟩)⟩
  · intro h
    have he : {a : WithTop Time | ∃ t : Time, a = (t : WithTop Time) ∧
        (p t ∉ signedDualChamber ℓ ∨ ∃ i : Fin n, (m : ℝ) ≤ |p t i|)} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨t, rfl, ht⟩
      exact ht.elim (fun hn => hn (h t).1) (fun ⟨i, hi⟩ => hi.not_gt ((h t).2 i))
    rw [signedDualExit, he, sInf_empty]

/-- From any signed dual law, all sufficiently large thresholds keep any
given finite horizon strictly before the first exit. -/
theorem SignedDualLawSpec.signedDualExit_eventually_gt {n : ℕ} {a : ℝ} {ℓ : Fin (n + 1)}
    {u : Fin n → ℝ} {μ : PathLaw (Fin n → ℝ)} (hμ : SignedDualLawSpec a ℓ u μ) :
    ∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))), ∀ T : Time,
      ∀ᶠ m in atTop, (T : WithTop Time) < signedDualExit ℓ p m := by
  filter_upwards [hμ.compact_nonexit] with p hp T
  obtain ⟨K, hK, hchamber, hT⟩ := hp (T + 1)
  obtain ⟨C, hC⟩ := hK.bddAbove_image continuous_norm.continuousOn
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hnorm (t : Time) (ht : t ≤ T + 1) : ‖p t‖ < (m : ℝ) :=
    (hC (mem_image_of_mem norm (hT t ht))).trans_lt hm
  have hlow : ((T + 1 : Time) : WithTop Time) ≤ signedDualExit ℓ p m := by
    apply le_sInf
    rintro _ ⟨t, rfl, ht⟩
    apply WithTop.coe_le_coe.mpr
    by_contra! hlt
    refine ht.elim (fun hc => hc (hchamber (hT t hlt.le))) ?_
    rintro ⟨i, hi⟩
    have hi' : |p t i| ≤ ‖p t‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (p t) i
    exact hi.not_gt (hi'.trans_lt (hnorm t hlt.le))
  have hTlt : (T : WithTop Time) < signedDualExit ℓ p m :=
    (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right T zero_lt_one)).trans_le hlow
  exact eventually_atTop.mpr ⟨m, fun k hk => hTlt.trans_le (signedDualExit_mono ℓ p hk)⟩

/-- The exit sequence diverges to infinity in the order topology. -/
theorem SignedDualLawSpec.signedDualExit_tendsto {n : ℕ} {a : ℝ} {ℓ : Fin (n + 1)}
    {u : Fin n → ℝ} {μ : PathLaw (Fin n → ℝ)} (hμ : SignedDualLawSpec a ℓ u μ) :
    ∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))), Tendsto (signedDualExit ℓ p) atTop (𝓝 ⊤) :=
  hμ.signedDualExit_eventually_gt.mono fun p hp => (WithTop.tendsto_nhds_top_iff (signedDualExit ℓ p)).mpr hp

/-- The exit sequence is increasing and its supremum is infinity almost surely. -/
theorem signedDualExit_exhaustion {n : ℕ} {a : ℝ} {ℓ : Fin (n + 1)}
    {u : Fin n → ℝ} {μ : PathLaw (Fin n → ℝ)} (hμ : SignedDualLawSpec a ℓ u μ) :
    ∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))),
      Monotone (signedDualExit ℓ p) ∧ iSup (signedDualExit ℓ p) = ⊤ :=
  hμ.signedDualExit_tendsto.mono fun p hp =>
    ⟨signedDualExit_mono ℓ p, tendsto_nhds_unique (tendsto_atTop_iSup (signedDualExit_mono ℓ p)) hp⟩

end LaguerrePolyaEvolutions
