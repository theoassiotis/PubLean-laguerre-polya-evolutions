module

public import HuaPickrell.Definitions
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Tactic

/-! Compact sets in the topology of the graph-of-spectra boundary in §2.1. -/

public section

open Filter Set Topology TopologicalSpace
open scoped BigOperators

namespace HuaPickrell

private theorem mem_boundary_iff_partialSums (w : BoundaryCoordinates) :
    w ∈ range (Subtype.val : Boundary → BoundaryCoordinates) ↔
      Antitone w.1 ∧ Antitone w.2.1 ∧ (∀ k, 0 ≤ w.1 k) ∧ (∀ k, 0 ≤ w.2.1 k) ∧
        ∀ m : ℕ, (∑ k ∈ Finset.range m, (w.1 k ^ 2 + w.2.1 k ^ 2)) ≤ w.2.2.2 := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄, hp, hn, hδ⟩ := v.property
    refine ⟨h₁, h₂, h₃, h₄, fun m => ?_⟩
    rw [Finset.sum_add_distrib]
    exact (add_le_add (hp.sum_le_tsum _ fun i _ => sq_nonneg (v.val.1 i))
      (hn.sum_le_tsum _ fun i _ => sq_nonneg (v.val.2.1 i))).trans hδ
  · rintro ⟨h₁, h₂, h₃, h₄, hδ⟩
    have hnn (k : ℕ) : 0 ≤ w.1 k ^ 2 + w.2.1 k ^ 2 := by positivity
    have hsum : Summable (fun k => w.1 k ^ 2 + w.2.1 k ^ 2) :=
      summable_of_sum_range_le hnn hδ
    have hp : Summable (fun k => w.1 k ^ 2) :=
      hsum.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => le_add_of_nonneg_right (sq_nonneg _))
    have hn : Summable (fun k => w.2.1 k ^ 2) :=
      hsum.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => le_add_of_nonneg_left (sq_nonneg _))
    refine ⟨⟨w, h₁, h₂, h₃, h₄, hp, hn, ?_⟩, rfl⟩
    rw [← hp.tsum_add hn]
    exact Real.tsum_le_of_sum_range_le hnn hδ

theorem isClosed_range_boundary_val :
    IsClosed (range (Subtype.val : Boundary → BoundaryCoordinates)) := by
  have hp (k : ℕ) : Continuous (fun w : BoundaryCoordinates => w.1 k) :=
    (continuous_apply k).comp continuous_fst
  have hn (k : ℕ) : Continuous (fun w : BoundaryCoordinates => w.2.1 k) :=
    (continuous_apply k).comp (continuous_fst.comp continuous_snd)
  have hδ : Continuous (fun w : BoundaryCoordinates => w.2.2.2) := by fun_prop
  have hanti {f : ℕ → BoundaryCoordinates → ℝ} (hf : ∀ k, Continuous (f k)) :
      IsClosed {w | Antitone (fun k => f k w)} := by
    simp only [Antitone, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (hf j) (hf i)
  have hnonneg {f : ℕ → BoundaryCoordinates → ℝ} (hf : ∀ k, Continuous (f k)) :
      IsClosed {w | ∀ k, 0 ≤ f k w} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (hf k)
  have hprefix : IsClosed {w : BoundaryCoordinates |
      ∀ m : ℕ, (∑ k ∈ Finset.range m, (w.1 k ^ 2 + w.2.1 k ^ 2)) ≤ w.2.2.2} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun m => isClosed_le (continuous_finsetSum _ fun k _ =>
      ((hp k).pow 2).add ((hn k).pow 2)) hδ
  have heq : range (Subtype.val : Boundary → BoundaryCoordinates) =
      {w | Antitone w.1} ∩ {w | Antitone w.2.1} ∩
      {w | ∀ k, 0 ≤ w.1 k} ∩ {w | ∀ k, 0 ≤ w.2.1 k} ∩
      {w | ∀ m : ℕ, (∑ k ∈ Finset.range m, (w.1 k ^ 2 + w.2.1 k ^ 2)) ≤ w.2.2.2} := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, mem_boundary_iff_partialSums, and_assoc]
  rw [heq]
  exact ((((hanti hp).inter (hanti hn)).inter (hnonneg hp)).inter (hnonneg hn)).inter hprefix

theorem Boundary.delta_nonneg (w : Boundary) : 0 ≤ w.val.2.2.2 := by
  have hw := (mem_boundary_iff_partialSums w.val).mp (mem_range_self w)
  simpa using hw.2.2.2.2 0

/-- Bounding the trace coordinate and the second-moment coordinate bounds a compact subset. -/
theorem Boundary.isCompact_gamma1_delta_le (R : ℝ) :
    IsCompact {w : Boundary | |w.val.2.2.1| ≤ R ∧ w.val.2.2.2 ≤ R} := by
  let A : Set (ℕ → ℝ) := Set.pi univ (fun _ => Icc 0 (R + 1))
  let B := A ×ˢ (A ×ˢ (Icc (-R) R ×ˢ Icc 0 R))
  have hA : IsCompact A := isCompact_univ_pi fun _ => isCompact_Icc
  have hB : IsCompact B := hA.prod (hA.prod (isCompact_Icc.prod isCompact_Icc))
  have heq : (Subtype.val : Boundary → BoundaryCoordinates) ''
      {w : Boundary | |w.val.2.2.1| ≤ R ∧ w.val.2.2.2 ≤ R} =
      B ∩ range (Subtype.val : Boundary → BoundaryCoordinates) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, mem_range_self w⟩
      have h := (mem_boundary_iff_partialSums w.val).mp (mem_range_self w)
      have hsq (i : ℕ) : w.val.1 i ^ 2 + w.val.2.1 i ^ 2 ≤ w.val.2.2.2 := by
        calc
          _ ≤ ∑ k ∈ Finset.range (i + 1), (w.val.1 k ^ 2 + w.val.2.1 k ^ 2) :=
            Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self i))
          _ ≤ _ := h.2.2.2.2 (i + 1)
      refine ⟨?_, ?_, abs_le.mp hw.1, (Boundary.delta_nonneg w), hw.2⟩
      · intro i _
        refine ⟨h.2.2.1 i, ?_⟩
        nlinarith [hsq i, hw.2, sq_nonneg (w.val.2.1 i), sq_nonneg (w.val.1 i - 1 / 2)]
      · intro i _
        refine ⟨h.2.2.2.1 i, ?_⟩
        nlinarith [hsq i, hw.2, sq_nonneg (w.val.1 i), sq_nonneg (w.val.2.1 i - 1 / 2)]
    · rintro ⟨hz, w, rfl⟩
      exact ⟨w, ⟨abs_le.mpr hz.2.2.1, hz.2.2.2.2⟩, rfl⟩
  have hImage : IsCompact ((Subtype.val : Boundary → BoundaryCoordinates) ''
      {w : Boundary | |w.val.2.2.1| ≤ R ∧ w.val.2.2.2 ≤ R}) :=
    heq.symm ▸ (hB.inter_right isClosed_range_boundary_val)
  exact IsInducing.subtypeVal.isCompact_iff.mpr hImage

instance : WeaklyLocallyCompactSpace Boundary where
  exists_compact_mem_nhds w := by
    let R := max |w.val.2.2.1| w.val.2.2.2 + 1
    refine ⟨_, Boundary.isCompact_gamma1_delta_le R, ?_⟩
    have hγ : Continuous (fun z : Boundary => |z.val.2.2.1|) := by fun_prop
    have hδ : Continuous (fun z : Boundary => z.val.2.2.2) := by fun_prop
    have ho : IsOpen {z : Boundary | |z.val.2.2.1| < R ∧ z.val.2.2.2 < R} :=
      (isOpen_lt hγ continuous_const).inter (isOpen_lt hδ continuous_const)
    have hmem : w ∈ {z : Boundary | |z.val.2.2.1| < R ∧ z.val.2.2.2 < R} := by
      exact ⟨(le_max_left _ _).trans_lt (lt_add_one _),
        (le_max_right _ _).trans_lt (lt_add_one _)⟩
    exact mem_of_superset (ho.mem_nhds hmem) fun z hz => ⟨hz.1.le, hz.2.le⟩

instance : PseudoMetrizableSpace Boundary :=
  (show IsInducing (Subtype.val : Boundary → BoundaryCoordinates) from
    IsInducing.subtypeVal).pseudoMetrizableSpace

instance : SecondCountableTopology Boundary :=
  (show IsInducing (Subtype.val : Boundary → BoundaryCoordinates) from
    IsInducing.subtypeVal).secondCountableTopology

instance : SigmaCompactSpace Boundary := by
  refine ⟨⟨fun n : ℕ => {w : Boundary | |w.val.2.2.1| ≤ n ∧ w.val.2.2.2 ≤ n},
    fun n => Boundary.isCompact_gamma1_delta_le n, ?_⟩⟩
  rw [eq_univ_iff_forall]
  intro w
  obtain ⟨n, hn⟩ := exists_nat_gt (max |w.val.2.2.1| w.val.2.2.2)
  exact mem_iUnion.mpr ⟨n, (le_max_left _ _).trans hn.le, (le_max_right _ _).trans hn.le⟩

end HuaPickrell
