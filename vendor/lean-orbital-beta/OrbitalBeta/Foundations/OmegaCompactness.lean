module

public import OrbitalBeta.Foundations.OmegaChart
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Compactness.LocallyCompact

 
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace OrbitalBeta.Foundations
open Draft

lemma omega_delta_nonneg (ω : Omega) : 0 ≤ ω.delta := by
  have hp : 0 ≤ ∑' k, (ω.alphaPlus k)^2 := tsum_nonneg fun k => sq_nonneg _
  have hm : 0 ≤ ∑' k, (ω.alphaMinus k)^2 := tsum_nonneg fun k => sq_nonneg _
  dsimp [Omega.delta]
  linarith [ω.gamma2_nonneg]

lemma alphaPlus_sq_le_delta (ω : Omega) (k : ℕ) : (ω.alphaPlus k)^2 ≤ ω.delta := by
  have hk := ω.plus_sq_summable.sum_le_tsum {k} (fun j _ => sq_nonneg (ω.alphaPlus j))
  simp only [Finset.sum_singleton] at hk
  have hm : 0 ≤ ∑' j, (ω.alphaMinus j)^2 := tsum_nonneg fun j => sq_nonneg _
  dsimp [Omega.delta]
  linarith [ω.gamma2_nonneg]

lemma alphaMinus_sq_le_delta (ω : Omega) (k : ℕ) : (ω.alphaMinus k)^2 ≤ ω.delta := by
  have hk := ω.minus_sq_summable.sum_le_tsum {k} (fun j _ => sq_nonneg (ω.alphaMinus j))
  simp only [Finset.sum_singleton] at hk
  have hp : 0 ≤ ∑' j, (ω.alphaPlus j)^2 := tsum_nonneg fun j => sq_nonneg _
  dsimp [Omega.delta]
  linarith [ω.gamma2_nonneg]

def omegaBox (R : ℝ) : Set Omega := {ω | |ω.gamma1| ≤ R ∧ ω.delta ≤ R^2}

lemma isClosed_omegaBox (R : ℝ) : IsClosed (omegaBox R) :=
  (isClosed_le continuous_gamma1.abs continuous_const).inter
    (isClosed_le continuous_delta continuous_const)

lemma isCompact_omegaBox {R : ℝ} (hR : 0 ≤ R) : IsCompact (omegaBox R) := by
  let lo : DeltaSpace := (fun _ => 0, fun _ => 0, -R, 0)
  let hi : DeltaSpace := (fun _ => R, fun _ => R, R, R^2)
  have hc : IsCompact (Omega.deltaCoordinates ⁻¹' Icc lo hi) :=
    isClosedEmbedding_deltaCoordinates.isCompact_preimage isCompact_Icc
  apply hc.of_isClosed_subset (isClosed_omegaBox R)
  intro ω hω
  have hp (k : ℕ) : ω.alphaPlus k ≤ R := by
    have h := (alphaPlus_sq_le_delta ω k).trans hω.2
    nlinarith [ω.plus_nonneg k]
  have hm (k : ℕ) : ω.alphaMinus k ≤ R := by
    have h := (alphaMinus_sq_le_delta ω k).trans hω.2
    nlinarith [ω.minus_nonneg k]
  exact ⟨⟨ω.plus_nonneg, ω.minus_nonneg, (abs_le.mp hω.1).1, omega_delta_nonneg ω⟩,
    ⟨hp, hm, (abs_le.mp hω.1).2, hω.2⟩⟩

lemma exists_nat_mem_omegaBox (ω : Omega) : ∃ n : ℕ, ω ∈ omegaBox (n : ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (|ω.gamma1| + ω.delta + 1)
  refine ⟨n, ?_, ?_⟩
  · linarith [omega_delta_nonneg ω]
  · have hnpos : (1 : ℝ) ≤ n := by linarith [abs_nonneg ω.gamma1, omega_delta_nonneg ω]
    nlinarith [abs_nonneg ω.gamma1, omega_delta_nonneg ω]

instance : SigmaCompactSpace Omega := by
  refine ⟨⟨fun n => omegaBox (n : ℝ), fun n => isCompact_omegaBox (Nat.cast_nonneg n), ?_⟩⟩
  ext ω
  simp only [mem_iUnion, mem_univ, iff_true]
  exact exists_nat_mem_omegaBox ω

lemma omegaBox_mem_nhds (ω : Omega) {R : ℝ}
    (hg : |ω.gamma1| < R) (hd : ω.delta < R^2) : omegaBox R ∈ 𝓝 ω := by
  have hga : {η : Omega | |η.gamma1| < R} ∈ 𝓝 ω :=
    (isOpen_lt continuous_gamma1.abs continuous_const).mem_nhds hg
  have hda : {η : Omega | η.delta < R^2} ∈ 𝓝 ω :=
    (isOpen_lt continuous_delta continuous_const).mem_nhds hd
  exact mem_of_superset (inter_mem hga hda) fun η hη => ⟨hη.1.le, hη.2.le⟩

instance : WeaklyLocallyCompactSpace Omega where
  exists_compact_mem_nhds ω := by
    obtain ⟨n,hn⟩ := exists_nat_mem_omegaBox ω
    refine ⟨omegaBox ((n : ℝ)+1), isCompact_omegaBox (by positivity), ?_⟩
    apply omegaBox_mem_nhds
    · exact hn.1.trans_lt (by linarith)
    · have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact hn.2.trans_lt (by nlinarith)

example : LocallyCompactSpace Omega := inferInstance

end OrbitalBeta.Foundations
