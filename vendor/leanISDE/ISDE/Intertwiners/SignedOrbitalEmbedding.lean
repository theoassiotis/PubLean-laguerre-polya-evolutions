import ISDE.Intertwiners.OrbitalLinks
import OrbitalBeta.Foundations.OVApproximation

/-! The signed finite embedding (40), its properness and its C₀ pullback.
The state space and total-second-moment topology are the pinned orbital ones. -/

open Filter Finset Set Topology
open scoped BigOperators ZeroAtInfty

namespace ISDE

open OrbitalBeta.Draft OrbitalBeta.Foundations

@[simp] theorem embedOrbitalRow_gamma1 (n : ℕ) (b : Row (n+1)) :
    (embedOrbitalRow n b).gamma1 = (∑ i, b.val i) / ((n+1 : ℕ) : ℝ) := by
  simp [embedOrbitalRow, rowBoundary_gamma1, gamma1At, rowSum]

@[simp] theorem embedOrbitalRow_delta (n : ℕ) (b : Row (n+1)) :
    (embedOrbitalRow n b).delta = ∑ i, (b.val i / ((n+1 : ℕ) : ℝ))^2 := by
  simp [embedOrbitalRow, rowBoundary_delta, deltaAt]

/-- The last coordinate in (40) uses a single square of the rank divisor. -/
theorem embedOrbitalRow_delta_eq (n : ℕ) (b : Row (n+1)) :
    (embedOrbitalRow n b).delta = (∑ i, b.val i ^ 2) / (((n+1 : ℕ) : ℝ)^2) := by
  rw [embedOrbitalRow_delta]
  simp only [div_pow, sum_div]

@[simp] theorem embedOrbitalRow_alphaPlus (n k : ℕ) (b : Row (n+1)) :
    (embedOrbitalRow n b).alphaPlus k =
      if h : k < n+1 then max (b.val ⟨k,h⟩) 0 / ((n+1 : ℕ) : ℝ) else 0 := by
  unfold embedOrbitalRow
  change (rowBoundary _ n).deltaCoordinates.1 k = _
  rw [rowBoundary_coordinates]
  simp [statisticCoordinates, alphaPlusAt]

@[simp] theorem embedOrbitalRow_alphaMinus (n k : ℕ) (b : Row (n+1)) :
    (embedOrbitalRow n b).alphaMinus k =
      if h : k < n+1 then max (-b.val ⟨n-k,by omega⟩) 0 / ((n+1 : ℕ) : ℝ) else 0 := by
  unfold embedOrbitalRow
  change (rowBoundary _ n).deltaCoordinates.2.1 k = _
  rw [rowBoundary_coordinates]
  simp [statisticCoordinates, alphaMinusAt]

/-- Continuity is in the total-second-moment topology on the signed boundary. -/
theorem continuous_embedOrbitalRow (n : ℕ) : Continuous (embedOrbitalRow n) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun b : Row (n+1) =>
    ((embedOrbitalRow n b).alphaPlus, (embedOrbitalRow n b).alphaMinus,
      (embedOrbitalRow n b).gamma1, (embedOrbitalRow n b).delta))
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
  · apply continuous_pi
    intro k
    simp only [embedOrbitalRow_alphaPlus]
    split_ifs with hk
    · exact (((continuous_apply (⟨k,hk⟩ : Fin (n+1))).comp continuous_subtype_val).max continuous_const).div_const _
    · exact continuous_const
  · apply continuous_pi
    intro k
    simp only [embedOrbitalRow_alphaMinus]
    split_ifs with hk
    · exact ((((continuous_apply (⟨n-k,by omega⟩ : Fin (n+1))).comp continuous_subtype_val).neg).max continuous_const).div_const _
    · exact continuous_const
  · simp only [embedOrbitalRow_gamma1]
    exact (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val).div_const _
  · simp only [embedOrbitalRow_delta]
    exact continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp continuous_subtype_val).div_const _).pow 2

/-- At a fixed positive rank the signed embedding is proper. The total
second moment bounds every coordinate of its finite source row. -/
theorem isProperMap_embedOrbitalRow (n : ℕ) : IsProperMap (embedOrbitalRow n) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_embedOrbitalRow n, ?_⟩
  intro K hK
  obtain ⟨M,hM⟩ := hK.bddAbove_image continuous_delta.continuousOn
  let R : ℝ := |M| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hMR : M ≤ R^2 := by dsimp [R]; nlinarith [le_abs_self M, abs_nonneg M]
  let d : ℝ := ((n+1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  let box := (univ : Set (Fin (n+1))).pi (fun _ => Icc (-(R*d)) (R*d))
  have hb : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hRows : IsCompact (Subtype.val ⁻¹' box : Set (Row (n+1))) :=
    (isClosed_row (n+1)).isClosedEmbedding_subtypeVal.isCompact_preimage hb
  apply hRows.of_isClosed_subset (hK.isClosed.preimage (continuous_embedOrbitalRow n))
  intro b hb i _
  have hδ : (embedOrbitalRow n b).delta ≤ M := hM (mem_image_of_mem _ hb)
  have hi : (b.val i / d)^2 ≤ (embedOrbitalRow n b).delta := by
    rw [embedOrbitalRow_delta]
    exact single_le_sum (fun j _ => sq_nonneg (b.val j / ((n+1 : ℕ) : ℝ))) (mem_univ i)
  have hbound : |b.val i / d| ≤ R := by
    apply (sq_le_sq₀ (abs_nonneg _) hR.le).mp
    rw [sq_abs]
    exact hi.trans (hδ.trans hMR)
  rw [abs_div, abs_of_pos hd] at hbound
  have hc : |b.val i| ≤ R*d := (div_le_iff₀ hd).mp hbound
  exact abs_le.mp hc

/-- The proper map used for finite C₀ pullback in the signed model. -/
noncomputable def embedOrbitalRowCocompact (n : ℕ) : CocompactMap (Row (n+1)) Omega :=
  ⟨⟨embedOrbitalRow n,continuous_embedOrbitalRow n⟩,
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_embedOrbitalRow n)).2⟩

noncomputable def pullbackOrbitalRow (n : ℕ) : C₀(Omega,ℝ) →ₗ[ℝ] C₀(Row (n+1),ℝ) :=
  ZeroAtInftyContinuousMap.compLinearMap (embedOrbitalRowCocompact n)

@[simp] theorem pullbackOrbitalRow_apply (n : ℕ) (f : C₀(Omega,ℝ)) (b : Row (n+1)) :
    pullbackOrbitalRow n f b = f (embedOrbitalRow n b) := rfl

theorem norm_pullbackOrbitalRow_le (n : ℕ) (f : C₀(Omega,ℝ)) :
    ‖pullbackOrbitalRow n f‖ ≤ ‖f‖ := by
  change ‖(pullbackOrbitalRow n f).toBCF‖ ≤ ‖f.toBCF‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro b
  exact f.toBCF.norm_coe_le_norm (embedOrbitalRow n b)

/-- The contractive C₀ pullback for the exact signed finite embedding. -/
noncomputable def pullbackOrbitalRowCLM (n : ℕ) : C₀(Omega,ℝ) →L[ℝ] C₀(Row (n+1),ℝ) :=
  (pullbackOrbitalRow n).mkContinuous 1 fun f => by
    simpa only [one_mul] using norm_pullbackOrbitalRow_le n f

@[simp] theorem pullbackOrbitalRowCLM_apply (n : ℕ) (f : C₀(Omega,ℝ)) (b : Row (n+1)) :
    pullbackOrbitalRowCLM n f b = f (embedOrbitalRow n b) := rfl

/-- Every signed boundary state admits finite-row approximants in (40),
including its Gaussian remainder and signed trace coordinates. -/
theorem exists_tendsto_embedOrbitalRow (ω : Omega) :
    ∃ b : ∀ n, Row (n+1), Tendsto (fun n => embedOrbitalRow n (b n)) atTop (𝓝 ω) := by
  obtain ⟨a,ha⟩ := exists_ovLimit ω
  refine ⟨a, ?_⟩
  have he : rowBoundary a = (fun n => embedOrbitalRow n (a n)) :=
    funext fun n => rowBoundary_eq_embedOrbitalRow a n
  rw [← he]
  exact tendsto_rowBoundary_of_ovLimit ha

end ISDE
