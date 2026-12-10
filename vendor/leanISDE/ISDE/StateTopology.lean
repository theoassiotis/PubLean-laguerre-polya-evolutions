import ISDE.State
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Polish

/-! The locally compact Polish state spaces used in the Feller boundary
construction in §2 of arXiv:2408.00717v2. -/

open Filter Finset Set Topology
open scoped BigOperators NNReal ZeroAtInfty

namespace ISDE

private theorem isClosed_forall {A I : Type*} [TopologicalSpace A] {p : I → A → Prop}
    (h : ∀ i, IsClosed {a | p i a}) : IsClosed {a | ∀ i, p i a} := by
  rw [show {a | ∀ i, p i a} = ⋂ i, {a | p i a} from by ext a; simp]
  exact isClosed_iInter h

theorem isClosed_orderedNonnegative {I : Type*} [Preorder I] :
    IsClosed {x : I → ℝ | Antitone x ∧ ∀ i, 0 ≤ x i} := by
  refine IsClosed.inter ?_ ?_
  · change IsClosed {x : I → ℝ | ∀ i j, i ≤ j → x j ≤ x i}
    refine isClosed_forall fun i => isClosed_forall fun j => ?_
    by_cases hij : i ≤ j
    · simpa only [hij, true_implies] using isClosed_le
        (continuous_apply j : Continuous (fun x : I → ℝ => x j)) (continuous_apply i)
    · simp [hij]
  · exact isClosed_forall fun i => isClosed_le continuous_const (continuous_apply i)

private theorem isClosed_enhancedConstraint :
    IsClosed {z : WPlus × ℝ≥0 | ∀ n : ℕ, ∑ i ∈ range n, z.1.val i ≤ (z.2 : ℝ)} := by
  exact isClosed_forall fun n => isClosed_le
    (continuous_finsetSum (range n) (fun i _ =>
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))
    (continuous_subtype_val.comp continuous_snd)

instance instPolishSpaceWPlus : PolishSpace WPlus :=
  isClosed_orderedNonnegative.polishSpace

instance instPolishSpaceWFin (N : ℕ) : PolishSpace (WFin N) :=
  isClosed_orderedNonnegative.polishSpace

instance instLocallyCompactSpaceWFin (N : ℕ) : LocallyCompactSpace (WFin N) :=
  isClosed_orderedNonnegative.locallyCompactSpace

instance instPolishSpaceOmegaPlus : PolishSpace OmegaPlus :=
  isClosed_enhancedConstraint.polishSpace

private theorem isCompact_NNReal_Icc_zero (M : ℝ≥0) : IsCompact (Icc 0 M) := by
  have emb : IsClosedEmbedding ((↑) : ℝ≥0 → ℝ) :=
    Isometry.isClosedEmbedding fun _ => congrFun rfl
  exact emb.isCompact_preimage (K := Icc (0 : ℝ) (M : ℝ)) isCompact_Icc

/-- Sublevel sets of the enhanced trace coordinate are compact. -/
theorem isCompact_gamma_sublevel (M : ℝ≥0) :
    IsCompact {a : OmegaPlus | gamma a ≤ M} := by
  let box := (univ : Set ℕ).pi (fun _ => Icc (0 : ℝ) (M : ℝ))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hrows := isClosed_orderedNonnegative.isClosedEmbedding_subtypeVal.isCompact_preimage hbox
  have hprod := hrows.prod (isCompact_NNReal_Icc_zero M)
  have hspace := isClosed_enhancedConstraint.isClosedEmbedding_subtypeVal.isCompact_preimage hprod
  convert hspace using 1
  ext a
  constructor
  · intro h
    refine ⟨?_, bot_le, h⟩
    intro i _
    have hi := (summable_particles a).le_tsum i (fun j _ => (particles a).property.2 j)
    exact ⟨(particles a).property.2 i, hi.trans ((mass_le_gamma a).trans h)⟩
  · exact fun h => h.2.2

instance instWeaklyLocallyCompactSpaceOmegaPlus : WeaklyLocallyCompactSpace OmegaPlus where
  exists_compact_mem_nhds a := by
    let M := gamma a + 1
    refine ⟨{b | gamma b ≤ M}, isCompact_gamma_sublevel M, ?_⟩
    have hM : gamma a < M := lt_add_of_pos_right _ zero_lt_one
    apply mem_of_superset (continuous_gamma.continuousAt.preimage_mem_nhds (Iio_mem_nhds hM))
    exact fun _ (hb : gamma _ < M) => hb.le

instance instLocallyCompactSpaceOmegaPlus : LocallyCompactSpace OmegaPlus := inferInstance

/-- Division by rank from the row convention of (4) to the convention of (10). -/
noncomputable def scaleFiniteRow {N : ℕ} (x : WFin N) : WFin N :=
  ⟨fun i => x.val i / (N : ℝ),
    fun _ _ hij => div_le_div_of_nonneg_right (x.property.1 hij) (Nat.cast_nonneg N),
    fun i => div_nonneg (x.property.2 i) (Nat.cast_nonneg N)⟩

theorem continuous_scaleFiniteRow {N : ℕ} : Continuous (scaleFiniteRow : WFin N → WFin N) :=
  (continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).div_const _).subtype_mk _

/-- The embedding (41) on the unscaled finite chamber. -/
noncomputable def embedUnscaled {N : ℕ} (x : WFin N) : OmegaPlus :=
  embedScaled (scaleFiniteRow x)

theorem continuous_embedUnscaled {N : ℕ} : Continuous (embedUnscaled : WFin N → OmegaPlus) :=
  continuous_embedScaled.comp continuous_scaleFiniteRow

theorem gamma_embedUnscaled {N : ℕ} (x : WFin N) :
    (gamma (embedUnscaled x) : ℝ) = (∑ i : Fin N, x.val i) / (N : ℝ) := by
  unfold embedUnscaled
  rw [gamma_embedScaled]
  change (∑ i : Fin N, x.val i / (N : ℝ)) = _
  simp only [div_eq_mul_inv, Finset.sum_mul]

@[simp]
theorem particle_embedUnscaled {N : ℕ} (x : WFin N) (i : Fin N) :
    (particles (embedUnscaled x)).val i = x.val i / (N : ℝ) := by
  simp [particles, embedUnscaled, embedScaled, pad, i.isLt, scaleFiniteRow]

/-- The unscaled chamber embedding of positive rank is proper, as needed for
the pullbacks on (C_0) in Proposition 2.28. -/
theorem isProperMap_embedUnscaled {N : ℕ} (hN : 0 < N) :
    IsProperMap (embedUnscaled : WFin N → OmegaPlus) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_embedUnscaled, ?_⟩
  intro K hK
  obtain ⟨M, hM⟩ := hK.bddAbove_image continuous_gamma.continuousOn
  let box := (univ : Set (Fin N)).pi (fun _ => Icc (0 : ℝ) ((M : ℝ) * N))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hset : IsCompact (Subtype.val ⁻¹' box : Set (WFin N)) :=
    isClosed_orderedNonnegative.isClosedEmbedding_subtypeVal.isCompact_preimage hbox
  apply hset.of_isClosed_subset (hK.isClosed.preimage continuous_embedUnscaled)
  intro x hx i _
  have htrace : (gamma (embedUnscaled x) : ℝ) ≤ (M : ℝ) :=
    hM (mem_image_of_mem gamma hx)
  have hc : x.val i / (N : ℝ) ≤ (M : ℝ) := by
    rw [gamma_embedUnscaled] at htrace
    exact (div_le_div_of_nonneg_right
      (single_le_sum (fun j _ => x.property.2 j) (mem_univ i)) (Nat.cast_nonneg N)).trans htrace
  exact ⟨x.property.2 i, (div_le_iff₀ (Nat.cast_pos.mpr hN)).mp hc⟩

/-- The proper map underlying the (C_0) pullback of (53). -/
noncomputable def embedUnscaledCocompact {N : ℕ} (hN : 0 < N) : CocompactMap (WFin N) OmegaPlus :=
  ⟨⟨embedUnscaled, continuous_embedUnscaled⟩,
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_embedUnscaled hN)).2⟩

noncomputable def pullbackUnscaled {N : ℕ} (hN : 0 < N) : C₀(OmegaPlus, ℝ) →ₗ[ℝ] C₀(WFin N, ℝ) :=
  ZeroAtInftyContinuousMap.compLinearMap (embedUnscaledCocompact hN)

@[simp]
theorem pullbackUnscaled_apply {N : ℕ} (hN : 0 < N) (f : C₀(OmegaPlus, ℝ)) (x : WFin N) :
    pullbackUnscaled hN f x = f (embedUnscaled x) := rfl

theorem norm_pullbackUnscaled_le {N : ℕ} (hN : 0 < N) (f : C₀(OmegaPlus, ℝ)) :
    ‖pullbackUnscaled hN f‖ ≤ ‖f‖ := by
  change ‖(pullbackUnscaled hN f).toBCF‖ ≤ ‖f.toBCF‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro x
  change ‖pullbackUnscaled hN f x‖ ≤ ‖f.toBCF‖
  rw [pullbackUnscaled_apply]
  exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF _

/-- The pullback through the paper's finite embedding as a contraction
between the vanishing-at-infinity Banach spaces. -/
noncomputable def pullbackUnscaledCLM {N : ℕ} (hN : 0 < N) :
    C₀(OmegaPlus, ℝ) →L[ℝ] C₀(WFin N, ℝ) :=
  (pullbackUnscaled hN).mkContinuous 1 fun f => by
    simpa only [one_mul] using norm_pullbackUnscaled_le hN f

@[simp] theorem pullbackUnscaledCLM_apply {N : ℕ} (hN : 0 < N) (f : C₀(OmegaPlus, ℝ)) :
    pullbackUnscaledCLM hN f = pullbackUnscaled hN f := rfl

end ISDE
