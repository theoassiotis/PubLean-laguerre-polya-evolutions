import HuaPickrell.CheckpointTheorems
import ISDE.Approximation.RankOneSpline
import ISDE.Intertwiners.BoundaryEquilibrium
import ISDE.Intertwiners.HuaPickrellSignedRow
import ISDE.Intertwiners.SignedBoundary

/-! The finite Hua–Pickrell family of §5 of arXiv:2408.00717v2.
The companion orders the spectrum increasingly. Reversing the indices transports
the actual diffusion and the unitary corner links without changing time or scale. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft
open HuaPickrell.SpectralLink (rowHomeomorph)

private noncomputable def toChamber (n : ℕ) : Kernel (Row n) (HuaPickrell.Chamber n) :=
  Kernel.deterministic (rowHomeomorph n) (rowHomeomorph n).continuous.measurable

private noncomputable def toRow (n : ℕ) : Kernel (HuaPickrell.Chamber n) (Row n) :=
  Kernel.deterministic (rowHomeomorph n).symm (rowHomeomorph n).symm.continuous.measurable

private instance (n : ℕ) : IsMarkovKernel (toChamber n) := by
  unfold toChamber
  infer_instance

private instance (n : ℕ) : IsMarkovKernel (toRow n) := by
  unfold toRow
  infer_instance

private theorem toRow_toChamber (n : ℕ) : toRow n ∘ₖ toChamber n = Kernel.id := by
  unfold toRow toChamber
  rw [Kernel.deterministic_comp_deterministic]
  congr
  exact funext (rowHomeomorph n).symm_apply_apply

private theorem toChamber_toRow (n : ℕ) : toChamber n ∘ₖ toRow n = Kernel.id := by
  unfold toRow toChamber
  rw [Kernel.deterministic_comp_deterministic]
  congr
  exact funext (rowHomeomorph n).apply_symm_apply

/-- Level `n` is the diffusion of (140) with `n+1` coordinates, on the
descending chamber and in physical time. -/
noncomputable def huaPickrellFiniteSemigroup (s : ℂ) (n : ℕ) :
    MarkovSemigroup (Row (n + 1)) where
  kernel t :=
    toRow (n + 1) ∘ₖ (HuaPickrell.canonicalFiniteFamily s n).kernel t ∘ₖ toChamber (n + 1)
  markov t := by
    let := (HuaPickrell.canonicalFiniteFamily s n).isMarkov t
    infer_instance
  zero := by
    rw [(HuaPickrell.canonicalFiniteFamily s n).zero, Kernel.comp_id, toRow_toChamber]
  add t u := by
    rw [(HuaPickrell.canonicalFiniteFamily s n).add]
    simp only [Kernel.comp_assoc, ← Kernel.comp_assoc (toChamber (n + 1)) (toRow (n + 1)),
      toChamber_toRow, Kernel.id_comp]

theorem huaPickrellFiniteKernel_apply (s : ℂ) (n : ℕ) (t : Time) (x : Row (n + 1)) :
    (huaPickrellFiniteSemigroup s n).kernel t x =
      ((HuaPickrell.hpMarkovSemigroup s (n + 1) (Nat.succ_pos n)).kernel t
        (rowHomeomorph (n + 1) x)).map (rowHomeomorph (n + 1)).symm := by
  change (toRow (n + 1) ∘ₖ (HuaPickrell.canonicalFiniteFamily s n).kernel t ∘ₖ
    toChamber (n + 1)) x = _
  rw [Kernel.comp_assoc]
  unfold toRow toChamber
  rw [Kernel.comp_deterministic_eq_comap, Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ (rowHomeomorph (n + 1)).symm.continuous.measurable,
    Kernel.comap_apply]
  rfl

theorem huaPickrellFinite_isFeller (s : ℂ) (n : ℕ) :
    IsFeller (huaPickrellFiniteSemigroup s n) := by
  let e := rowHomeomorph (n + 1)
  have hF := HuaPickrell.lemma43.{0} s (n + 1) (Nat.succ_pos n)
    (HuaPickrell.canonicalFiniteFamily s n) (HuaPickrell.canonicalFiniteFamily_isFinite.{0} s n)
  have hAction (f : C₀(Row (n + 1), ℝ)) (t : Time) (x : Row (n + 1)) :
      (∫ y, f y ∂(huaPickrellFiniteSemigroup s n).kernel t x) =
        HuaPickrell.kernelAction ((HuaPickrell.canonicalFiniteFamily s n).kernel t)
          (f.comp e.symm.toCocompactMap) (e x) := by
    rw [huaPickrellFiniteKernel_apply]
    exact integral_map e.symm.continuous.measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable
  constructor
  · intro t f
    obtain ⟨g, hg, _⟩ := hF (f.comp e.symm.toCocompactMap)
    exact ⟨(g t).comp e.toCocompactMap, fun x => (hg t (e x)).trans (hAction f t x).symm⟩
  · intro f x
    obtain ⟨g, hg, h0⟩ := hF (f.comp e.symm.toCocompactMap)
    let ev : C₀(HuaPickrell.Chamber (n + 1), ℝ) → ℝ := fun a => a (e x)
    have hev : Continuous ev :=
      (BoundedContinuousFunction.evalCLM ℝ (e x)).continuous.comp
        ZeroAtInftyContinuousMap.isometry_toBCF.continuous
    have ht := (hev.tendsto (f.comp e.symm.toCocompactMap)).comp h0
    have hLimit : ev (f.comp e.symm.toCocompactMap) = f x :=
      congrArg f (e.symm_apply_apply x)
    rw [hLimit] at ht
    exact ht.congr fun t => (hg t (e x)).trans (hAction f t x).symm

private theorem spectralLink_conjugation (n : ℕ) :
    HuaPickrell.SpectralLink.kernel n = toChamber (n + 1) ∘ₖ
      dixonAnderson (.finite Approximation.thetaOne) n ∘ₖ toRow (n + 2) := by
  unfold toChamber toRow HuaPickrell.SpectralLink.kernel
  rw [Kernel.comp_assoc, Kernel.deterministic_comp_eq_map,
    Kernel.comp_deterministic_eq_comap]
  rfl

/-- The actual closed-chamber row semigroups intertwine with the same unitary
corner laws used by the signed boundary. -/
theorem huaPickrellFinite_intertwines (s : ℂ) (n : ℕ) (t : Time) :
    dixonAnderson (.finite Approximation.thetaOne) n ∘ₖ
        (huaPickrellFiniteSemigroup s (n + 1)).kernel t =
      (huaPickrellFiniteSemigroup s n).kernel t ∘ₖ
        dixonAnderson (.finite Approximation.thetaOne) n := by
  let L := dixonAnderson (.finite Approximation.thetaOne) n
  let K := HuaPickrell.SpectralLink.kernel n
  let P := (HuaPickrell.canonicalFiniteFamily s n).kernel t
  let P' := (HuaPickrell.canonicalFiniteFamily s (n + 1)).kernel t
  have h := HuaPickrell.BoundaryHP.finiteCompatible_of_theorem51 HuaPickrell.theorem51.{0} s
    (HuaPickrell.canonicalFiniteFamily s) HuaPickrell.SpectralLink.kernel
    (HuaPickrell.canonicalFiniteFamily_isFinite.{0} s) HuaPickrell.SpectralLink.isSpectralLink n t
  have hLeft : L ∘ₖ toRow (n + 2) = toRow (n + 1) ∘ₖ K := by
    dsimp only [K]
    rw [spectralLink_conjugation]
    simp only [← Kernel.comp_assoc, toRow_toChamber, Kernel.id_comp, L]
  have hRight : K ∘ₖ toChamber (n + 2) = toChamber (n + 1) ∘ₖ L := by
    dsimp only [K]
    rw [spectralLink_conjugation, Kernel.comp_assoc _ (toRow _) (toChamber _),
      toRow_toChamber, Kernel.comp_id]
  change L ∘ₖ (toRow (n + 2) ∘ₖ P' ∘ₖ toChamber (n + 2)) =
    toRow (n + 1) ∘ₖ P ∘ₖ toChamber (n + 1) ∘ₖ L
  calc
    _ = (L ∘ₖ toRow (n + 2)) ∘ₖ P' ∘ₖ toChamber (n + 2) := by
      simp only [Kernel.comp_assoc]
    _ = toRow (n + 1) ∘ₖ (K ∘ₖ P') ∘ₖ toChamber (n + 2) := by
      rw [hLeft, Kernel.comp_assoc (toRow (n + 1)) K P']
    _ = toRow (n + 1) ∘ₖ (P ∘ₖ K) ∘ₖ toChamber (n + 2) := by
      rw [show K ∘ₖ P' = P ∘ₖ K from h]
    _ = toRow (n + 1) ∘ₖ P ∘ₖ (K ∘ₖ toChamber (n + 2)) := by
      simp only [Kernel.comp_assoc]
    _ = _ := by rw [hRight, ← Kernel.comp_assoc]

section Equilibrium

open MatrixBougerol MatrixBougerol.ChamberDensity MatrixBougerol.HuaPickrellIntegrability
  MatrixBougerol.HuaPickrellOrdered

private theorem hpWeight_eq_eigenvalueWeight (s : ℂ) (N : ℕ) (x : HuaPickrell.Chamber N) :
    HuaPickrell.hpWeight s N x = eigenvalueWeight s N x.val := by
  have hv : HuaPickrell.vandermonde x.val = ChamberDensity.vandermonde x.val := by
    unfold HuaPickrell.vandermonde ChamberDensity.vandermonde
    apply Finset.prod_congr rfl
    intro i _
    have hi : Finset.univ.filter (i < ·) = Finset.Ioi i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    rw [hi]
  rw [HuaPickrell.hpWeight, eigenvalueWeight, hv]
  rfl

private theorem hpNormalizer_eq_orderedNormalizer (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) :
    HuaPickrell.hpNormalizer s N = ENNReal.ofReal (orderedNormalizer s N hs) := by
  unfold HuaPickrell.hpNormalizer orderedNormalizer
  simp_rw [hpWeight_eq_eigenvalueWeight]
  rw [← (HuaPickrell.measurableEmbedding_chamber_val N).lintegral_map
    (fun x => ENNReal.ofReal (eigenvalueWeight s N x)),
    HuaPickrell.chamberVolume_map_val]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_eigenvalueWeight s N hs).restrict
    (Filter.Eventually.of_forall (eigenvalueWeight_nonneg s N))).symm

private theorem map_chamberVal_finiteHPLaw (s : ℂ) (N : ℕ) (hN : 0 < N)
    (hs : (-1 / 2 : ℝ) < s.re) :
    ((HuaPickrell.finiteHPLaw s N hN (by simpa only [neg_div] using hs) :
      ProbabilityMeasure (HuaPickrell.Chamber N)) :
      Measure (HuaPickrell.Chamber N)).map Subtype.val = orderedMeasure s N hs := by
  ext A hA
  have he := HuaPickrell.measurableEmbedding_chamber_val N
  change ((HuaPickrell.chamberVolume N).withDensity (fun x =>
    (HuaPickrell.hpNormalizer s N)⁻¹ * ENNReal.ofReal (HuaPickrell.hpWeight s N x))).map
      Subtype.val A = _
  rw [he.map_apply, withDensity_apply _ (he.measurable hA), orderedMeasure,
    withDensity_apply _ hA, increasingChamber, ← HuaPickrell.chamberVolume_map_val, he.restrict_map,
    he.lintegral_map (fun x => ENNReal.ofReal (orderedDensity s N hs x))]
  apply lintegral_congr
  intro x
  rw [hpNormalizer_eq_orderedNormalizer s N hs, hpWeight_eq_eigenvalueWeight,
    orderedDensity, ENNReal.ofReal_div_of_pos (orderedNormalizer_pos s N hs),
    ENNReal.div_eq_inv_mul]

/-- Reversal carries the normalized equilibrium of the actual finite diffusion
to the existing decreasing-row law, with the exact same normalizer. -/
theorem map_huaPickrellSignedRow_toChamber (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) (n : ℕ) :
    (huaPickrellSignedRow s hs n).map (rowHomeomorph (n + 1)) =
      HuaPickrell.finiteHPLaw s (n + 1) (Nat.succ_pos n) (by simpa only [neg_div] using hs) := by
  let e := rowHomeomorph (n + 1)
  apply ProbabilityMeasure.toMeasure_injective
  apply (HuaPickrell.measurableEmbedding_chamber_val (n + 1)).map_injective
  rw [map_chamberVal_finiteHPLaw, ProbabilityMeasure.toMeasure_map, Measure.map_map
    (HuaPickrell.measurableEmbedding_chamber_val (n + 1)).measurable e.continuous.measurable]
  change (huaPickrellSignedRowMeasure s (n + 1) hs).map
    (reverseCoordinates ∘ (Subtype.val : Row (n + 1) → Fin (n + 1) → ℝ)) =
      orderedMeasure s (n + 1) hs
  have hVal : Measurable (Subtype.val : Row (n + 1) → Fin (n + 1) → ℝ) :=
    measurable_subtype_coe
  calc
    _ = ((huaPickrellSignedRowMeasure s (n + 1) hs).map Subtype.val).map reverseCoordinates :=
      (Measure.map_map (measurePreserving_reverseCoordinates (n + 1)).measurable hVal).symm
    _ = _ := by
      rw [map_val_huaPickrellSignedRowMeasure]
      exact map_reverse_huaPickrellDecreasingMeasure s (n + 1) hs

private theorem canonicalFiniteFamily_uniqueInvariant (s : ℂ)
    (hs : -(1 / 2 : ℝ) < s.re) (n : ℕ) :
    HuaPickrell.IsUniqueInvariant (HuaPickrell.canonicalFiniteFamily s n)
      (HuaPickrell.finiteHPLaw s (n + 1) (Nat.succ_pos n) hs) := by
  obtain ⟨μ, hμ, hI⟩ := HuaPickrell.proposition44.{0} s (n + 1) (Nat.succ_pos n) hs
    (HuaPickrell.canonicalFiniteFamily s n) (HuaPickrell.canonicalFiniteFamily_isFinite.{0} s n)
  rwa [hμ.unique (HuaPickrell.isFiniteHPLaw_finiteHPLaw s (n + 1) (Nat.succ_pos n) hs)] at hI

/-- Proposition 4.4 transported to the actual finite semigroup of (140). -/
theorem huaPickrellFinite_uniqueInvariant (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) (n : ℕ) :
    (huaPickrellFiniteSemigroup s n).IsInvariant (huaPickrellSignedRow s hs n) ∧
      ∀ ν : ProbabilityMeasure (Row (n + 1)),
        (huaPickrellFiniteSemigroup s n).IsInvariant ν → ν = huaPickrellSignedRow s hs n := by
  let e := rowHomeomorph (n + 1)
  let P := HuaPickrell.canonicalFiniteFamily s n
  have hcomp (t : Time) :
      toChamber (n + 1) ∘ₖ (huaPickrellFiniteSemigroup s n).kernel t =
        P.kernel t ∘ₖ toChamber (n + 1) := by
    change toChamber (n + 1) ∘ₖ (toRow (n + 1) ∘ₖ P.kernel t ∘ₖ toChamber (n + 1)) = _
    simp only [← Kernel.comp_assoc, toChamber_toRow, Kernel.id_comp]
  have hmap (ν : Measure (Row (n + 1))) (t : Time) :
      ((huaPickrellFiniteSemigroup s n).kernel t ∘ₘ ν).map e =
        P.kernel t ∘ₘ ν.map e := by
    let := P.isMarkov t
    let := (huaPickrellFiniteSemigroup s n).markov t
    rw [← Measure.deterministic_comp_eq_map e.continuous.measurable,
      ← Measure.deterministic_comp_eq_map e.continuous.measurable]
    simp only [Measure.comp_assoc]
    exact congrArg (fun k : Kernel (Row (n + 1)) (HuaPickrell.Chamber (n + 1)) => k ∘ₘ ν)
      (hcomp t)
  have hInvariant (ν : ProbabilityMeasure (Row (n + 1))) :
      (huaPickrellFiniteSemigroup s n).IsInvariant ν ↔ HuaPickrell.IsInvariant P (ν.map e) := by
    constructor
    · intro h t
      have ht := congrArg ProbabilityMeasure.toMeasure (h t)
      rw [MarkovSemigroup.coe_lawAfter] at ht
      rw [ProbabilityMeasure.toMeasure_map, ← hmap, ht]
    · intro h t
      apply ProbabilityMeasure.toMeasure_injective
      rw [MarkovSemigroup.coe_lawAfter]
      apply e.toMeasurableEquiv.measurableEmbedding.map_injective
      change ((huaPickrellFiniteSemigroup s n).kernel t ∘ₘ (ν : Measure _)).map e =
        (ν : Measure _).map e
      rw [hmap]
      exact h t
  have hm : (huaPickrellSignedRow s hs n).map e =
      HuaPickrell.finiteHPLaw s (n + 1) (Nat.succ_pos n) (by simpa only [neg_div] using hs) :=
    map_huaPickrellSignedRow_toChamber s hs n
  have hi := canonicalFiniteFamily_uniqueInvariant s (by simpa only [neg_div] using hs) n
  refine ⟨(hInvariant _).2 (hm.symm ▸ hi.1), fun ν hν => ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply e.toMeasurableEquiv.measurableEmbedding.map_injective
  exact congrArg ProbabilityMeasure.toMeasure ((hi.2 _ ((hInvariant ν).1 hν)).trans hm.symm)

theorem huaPickrellSignedRow_coherent (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) :
    ∀ n, dixonAnderson (.finite Approximation.thetaOne) n ∘ₘ
      (huaPickrellSignedRow s hs (n + 1) : Measure (Row (n + 2))) =
        (huaPickrellSignedRow s hs n : Measure (Row (n + 1))) := by
  intro n
  let L := dixonAnderson (.finite Approximation.thetaOne) n
  let μ := huaPickrellSignedRow s hs (n + 1)
  let ν := (L ∘ₘ (μ : Measure (Row (n + 2)))).toProbabilityMeasure
  have hInv : (huaPickrellFiniteSemigroup s n).IsInvariant ν := by
    intro t
    apply ProbabilityMeasure.toMeasure_injective
    have hi := congrArg ProbabilityMeasure.toMeasure
      ((huaPickrellFinite_uniqueInvariant s hs (n + 1)).1 t)
    rw [MarkovSemigroup.coe_lawAfter] at hi
    rw [MarkovSemigroup.coe_lawAfter]
    change (huaPickrellFiniteSemigroup s n).kernel t ∘ₘ (L ∘ₘ (μ : Measure _)) =
      L ∘ₘ (μ : Measure _)
    rw [Measure.comp_assoc, ← huaPickrellFinite_intertwines, ← Measure.comp_assoc, hi]
  exact congrArg ProbabilityMeasure.toMeasure ((huaPickrellFinite_uniqueInvariant s hs n).2 ν hInv)

/-- The coherent probability system of exact normalized finite laws in §5. -/
noncomputable def huaPickrellCoherentEquilibrium (s : ℂ) (hs : (-1 / 2 : ℝ) < s.re) :
    SignedCoherentFamily :=
  ⟨huaPickrellSignedRow s hs, huaPickrellSignedRow_coherent s hs⟩

end Equilibrium

end ISDE
