module

public import OV.Interlacing
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# State spaces for the orbital-beta boundary problem

First prerequisite for Assiotis–Najnudel Definitions 1.1 and 1.6: the existing
Weyl chambers and interlacing arrays carry their coordinate topologies and Borel
sigma-algebras. The chambers and the array space are Polish, hence standard Borel.
The parameter topology is that of Omega-prime / Omega-hat, using delta, not gamma2.
No Dixon–Anderson kernel or boundary classification is postulated here.
-/

@[expose] public section

open Set MeasureTheory Topology

namespace OV
namespace Tuple

@[ext] theorem ext {N : ℕ} {a b : Tuple N} (h : a.x = b.x) : a = b := by
  cases a
  cases b
  cases h
  rfl

instance (N : ℕ) : TopologicalSpace (Tuple N) := TopologicalSpace.induced Tuple.x inferInstance
instance (N : ℕ) : MeasurableSpace (Tuple N) := borel (Tuple N)
instance (N : ℕ) : BorelSpace (Tuple N) := ⟨rfl⟩

theorem range_x (N : ℕ) : range (Tuple.x : Tuple N → Fin N → ℝ) = {f | Antitone f} := by
  ext f
  constructor
  · rintro ⟨a, rfl⟩
    exact a.ordered
  · intro h
    exact ⟨⟨f, h⟩, rfl⟩

theorem isClosedEmbedding_x (N : ℕ) : IsClosedEmbedding (Tuple.x : Tuple N → Fin N → ℝ) where
  eq_induced := rfl
  injective := fun _ _ h => Tuple.ext h
  isClosed_range := by rw [range_x]; exact isClosed_antitone

instance (N : ℕ) : PolishSpace (Tuple N) := (isClosedEmbedding_x N).polishSpace

/-- Closed Weyl chambers are standard Borel, including chambers with repeated entries. -/
theorem standardBorelSpace (N : ℕ) : StandardBorelSpace (Tuple N) := inferInstance

theorem continuous_x {N : ℕ} : Continuous (Tuple.x : Tuple N → Fin N → ℝ) :=
  (isClosedEmbedding_x N).continuous

theorem measurable_x {N : ℕ} : Measurable (Tuple.x : Tuple N → Fin N → ℝ) := continuous_x.measurable

theorem continuous_entry {N : ℕ} (i : Fin N) : Continuous (fun a : Tuple N => a.x i) :=
  (continuous_apply i).comp continuous_x

theorem measurable_entry {N : ℕ} (i : Fin N) : Measurable (fun a : Tuple N => a.x i) :=
  (continuous_entry i).measurable

theorem continuous_normalize (N : ℕ) : Continuous (Tuple.normalize : Tuple N → Tuple N) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  exact (continuous_entry i).div_const _

theorem measurable_normalize (N : ℕ) : Measurable (Tuple.normalize : Tuple N → Tuple N) :=
  (continuous_normalize N).measurable

end Tuple

/-- The interlacing constraints form a closed subset of the product of row spaces. -/
theorem isClosed_interlacingRows :
    IsClosed {r : (N : ℕ) → Tuple N | ∀ N, Interlaces (r N) (r (N + 1))} := by
  simp only [Interlaces, ofPred_forall]
  apply isClosed_iInter
  intro N
  apply isClosed_iInter
  intro i
  exact (isClosed_le ((Tuple.continuous_entry i).comp (continuous_apply N))
    ((Tuple.continuous_entry i.castSucc).comp (continuous_apply (N + 1)))).inter
      (isClosed_le ((Tuple.continuous_entry i.succ).comp (continuous_apply (N + 1)))
        ((Tuple.continuous_entry i).comp (continuous_apply N)))

namespace InterlacingArray

@[ext] theorem ext {a b : InterlacingArray} (h : a.row = b.row) : a = b := by
  cases a
  cases b
  cases h
  rfl

instance : TopologicalSpace InterlacingArray := TopologicalSpace.induced InterlacingArray.row inferInstance
instance : MeasurableSpace InterlacingArray := borel InterlacingArray
instance : BorelSpace InterlacingArray := ⟨rfl⟩

theorem range_row : range InterlacingArray.row =
    {r : (N : ℕ) → Tuple N | ∀ N, Interlaces (r N) (r (N + 1))} := by
  ext r
  constructor
  · rintro ⟨a, rfl⟩
    exact a.interlaces
  · intro h
    exact ⟨⟨r, h⟩, rfl⟩

theorem isClosedEmbedding_row : IsClosedEmbedding InterlacingArray.row where
  eq_induced := rfl
  injective := fun _ _ h => InterlacingArray.ext h
  isClosed_range := by rw [range_row]; exact isClosed_interlacingRows

instance : PolishSpace InterlacingArray := isClosedEmbedding_row.polishSpace

theorem standardBorelSpace : StandardBorelSpace InterlacingArray := inferInstance

theorem continuous_rows : Continuous InterlacingArray.row := isClosedEmbedding_row.continuous

theorem continuous_row (N : ℕ) : Continuous (fun a : InterlacingArray => a.row N) :=
  (continuous_apply N).comp continuous_rows

theorem measurable_row (N : ℕ) : Measurable (fun a : InterlacingArray => a.row N) :=
  (continuous_row N).measurable

theorem continuous_normalizedRow (N : ℕ) : Continuous (fun a : InterlacingArray => a.normalizedRows N) :=
  (Tuple.continuous_normalize N).comp (continuous_row N)

theorem measurable_normalizedRow (N : ℕ) : Measurable (fun a : InterlacingArray => a.normalizedRows N) :=
  (continuous_normalizedRow N).measurable

end InterlacingArray

namespace Parameters

/-- Coordinates for the Omega-prime topology of boundary Definition 1.9,
identical to Omega-hat in the entire-functions paper. -/
def coordinates (ω : Parameters) : ((ℕ → ℝ) × (ℕ → ℝ)) × (ℝ × ℝ) :=
  ((ω.pos, ω.neg), (ω.gamma1, ω.delta))

instance : TopologicalSpace Parameters := TopologicalSpace.induced coordinates inferInstance
instance : MeasurableSpace Parameters := borel Parameters
instance : BorelSpace Parameters := ⟨rfl⟩

/-- Finite partial sums characterise the admissible square-sum bound, avoiding
any assumption that gamma2 is continuous in the coordinate topology. -/
def AdmissibleCoordinates (p : ((ℕ → ℝ) × (ℕ → ℝ)) × (ℝ × ℝ)) : Prop :=
  (∀ i, 0 ≤ p.1.1 i) ∧ (∀ i, 0 ≤ p.1.2 i) ∧ Antitone p.1.1 ∧ Antitone p.1.2 ∧
    ∀ n, (∑ i ∈ Finset.range n, (p.1.1 i) ^ 2) +
      (∑ i ∈ Finset.range n, (p.1.2 i) ^ 2) ≤ p.2.2

theorem coordinates_injective : Function.Injective coordinates := by
  intro a b h
  cases a
  cases b
  simp only [coordinates, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
  rfl

theorem range_coordinates : range coordinates = {p | AdmissibleCoordinates p} := by
  ext p
  constructor
  · rintro ⟨ω, rfl⟩
    refine ⟨ω.pos_nonneg, ω.neg_nonneg, ω.pos_ordered, ω.neg_ordered, ?_⟩
    intro n
    exact (add_le_add (ω.pos_sq_summable.sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _))
      (ω.neg_sq_summable.sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _))).trans ω.square_sum_le
  · rintro ⟨hp, hn, hpo, hno, hs⟩
    have hps : Summable (fun i => (p.1.1 i) ^ 2) :=
      summable_of_sum_range_le (fun _ => sq_nonneg _) (fun n => by
        have := hs n
        have : 0 ≤ ∑ i ∈ Finset.range n, (p.1.2 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith)
    have hns : Summable (fun i => (p.1.2 i) ^ 2) :=
      summable_of_sum_range_le (fun _ => sq_nonneg _) (fun n => by
        have := hs n
        have : 0 ≤ ∑ i ∈ Finset.range n, (p.1.1 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith)
    have htotal : (∑' i, (p.1.1 i) ^ 2) + (∑' i, (p.1.2 i) ^ 2) ≤ p.2.2 :=
      le_of_tendsto (hps.hasSum.tendsto_sum_nat.add hns.hasSum.tendsto_sum_nat) (.of_forall hs)
    exact ⟨{
      pos := p.1.1, neg := p.1.2, pos_nonneg := hp, neg_nonneg := hn
      pos_ordered := hpo, neg_ordered := hno, gamma1 := p.2.1, delta := p.2.2
      pos_sq_summable := hps, neg_sq_summable := hns, square_sum_le := htotal }, rfl⟩

theorem isClosed_admissibleCoordinates :
    IsClosed {p : ((ℕ → ℝ) × (ℕ → ℝ)) × (ℝ × ℝ) | AdmissibleCoordinates p} := by
  have hp : IsClosed {p : ((ℕ → ℝ) × (ℕ → ℝ)) × (ℝ × ℝ) | ∀ i, 0 ≤ p.1.1 i} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_le continuous_const
      ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
  have hn : IsClosed {p : ((ℕ → ℝ) × (ℕ → ℝ)) × (ℝ × ℝ) | ∀ i, 0 ≤ p.1.2 i} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_le continuous_const
      ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
  have hpo : IsClosed {p : ((ℕ → ℝ) × (ℕ → ℝ)) × (ℝ × ℝ) | Antitone p.1.1} :=
    isClosed_antitone.preimage (continuous_fst.comp continuous_fst)
  have hno : IsClosed {p : ((ℕ → ℝ) × (ℕ → ℝ)) × (ℝ × ℝ) | Antitone p.1.2} :=
    isClosed_antitone.preimage (continuous_snd.comp continuous_fst)
  have hs : IsClosed {p : ((ℕ → ℝ) × (ℕ → ℝ)) × (ℝ × ℝ) |
      ∀ n, (∑ i ∈ Finset.range n, (p.1.1 i) ^ 2) +
        (∑ i ∈ Finset.range n, (p.1.2 i) ^ 2) ≤ p.2.2} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro n
    apply isClosed_le _ (continuous_snd.comp continuous_snd)
    fun_prop
  exact hp.inter (hn.inter (hpo.inter (hno.inter hs)))

theorem isClosedEmbedding_coordinates : IsClosedEmbedding coordinates where
  eq_induced := rfl
  injective := coordinates_injective
  isClosed_range := by rw [range_coordinates]; exact isClosed_admissibleCoordinates

instance : PolishSpace Parameters := isClosedEmbedding_coordinates.polishSpace

theorem standardBorelSpace : StandardBorelSpace Parameters := inferInstance

theorem continuous_coordinates : Continuous coordinates := continuous_induced_dom

theorem continuous_pos (i : ℕ) : Continuous (fun ω : Parameters => ω.pos i) :=
  (continuous_apply i).comp (continuous_fst.comp (continuous_fst.comp continuous_coordinates))

theorem continuous_neg (i : ℕ) : Continuous (fun ω : Parameters => ω.neg i) :=
  (continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp continuous_coordinates))

theorem continuous_gamma1 : Continuous Parameters.gamma1 :=
  continuous_fst.comp (continuous_snd.comp continuous_coordinates)

theorem continuous_delta : Continuous Parameters.delta :=
  continuous_snd.comp (continuous_snd.comp continuous_coordinates)

/-- Gamma2 is Borel measurable, though it is not generally a continuous coordinate
in the Omega-hat topology. This suffices for transporting parameter laws. -/
theorem measurable_gamma2 : Measurable Parameters.gamma2 := by
  unfold gamma2
  exact (continuous_delta.measurable.sub
    (Measurable.tsum (fun i => (continuous_pos i).measurable.pow_const 2))).sub
      (Measurable.tsum (fun i => (continuous_neg i).measurable.pow_const 2))

end Parameters
end OV
