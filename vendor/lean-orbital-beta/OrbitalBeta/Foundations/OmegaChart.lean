module

public import OrbitalBeta.Foundations.Omega
public import Mathlib.Topology.Algebra.InfiniteSum.Real



@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace OrbitalBeta.Foundations
open Draft

abbrev DeltaSpace := (ℕ → ℝ) × (ℕ → ℝ) × ℝ × ℝ

def deltaPartial (q : DeltaSpace) (m : ℕ) : ℝ :=
  (∑ k ∈ Finset.range m, (q.1 k)^2) + ∑ k ∈ Finset.range m, (q.2.1 k)^2

/-- Finite inequalities encode the square summability and residual positivity. -/
def ValidDelta (q : DeltaSpace) : Prop :=
  (∀ k, 0 ≤ q.1 k) ∧ (∀ k, 0 ≤ q.2.1 k) ∧
    Antitone q.1 ∧ Antitone q.2.1 ∧ ∀ m, deltaPartial q m ≤ q.2.2.2

lemma isClosed_validDelta : IsClosed {q : DeltaSpace | ValidDelta q} := by
  have hp : IsClosed {q : DeltaSpace | ∀ k, 0 ≤ q.1 k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const ((continuous_apply k).comp continuous_fst)
  have hm : IsClosed {q : DeltaSpace | ∀ k, 0 ≤ q.2.1 k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const ((continuous_apply k).comp continuous_snd.fst)
  have hap : IsClosed {q : DeltaSpace | Antitone q.1} :=
    isClosed_antitone.preimage continuous_fst
  have ham : IsClosed {q : DeltaSpace | Antitone q.2.1} :=
    isClosed_antitone.preimage continuous_snd.fst
  have hb : IsClosed {q : DeltaSpace | ∀ m, deltaPartial q m ≤ q.2.2.2} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun m => isClosed_le ?_ continuous_snd.snd.snd
    unfold deltaPartial
    fun_prop
  exact hp.inter (hm.inter (hap.inter (ham.inter hb)))

lemma validDelta_plus_summable {q : DeltaSpace} (h : ValidDelta q) :
    Summable (fun k => (q.1 k)^2) := by
  apply summable_of_sum_range_le (fun k => sq_nonneg (q.1 k))
  intro m
  have hn : 0 ≤ ∑ k ∈ Finset.range m, (q.2.1 k)^2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hb := h.2.2.2.2 m
  unfold deltaPartial at hb
  linarith

lemma validDelta_minus_summable {q : DeltaSpace} (h : ValidDelta q) :
    Summable (fun k => (q.2.1 k)^2) := by
  apply summable_of_sum_range_le (fun k => sq_nonneg (q.2.1 k))
  intro m
  have hn : 0 ≤ ∑ k ∈ Finset.range m, (q.1 k)^2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hb := h.2.2.2.2 m
  unfold deltaPartial at hb
  linarith

lemma validDelta_tsum_le {q : DeltaSpace} (h : ValidDelta q) :
    (∑' k, (q.1 k)^2) + (∑' k, (q.2.1 k)^2) ≤ q.2.2.2 := by
  have hp := validDelta_plus_summable h
  have hm := validDelta_minus_summable h
  have hb : ∀ m, ∑ k ∈ Finset.range m, ((q.1 k)^2 + (q.2.1 k)^2) ≤ q.2.2.2 := by
    intro m
    simpa only [Finset.sum_add_distrib, deltaPartial] using h.2.2.2.2 m
  have ht := Real.tsum_le_of_sum_range_le (fun k => add_nonneg (sq_nonneg _) (sq_nonneg _)) hb
  rwa [hp.tsum_add hm] at ht

def omegaOfDelta (q : DeltaSpace) (h : ValidDelta q) : Omega where
  alphaPlus := q.1
  alphaMinus := q.2.1
  gamma1 := q.2.2.1
  gamma2 := q.2.2.2 - ((∑' k, (q.1 k)^2) + ∑' k, (q.2.1 k)^2)
  plus_nonneg := h.1
  minus_nonneg := h.2.1
  plus_antitone := h.2.2.1
  minus_antitone := h.2.2.2.1
  plus_sq_summable := validDelta_plus_summable h
  minus_sq_summable := validDelta_minus_summable h
  gamma2_nonneg := sub_nonneg.mpr (validDelta_tsum_le h)

@[simp] lemma omegaOfDelta_delta (q : DeltaSpace) (h : ValidDelta q) :
    (omegaOfDelta q h).delta = q.2.2.2 := by
  simp only [Omega.delta, omegaOfDelta]
  ring

@[simp] lemma omegaOfDelta_coordinates (q : DeltaSpace) (h : ValidDelta q) :
    (omegaOfDelta q h).deltaCoordinates = q := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  exact omegaOfDelta_delta q h

lemma omega_coordinates_valid (ω : Omega) : ValidDelta ω.deltaCoordinates := by
  refine ⟨ω.plus_nonneg, ω.minus_nonneg, ω.plus_antitone, ω.minus_antitone, ?_⟩
  intro m
  have hp := ω.plus_sq_summable.sum_le_tsum (Finset.range m) (fun k _ => sq_nonneg (ω.alphaPlus k))
  have hm := ω.minus_sq_summable.sum_le_tsum (Finset.range m) (fun k _ => sq_nonneg (ω.alphaMinus k))
  change (∑ k ∈ Finset.range m, (ω.alphaPlus k)^2) +
    (∑ k ∈ Finset.range m, (ω.alphaMinus k)^2) ≤ ω.delta
  unfold Omega.delta
  linarith [ω.gamma2_nonneg]

@[simp] lemma omegaOfDelta_of_omega (ω : Omega) :
    omegaOfDelta ω.deltaCoordinates (omega_coordinates_valid ω) = ω := by
  apply deltaCoordinates_injective
  simp

abbrev DeltaBoundary := {q : DeltaSpace // ValidDelta q}

def omegaFromChart (q : DeltaBoundary) : Omega := omegaOfDelta q.val q.property

lemma continuous_omegaFromChart : Continuous omegaFromChart := by
  apply continuous_induced_rng.mpr
  simpa only [Function.comp_def, omegaFromChart, omegaOfDelta_coordinates] using
    (continuous_subtype_val : Continuous (Subtype.val : DeltaBoundary → DeltaSpace))

lemma measurable_omegaFromChart : Measurable omegaFromChart :=
  continuous_omegaFromChart.measurable

lemma range_deltaCoordinates : Set.range Omega.deltaCoordinates = {q | ValidDelta q} := by
  ext q
  constructor
  · rintro ⟨ω,rfl⟩
    exact omega_coordinates_valid ω
  · intro h
    exact ⟨omegaOfDelta q h, omegaOfDelta_coordinates q h⟩

lemma isClosedEmbedding_deltaCoordinates : Topology.IsClosedEmbedding Omega.deltaCoordinates :=
  ⟨isEmbedding_deltaCoordinates, by rw [range_deltaCoordinates]; exact isClosed_validDelta⟩

instance : PolishSpace Omega := isClosedEmbedding_deltaCoordinates.polishSpace

/-- Exact topological identification with the paper's auxiliary Ω′ carrier. -/
def omegaDeltaHomeomorph : Omega ≃ₜ DeltaBoundary where
  toFun ω := ⟨ω.deltaCoordinates, omega_coordinates_valid ω⟩
  invFun := omegaFromChart
  left_inv := omegaOfDelta_of_omega
  right_inv q := by
    apply Subtype.ext
    exact omegaOfDelta_coordinates q.val q.property
  continuous_toFun := continuous_deltaCoordinates.subtype_mk _
  continuous_invFun := continuous_omegaFromChart

end OrbitalBeta.Foundations
