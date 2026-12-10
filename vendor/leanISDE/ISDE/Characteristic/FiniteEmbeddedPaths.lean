import ISDE.Finite.ParticlePositivePathLaw
import ISDE.Finite.AlternatingTransitionTests
import ISDE.Dynamics

/-! Recover the scaled finite coordinates on supported embedded paths
in the Skorokhod coupling of §4.2. -/

open Filter MeasureTheory Set
open scoped Topology

namespace ISDE

/-- Take the first N labelled particles of the enhanced state. -/
def takeFiniteRow (N : ℕ) (a : OmegaPlus) : WFin N :=
  ⟨fun i => (particles a).val i.val,
    fun _ _ hij => (particles a).property.1 hij,
    fun i => (particles a).property.2 i.val⟩

theorem continuous_takeFiniteRow (N : ℕ) : Continuous (takeFiniteRow N) :=
  (continuous_pi fun i : Fin N => (continuous_apply i.val).comp
    (continuous_subtype_val.comp continuous_particles)).subtype_mk _

@[simp] theorem takeFiniteRow_embedScaled {N : ℕ} (x : WFin N) :
    takeFiniteRow N (embedScaled x) = x := by
  apply Subtype.ext
  funext i
  exact dite_eq_left i.isLt

def takeFinitePath (N : ℕ) (p : Path OmegaPlus) : Path (WFin N) :=
  (⟨takeFiniteRow N, continuous_takeFiniteRow N⟩ : C(OmegaPlus, WFin N)).comp p

theorem continuous_takeFinitePath (N : ℕ) : Continuous (takeFinitePath N) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_takeFiniteRow N).comp continuous_eval

theorem continuous_embedPath {N : ℕ} :
    Continuous (embedPath : Path (WFin N) → Path OmegaPlus) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_embedScaled.comp continuous_eval

@[simp] theorem takeFinitePath_embedPath {N : ℕ} (p : Path (WFin N)) :
    takeFinitePath N (embedPath p) = p := by
  apply ContinuousMap.ext
  intro t
  exact takeFiniteRow_embedScaled (p t)

theorem measurableSet_strictFinitePath (N : ℕ) :
    MeasurableSet {p : Path (WFin N) | ∀ t, (p t).val ∈ Finite.strictPositiveFiniteChamber N} := by
  let U : Set (WFin N) := Subtype.val ⁻¹' Finite.strictPositiveFiniteChamber N
  have hU : IsOpen U := (Finite.isOpen_strictPositiveFiniteChamber N).preimage continuous_subtype_val
  have he : {p : Path (WFin N) | ∀ t, (p t).val ∈ Finite.strictPositiveFiniteChamber N} =
      {p | p 0 ∈ U} ∩ {p | ∀ t > 0, p t ∈ U} := by
    ext p
    constructor
    · intro h
      exact ⟨h 0, fun t _ => h t⟩
    · rintro ⟨h₀,hp⟩ t
      rcases eq_zero_or_pos t with rfl | ht
      · exact h₀
      · exact hp t ht
  rw [he]
  exact (ContinuousMap.measurable_eval 0 hU.measurableSet).inter
    (ISDE.Finite.measurableSet_pathStaysIn_open_positive_times hU)

/-- The embedded finite law is supported on the exact image. The rows
are strictly positive and simple at every time from a strict start. -/
theorem ae_scaledPathLaw_exactImage_strict {η : ℝ} (F : FiniteSystem η)
    (n : ℕ) (x : WFin (n+1)) (hx : x.val ∈ Finite.strictPositiveFiniteChamber (n+1)) :
    ∀ᵐ p ∂(scaledPathLaw F n x).toMeasure,
      embedPath (takeFinitePath (n+1) p) = p ∧
        ∀ t, (takeFinitePath (n+1) p t).val ∈ Finite.strictPositiveFiniteChamber (n+1) := by
  rw [scaledPathLaw, ProbabilityMeasure.toMeasure_map]
  have hM : MeasurableSet {p : Path OmegaPlus | embedPath (takeFinitePath (n+1) p) = p ∧
        ∀ t, (takeFinitePath (n+1) p t).val ∈ Finite.strictPositiveFiniteChamber (n+1)} :=
    (isClosed_eq (continuous_embedPath.comp (continuous_takeFinitePath _)) continuous_id).measurableSet.inter
      ((continuous_takeFinitePath _).measurable (measurableSet_strictFinitePath _))
  apply (ae_map_iff measurable_embedPath.aemeasurable hM).mpr
  filter_upwards [(F.spec n x).1] with p hp
  change embedPath (takeFinitePath (n+1) (embedPath p)) = embedPath p ∧
    ∀ t, (takeFinitePath (n+1) (embedPath p) t).val ∈ Finite.strictPositiveFiniteChamber (n+1)
  rw [takeFinitePath_embedPath]
  exact ⟨rfl, fun t => hp.2.2 hx t⟩

end ISDE
