module

public import InverseWishart.ReciprocalChamber

/-! Positive-coordinate reference measures in the correlation change of variables. -/

@[expose] public section

open scoped BigOperators Classical
open MeasureTheory Set

namespace InverseWishart

def positiveOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}

private theorem orthant_eq_pi (n : ℕ) :
    positiveOrthant n = univ.pi (fun _ : Fin n => Ioi (0 : ℝ)) := by
  ext x
  simp [positiveOrthant, mem_pi]

private theorem measurableSet_positiveOrthant (n : ℕ) : MeasurableSet (positiveOrthant n) := by
  rw [orthant_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioi

def positiveCoordinates {n : ℕ} (x : Fin n → Positive) (i : Fin n) : ℝ :=
  (x i).val

private def orthantEquiv (n : ℕ) :
    positiveOrthant n ≃ᵐ (Fin n → Positive) :=
  MeasurableEquiv.subtypePiEquivPi

theorem measurableEmbedding_positiveCoordinates (n : ℕ) :
    MeasurableEmbedding (@positiveCoordinates n) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_positiveOrthant n)).comp
    (orthantEquiv n).symm.measurableEmbedding

theorem positiveLebesgue_map_coe :
    positiveLebesgue.map (Subtype.val : Positive → ℝ) = volume.restrict (Ioi 0) :=
  map_comap_subtype_coe measurableSet_Ioi _

instance : SigmaFinite positiveLebesgue :=
  SigmaFinite.of_map positiveLebesgue measurable_subtype_coe.aemeasurable
    (positiveLebesgue_map_coe.symm ▸ inferInstanceAs (SigmaFinite (volume.restrict (Ioi 0))))

theorem map_positiveCoordinates (n : ℕ) :
    (Measure.pi fun _ : Fin n => positiveLebesgue).map positiveCoordinates =
      volume.restrict (positiveOrthant n) := by
  let : SigmaFinite (positiveLebesgue.map (Subtype.val : Positive → ℝ)) :=
    positiveLebesgue_map_coe.symm ▸ inferInstanceAs (SigmaFinite (volume.restrict (Ioi 0)))
  rw [orthant_eq_pi]
  change (Measure.pi fun _ : Fin n => positiveLebesgue).map
    (fun x i => (x i).val) = (Measure.pi fun _ : Fin n => volume).restrict _
  rw [Measure.pi_map_pi (fun _ => measurable_subtype_coe.aemeasurable), Measure.restrict_pi_pi]
  simp only [positiveLebesgue_map_coe]

/-- Both change-of-variable formulas use the same absolute Jacobian on positive tuples. -/
theorem reciprocalPositivePi_changeVariables {n : ℕ} {c : ℝ} (hc : 0 < c)
    (g : (Fin n → Positive) → ℝ) :
    let μ := Measure.pi fun _ : Fin n => positiveLebesgue
    let pullback := fun x => (c ^ n * ∏ i, ((x i).val ^ 2)⁻¹) *
      g (reciprocalPositivePi n hc x)
    (Integrable g μ ↔ Integrable pullback μ) ∧
      (∫ x, g x ∂μ) = ∫ x, pullback x ∂μ := by
  dsimp only
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => c / x i
  let G : (Fin n → ℝ) → ℝ :=
    fun x => if hx : x ∈ positiveOrthant n then g (orthantEquiv n ⟨x, hx⟩) else 0
  let H : (Fin n → ℝ) → ℝ :=
    fun x => (c ^ n * ∏ i, (x i ^ 2)⁻¹) * G (T x)
  have hT : Function.Involutive T := by
    intro x
    funext i
    change c / (c / x i) = x i
    by_cases hx : x i = 0
    · simp [hx]
    · field_simp [hc.ne', hx]
  have hpos {x : Fin n → ℝ} (hx : x ∈ positiveOrthant n) : T x ∈ positiveOrthant n :=
    fun i => div_pos hc (hx i)
  have himage : T '' positiveOrthant n = positiveOrthant n := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hpos hy
    · intro hx
      exact ⟨T x, hpos hx, hT x⟩
  obtain ⟨hJint, hJ⟩ := integral_reciprocalOrthant_aux hc (measurableSet_positiveOrthant n)
    (fun _ hx i => (hx i).ne') hT.injective.injOn G
  rw [himage] at hJint hJ
  have hG : G ∘ positiveCoordinates = g := by
    funext x
    exact dite_eq_left (fun i => (x i).property)
  have hH : H ∘ positiveCoordinates = fun x => (c ^ n * ∏ i, ((x i).val ^ 2)⁻¹) *
      g (reciprocalPositivePi n hc x) := by
    funext x
    change (c ^ n * ∏ i, ((x i).val ^ 2)⁻¹) * G (T (positiveCoordinates x)) = _
    congr 1
    exact dite_eq_left (fun _ => div_pos hc (Subtype.property _))
  have hm := measurableEmbedding_positiveCoordinates n
  have hmap := map_positiveCoordinates n
  constructor
  · rw [← hH, ← hG, ← hm.integrable_map_iff, ← hm.integrable_map_iff, hmap]
    exact hJint
  · calc
      (∫ x, g x ∂(Measure.pi fun _ : Fin n => positiveLebesgue)) =
          ∫ x, G x ∂volume.restrict (positiveOrthant n) := by
        rw [← hmap, hm.integral_map]
        exact congrArg (integral _) hG.symm
      _ = ∫ x, H x ∂volume.restrict (positiveOrthant n) := hJ
      _ = _ := by
        rw [← hmap, hm.integral_map]
        exact congrArg (integral _) hH

end InverseWishart
