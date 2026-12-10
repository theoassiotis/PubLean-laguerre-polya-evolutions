module

public import OrbitalBeta.Foundations.InfiniteDiagonalLaw
public import OrbitalBeta.Foundations.DiagonalCharacteristic
public import Mathlib.MeasureTheory.Constructions.Cylinders




@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace OrbitalBeta.Foundations
open Draft

def initialCoordinates {Y : Type*} (n : ℕ) (x : ℕ → Y) : Fin (n+1) → Y :=
  fun i => x i.val

theorem measurable_initialCoordinates {Y : Type*} [MeasurableSpace Y] (n : ℕ) :
    Measurable (initialCoordinates (Y := Y) n) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

theorem continuous_initialCoordinates {Y : Type*} [TopologicalSpace Y] (n : ℕ) :
    Continuous (initialCoordinates (Y := Y) n) :=
  continuous_pi fun i => continuous_apply i.val

/-- All initial nonempty-segment projection laws determine a finite
measure on the entire sequence space. No topology is required. -/
theorem measure_eq_of_initialCoordinates {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure (ℕ → Y)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n, Measure.map (initialCoordinates n) μ = Measure.map (initialCoordinates n) ν) :
    μ = ν := by
  classical
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℕ => Y))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro E hE
    obtain ⟨I, U, hU, rfl⟩ := (mem_measurableCylinders E).mp hE
    let n : ℕ := I.sup id
    have hIn (i : I) : i.val < n+1 :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)
    let proj : (Fin (n+1) → Y) → ((i : I) → Y) := fun x i => x ⟨i.val, hIn i⟩
    have hp : Measurable proj := Measurable.of_eval fun i => measurable_pi_apply _
    have hpre : MeasurableSet (proj ⁻¹' U) := hp hU
    have hevent : cylinder I U = initialCoordinates n ⁻¹' (proj ⁻¹' U) := rfl
    have he := congrArg (fun ρ : Measure (Fin (n+1) → Y) => ρ (proj ⁻¹' U)) (h n)
    rw [Measure.map_apply (measurable_initialCoordinates n) hpre,
      Measure.map_apply (measurable_initialCoordinates n) hpre] at he
    simpa only [← hevent] using he
  · have he := congrArg (fun ρ : Measure (Fin 1 → Y) => ρ univ) (h 0)
    simpa only [Measure.map_apply (measurable_initialCoordinates 0) MeasurableSet.univ,
      preimage_univ] using he

theorem map_initialCoordinates_iidDiagonalLaw (t : PositiveTheta) (ω : Omega) (n : ℕ) :
    Measure.map (initialCoordinates n) (iidDiagonalLaw t ω) =
      Measure.pi (fun _ : Fin (n+1) => finiteDiagonalLaw t ω) := by
  change Measure.map (fun x : ℕ → ℝ => fun i : Fin (n+1) => x i.val)
    (Measure.infinitePi (fun _ : ℕ => finiteDiagonalLaw t ω)) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin (n+1) => i.val)
    Fin.val_injective, Measure.infinitePi_eq_pi]

theorem map_initialCoordinates_diagonalLaw (M : Draft.Law) (n : ℕ) :
    Measure.map (initialCoordinates n) (diagonalLaw M) =
      Measure.map (fun a : Draft.Array => fun i : Fin (n+1) => diagonal a i.val)
        (M : Measure Draft.Array) := by
  rw [diagonalLaw, Measure.map_map (measurable_initialCoordinates n) measurable_diagonalSequence]
  rfl

/-- The whole iid-law identity supplies every actual scalar marginal. -/
theorem map_diagonal_eq_finiteDiagonalLaw_of_diagonalLaw_eq
    (t : PositiveTheta) (ω : Omega) (M : Draft.Law)
    (h : diagonalLaw M = iidDiagonalLaw t ω) (n : ℕ) :
    Measure.map (fun a : Draft.Array => diagonal a n) (M : Measure Draft.Array) =
      finiteDiagonalLaw t ω := by
  have hm := congrArg (Measure.map (fun x : ℕ → ℝ => x n)) h
  rw [diagonalLaw, Measure.map_map (measurable_pi_apply n) measurable_diagonalSequence,
    iidDiagonalLaw, Measure.infinitePi_map_eval] at hm
  exact hm




theorem iidDiagonal_of_diagonalLaw_eq
    (t : PositiveTheta) (ω : Omega) (M : Draft.Law)
    (h : diagonalLaw M = iidDiagonalLaw t ω) : IIDDiagonal (.finite t) ω M := by
  have hscalar := map_diagonal_eq_finiteDiagonalLaw_of_diagonalLaw_eq t ω M h
  refine ⟨?_, ?_, ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_diagonal]
    change diagonalLaw M = _
    simp_rw [hscalar]
    exact h
  · intro n
    rw [hscalar n, hscalar 0]
  · intro n x
    rw [← charFun_finiteDiagonalLaw t ω x, ← hscalar n,
      charFun_apply_real, integral_map (measurable_diagonal n).aemeasurable (by fun_prop)]
    congr 1
    funext a
    congr 1
    ring

end OrbitalBeta.Foundations
