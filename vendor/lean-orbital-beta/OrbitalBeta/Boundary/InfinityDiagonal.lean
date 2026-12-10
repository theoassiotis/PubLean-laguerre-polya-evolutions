module

public import OrbitalBeta.Foundations.InfinityCanonical
public import Mathlib.Probability.Independence.Basic



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta
open Draft Foundations

lemma iIndepFun_dirac_of_measurableSingleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {ι : Type*} {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] (f : ∀ i, X → Y i) (a : X) :
    iIndepFun f (Measure.dirac a) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ i ∈ S, f i a ∈ sets i
  · have hm : a ∈ ⋂ i ∈ S, f i ⁻¹' sets i := by simpa only [Set.mem_iInter, Set.mem_preimage] using h
    rw [Measure.dirac_apply_of_mem hm]
    symm
    apply Finset.prod_eq_one
    intro i hi
    exact Measure.dirac_apply_of_mem (h i hi)
  · push Not at h
    obtain ⟨i,hi,hn⟩ := h
    have hm : a ∉ ⋂ j ∈ S, f j ⁻¹' sets j := by
      intro hm
      exact hn (by simpa only [Set.mem_preimage] using Set.mem_iInter.mp (Set.mem_iInter.mp hm i) hi)
    have hz : (Measure.dirac a) (⋂ j ∈ S, f j ⁻¹' sets j) = 0 := by
      simp only [Measure.dirac_apply, Set.indicator_of_notMem hm]
    rw [hz]
    symm
    apply Finset.prod_eq_zero hi
    have hn' : a ∉ f i ⁻¹' sets i := hn
    simp only [Measure.dirac_apply, Set.indicator_of_notMem hn']

 
theorem iidDiagonal_infinity_of_deterministicBoundary {ω : Omega} {M : Law}
    (h : DeterministicBoundary ω M) : IIDDiagonal .infinity ω M := by
  obtain ⟨a,c,hdir,_,_,_,hd⟩ := h
  constructor
  · rw [hdir]
    exact iIndepFun_dirac_of_measurableSingleton (fun n a => diagonal a n) a
  constructor
  · intro n
    rw [hdir, Measure.map_dirac' (measurable_diagonal n),
      Measure.map_dirac' (measurable_diagonal 0), hd n, hd 0]
  · intro n x
    rw [hdir, integral_dirac]
    rw [hd n]
    simp only [characteristic]
    congr 1
    ring

/-- The actual Dirac law of any consistent array has iid constant diagonals. -/
theorem iidDiagonal_infinity_of_derivative_consistent (a : Draft.Array)
    (ha : ∀ n, a n = derivativeRow (n+1) (a (n+1)))
    {ω : Omega} (hω : OVLimit a ω) :
    IIDDiagonal .infinity ω (Measure.dirac a).toProbabilityMeasure :=
  iidDiagonal_infinity_of_deterministicBoundary
    (deterministicBoundary_of_derivative_consistent a ha hω)

end OrbitalBeta
