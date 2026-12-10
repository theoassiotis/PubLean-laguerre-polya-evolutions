module

public import GLNSpde.Finite.MatrixGLSpectralChartStrata

/-! Strict nesting and cofinality of the actual compact spectral strata. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology
open LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

theorem spectralChartPositiveSensor_pos_iff {n : ℕ} (η : ℝ) (z : MatrixDriver n → ℝ) :
    0 < spectralChartPositiveSensor η z ↔ ∀ i, η < spectralChartEigenvalue i z := by
  rw [spectralChartPositiveSensor,Finset.lt_inf'_iff]
  constructor
  · intro h i
    exact sub_pos.mp (h (some i) (Finset.mem_univ _))
  · intro h p _
    cases p with
    | none => norm_num
    | some i => exact sub_pos.mpr (h i)

theorem spectralChartStratumSensor_pos_iff {n m : ℕ} (z : MatrixDriver n → ℝ) :
    0 < spectralChartStratumSensor n m z ↔
      ‖z‖ < (m:ℝ)+1 ∧ (∀ i, spectralChartFloor m < spectralChartEigenvalue i z) ∧
        ∀ i j, i ≠ j → spectralChartFloor m < |spectralChartEigenvalue i z-spectralChartEigenvalue j z| := by
  simp only [spectralChartStratumSensor,lt_min_iff,sub_pos,
    spectralChartPositiveSensor_pos_iff,jacobiGapSensor_pos_iff]

/-- A whole compact stratum lies strictly inside the next sensor domain. -/
theorem spectralChartCompactStratum_subset_next_positive {n m : ℕ}
    (z : MatrixDriver n → ℝ) (hz : z ∈ spectralChartCompactStratum n m) :
    0 < spectralChartStratumSensor n (m+1) z := by
  have hh := (spectralChartStratumSensor_nonneg_iff z).mp hz
  have hfloor : spectralChartFloor (m+1) < spectralChartFloor m := by
    unfold spectralChartFloor
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    linarith
  apply (spectralChartStratumSensor_pos_iff z).mpr
  refine ⟨?_,fun i => hfloor.trans_le (hh.2.1 i),fun i j hij => hfloor.trans_le (hh.2.2 i j hij)⟩
  have hcast : (m:ℝ)+1 < ((m+1:ℕ):ℝ)+1 := by push_cast; linarith
  exact hh.1.trans_lt hcast

/-- The continuous sensors themselves increase with the compact stratum. -/
theorem spectralChartStratumSensor_mono (n : ℕ) (z : MatrixDriver n → ℝ) :
    Monotone (fun m => spectralChartStratumSensor n m z) := by
  intro m k hmk
  have hr : (m:ℝ)+1 ≤ (k:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hmk 1
  have hf : spectralChartFloor k ≤ spectralChartFloor m :=
    one_div_le_one_div_of_le (by positivity) hr
  have hp : spectralChartPositiveSensor (spectralChartFloor m) z ≤
      spectralChartPositiveSensor (spectralChartFloor k) z := by
    simp only [spectralChartPositiveSensor]
    rw [Finset.le_inf'_iff]
    rintro (_ | i) _
    · exact Finset.inf'_le _ (Finset.mem_univ (none : Option (Fin n)))
    · exact (Finset.inf'_le _ (Finset.mem_univ (some i))).trans (sub_le_sub_left hf _)
  have hg : jacobiGapSensor n (spectralChartFloor m) (fun i => spectralChartEigenvalue i z) ≤
      jacobiGapSensor n (spectralChartFloor k) (fun i => spectralChartEigenvalue i z) := by
    simp only [jacobiGapSensor]
    rw [Finset.le_inf'_iff]
    rintro (_ | ⟨i,j⟩) _
    · exact Finset.inf'_le _ (Finset.mem_univ (none : Option (Fin n × Fin n)))
    · by_cases hij : i=j
      · simp only [hij,ite_true]
        exact Finset.inf'_le _ (Finset.mem_univ (none : Option (Fin n × Fin n)))
      · have hh := Finset.inf'_le (fun p : Option (Fin n × Fin n) =>
            match p with
            | none => (1:ℝ)
            | some (i,j) => if i=j then 1 else |spectralChartEigenvalue i z-spectralChartEigenvalue j z|-spectralChartFloor m)
            (Finset.mem_univ (some (i,j)))
        simp only [hij,ite_false] at hh ⊢
        exact hh.trans (sub_le_sub_left hf _)
  exact min_le_min (sub_le_sub_right hr _) (min_le_min hp hg)

/-- Every compact subset of the positive simple locus lies inside one
strict sensor domain. This is the uniform compact-path localization bridge,
not merely a pointwise union assertion. -/
theorem spectralChartCompactStratum_cofinal_on_compacts {n : ℕ}
    (K : Set (MatrixDriver n → ℝ)) (hK : IsCompact K)
    (hs : ∀ z ∈ K, Function.Injective (fun i => spectralChartEigenvalue i z))
    (hp : ∀ z ∈ K, ∀ i, 0 < spectralChartEigenvalue i z) :
    ∃ m : ℕ, ∀ z ∈ K, 0 < spectralChartStratumSensor n m z := by
  classical
  let U (m : ℕ) := {z : MatrixDriver n → ℝ | 0 < spectralChartStratumSensor n m z}
  have hUopen (m : ℕ) : IsOpen (U m) :=
    isOpen_lt continuous_const (continuous_spectralChartStratumSensor n m)
  have hcover : K ⊆ ⋃ m, U m := by
    intro z hz
    obtain ⟨m,hm⟩ := (spectralChartCompactStratum_eventually_mem z (hs z hz) (hp z hz)).exists
    exact mem_iUnion.mpr ⟨m+1,spectralChartCompactStratum_subset_next_positive z hm⟩
  obtain ⟨t,htcover⟩ := hK.elim_finite_subcover U hUopen hcover
  refine ⟨t.sup id,?_⟩
  intro z hz
  obtain ⟨m,hmt,hm⟩ := mem_iUnion₂.mp (htcover hz)
  exact hm.trans_le (spectralChartStratumSensor_mono n z (Finset.le_sup hmt))

end GLNSpde
