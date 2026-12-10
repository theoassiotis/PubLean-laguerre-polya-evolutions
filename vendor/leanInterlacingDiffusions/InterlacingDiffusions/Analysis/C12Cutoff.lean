module

public import InterlacingDiffusions.Analysis.C12LocalJets
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth compact plateau cutoffs and genuine global C¹,² zero extensions of
open-domain tests. -/

set_option maxSynthPendingDepth 4

@[expose] public section

noncomputable section

open Set Filter Function
open scoped Topology ContDiff NNReal

namespace InterlacingDiffusions.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact subset of an open finite-dimensional domain admits a smooth
compactly supported cutoff equal to one on an open neighborhood. -/
theorem exists_smooth_compact_plateau [FiniteDimensional ℝ E]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      range χ ⊆ Icc 0 1 ∧ ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      EqOn χ (fun _ => 1) V := by
  obtain ⟨W,hW,hKW,hWU,hWc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨L,hL,hKL,hLW⟩ := exists_compact_between hK hW hKW
  obtain ⟨χ,hχ,hχrange,hχsupp,hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hW hL.isClosed hLW
  have ht : tsupport χ = closure W := by rw [tsupport,hχsupp]
  refine ⟨χ,hχ,?_,?_,hχrange,interior L,isOpen_interior,hKL,?_,?_⟩
  · rw [HasCompactSupport,ht]
    exact hWc
  · simpa only [ht] using hWU
  · exact (interior_subset.trans hLW).trans (subset_closure.trans hWU)
  · intro p hp
    exact (hχone p).mp (interior_subset hp)

/-- Multiplication by a cutoff, followed by zero extension outside the original
open domain.  No regularity of the original function outside that domain is used. -/
def cutoffValue (U : Set (ℝ × E)) (F : ℝ → E → ℝ) (χ : (ℝ × E) → ℝ) : ℝ → E → ℝ :=
  by
    classical
    exact fun t x => if (t,x) ∈ U then χ (t,x) * F t x else 0

omit [NormedSpace ℝ E] in
lemma support_cutoffValue_subset {U : Set (ℝ × E)} {F : ℝ → E → ℝ}
    {χ : (ℝ × E) → ℝ} :
    support (uncurry (cutoffValue U F χ)) ⊆ tsupport χ := by
  intro p hp
  by_contra hn
  have hz : χ p = 0 := image_eq_zero_of_notMem_tsupport hn
  exact hp (by simp [uncurry,cutoffValue,hz])

omit [NormedSpace ℝ E] in
lemma hasCompactSupport_cutoffValue {U : Set (ℝ × E)} {F : ℝ → E → ℝ}
    {χ : (ℝ × E) → ℝ} (hχ : HasCompactSupport χ) :
    HasCompactSupport (uncurry (cutoffValue U F χ)) :=
  hχ.mono' support_cutoffValue_subset

omit [NormedSpace ℝ E] in
lemma tsupport_cutoffValue_subset {U : Set (ℝ × E)} {F : ℝ → E → ℝ}
    {χ : (ℝ × E) → ℝ} :
    tsupport (uncurry (cutoffValue U F χ)) ⊆ tsupport χ :=
  closure_minimal support_cutoffValue_subset (isClosed_tsupport _)

/-- A global compactly supported test whose actual separate jets agree with the
local test on an open neighborhood of the specified compact set. -/
structure C12CompactExtension {U : Set (ℝ × E)} {F : ℝ → E → ℝ}
    (J : C12JetsOn U F) (K : Set (ℝ × E)) where
  value : ℝ → E → ℝ
  jets : C12Jets value
  neighborhood : Set (ℝ × E)
  isOpen_neighborhood : IsOpen neighborhood
  subset_neighborhood : K ⊆ neighborhood
  neighborhood_subset : neighborhood ⊆ U
  eqOn_value : EqOn (uncurry value) (uncurry F) neighborhood
  eqOn_time : EqOn (uncurry jets.time) (uncurry J.time) neighborhood
  eqOn_space : EqOn (uncurry jets.space) (uncurry J.space) neighborhood
  eqOn_hessian : EqOn (uncurry jets.hessian) (uncurry J.hessian) neighborhood
  hasCompactSupport_value : HasCompactSupport (uncurry value)

namespace C12JetsOn

variable {U : Set (ℝ × E)} {F : ℝ → E → ℝ}

/-- The actual global jet of the cutoff zero extension. -/
def cutoff (J : C12JetsOn U F) (hU : IsOpen U) {χ : (ℝ × E) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U) :
    C12Jets (cutoffValue U F χ) := by
  apply C12Jets.of_locally
  intro p
  by_cases hp : p ∈ U
  · refine ⟨U,hU,hp,?_⟩
    have L : C12JetsOn U (fun t x => χ (t,x) * F t x) :=
      ((C12Jets.of_contDiff (F := fun t x => χ (t,x)) hχ).on U).mul J
    exact ⟨L.congr hU (fun q hq => by simp [uncurry,cutoffValue,hq])⟩
  · have hpχ : p ∉ tsupport χ := fun h => hp (hχU h)
    refine ⟨(tsupport χ)ᶜ,(isClosed_tsupport _).isOpen_compl,hpχ,?_⟩
    apply Nonempty.intro
    apply (C12JetsOn.zero ((tsupport χ)ᶜ)).congr (isClosed_tsupport _).isOpen_compl
    intro q hq
    have hqχ : χ q = 0 := image_eq_zero_of_notMem_tsupport hq
    simp only [uncurry,cutoffValue,hqχ,zero_mul,ite_self]

/-- All actual separate jets of the extension are supported inside the cutoff's
support, including near the boundary of the original domain. -/
lemma cutoff_support_jets (J : C12JetsOn U F) (hU : IsOpen U) {χ : (ℝ × E) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U) :
    support (uncurry (J.cutoff hU hχ hχU).time) ⊆ tsupport χ ∧
    support (uncurry (J.cutoff hU hχ hχU).space) ⊆ tsupport χ ∧
    support (uncurry (J.cutoff hU hχ hχU).hessian) ⊆ tsupport χ := by
  obtain ⟨ht,hx,hxx⟩ := (J.cutoff hU hχ hχU).support_jets_subset
  exact ⟨ht.trans tsupport_cutoffValue_subset,hx.trans tsupport_cutoffValue_subset,
    hxx.trans tsupport_cutoffValue_subset⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- On a plateau the value of the extension agrees with the original test. -/
lemma cutoffValue_eqOn {χ : (ℝ × E) → ℝ} {V : Set (ℝ × E)}
    (hVU : V ⊆ U) (hχV : EqOn χ (fun _ => 1) V) :
    EqOn (uncurry (cutoffValue U F χ)) (uncurry F) V := by
  intro p hp
  simp [uncurry,cutoffValue,hVU hp,hχV hp]

/-- Every genuine local C¹,² test admits an actual compactly supported global
extension preserving all four jets near a compact subset of its open domain. -/
theorem exists_extension [FiniteDimensional ℝ E] (J : C12JetsOn U F)
    (hU : IsOpen U) {K : Set (ℝ × E)} (hK : IsCompact K) (hKU : K ⊆ U) :
    Nonempty (C12CompactExtension J K) := by
  obtain ⟨χ,hχ,hχc,hχU,hχrange,V,hV,hKV,hVU,hχV⟩ :=
    exists_smooth_compact_plateau hU hK hKU
  let L := J.cutoff hU hχ hχU
  have hv : EqOn (uncurry (cutoffValue U F χ)) (uncurry F) V := cutoffValue_eqOn hVU hχV
  obtain ⟨ht,hx,hxx⟩ := L.jets_eqOn (J.mono hVU) hV hv
  exact ⟨⟨cutoffValue U F χ,L,V,hV,hKV,hVU,hv,ht,hx,hxx,hasCompactSupport_cutoffValue hχc⟩⟩

end C12JetsOn

namespace C12Jets

variable {F : ℝ → E → ℝ}

/-- All separate jets of a compactly supported C¹,² test have uniform global
norm bounds. -/
lemma bounded_jets_of_hasCompactSupport (J : C12Jets F)
    (hF : HasCompactSupport (uncurry F)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t x, |F t x| ≤ B ∧ |J.time t x| ≤ B ∧
      ‖J.space t x‖ ≤ B ∧ ‖J.hessian t x‖ ≤ B := by
  obtain ⟨ht,hx,hxx⟩ := J.hasCompactSupport_jets hF
  obtain ⟨B₀,hB₀⟩ := J.continuous_value.bounded_above_of_compact_support hF
  obtain ⟨B₁,hB₁⟩ := J.continuous_time.bounded_above_of_compact_support ht
  obtain ⟨B₂,hB₂⟩ := J.continuous_space.bounded_above_of_compact_support hx
  obtain ⟨B₃,hB₃⟩ := J.continuous_hessian.bounded_above_of_compact_support hxx
  refine ⟨max 0 (max B₀ (max B₁ (max B₂ B₃))),le_max_left _ _,?_⟩
  intro t x
  have h₀ := hB₀ (t,x)
  have h₁ := hB₁ (t,x)
  have h₂ := hB₂ (t,x)
  have h₃ := hB₃ (t,x)
  simp only [uncurry,Real.norm_eq_abs] at h₀ h₁
  exact ⟨h₀.trans (le_trans (le_max_left _ _) (le_max_right _ _)),
    h₁.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    h₂.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))),
    h₃.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))⟩

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : ℝ → (ι → ℝ) → ℝ}

/-- Compact support gives the global coordinate caps used in bounded Itô. -/
lemma bounded_partials_of_hasCompactSupport (J : C12Jets G)
    (hG : HasCompactSupport (uncurry G)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ i t x, |J.partial i t x| ≤ B) ∧
      (∀ i j t x, |J.secondPartial i j t x| ≤ B) := by
  obtain ⟨B,hB,h⟩ := J.bounded_jets_of_hasCompactSupport hG
  refine ⟨B,hB,?_,?_⟩
  · intro i t x
    have hn : ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ = 1 := by simp [Pi.norm_single]
    calc
      |J.partial i t x| = ‖J.space t x (Pi.single i 1)‖ := by rfl
      _ ≤ ‖J.space t x‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ := (J.space t x).le_opNorm _
      _ ≤ B := by rw [hn,mul_one]; exact (h t x).2.2.1
  · intro i j t x
    have hi : ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ = 1 := by simp [Pi.norm_single]
    have hj : ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ = 1 := by simp [Pi.norm_single]
    calc
      |J.secondPartial i j t x| = ‖J.hessian t x (Pi.single i 1) (Pi.single j 1)‖ := by rfl
      _ ≤ ‖J.hessian t x (Pi.single i 1)‖ * ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ :=
        (J.hessian t x (Pi.single i 1)).le_opNorm _
      _ = ‖J.hessian t x (Pi.single i 1)‖ := by rw [hj,mul_one]
      _ ≤ ‖J.hessian t x‖ * ‖(Pi.single i (1 : ℝ) : ι → ℝ)‖ := (J.hessian t x).le_opNorm _
      _ ≤ B := by rw [hi,mul_one]; exact (h t x).2.2.2

end Coordinates
end C12Jets

namespace C12CompactExtension

variable {U K : Set (ℝ × E)} {F : ℝ → E → ℝ} {J : C12JetsOn U F}

lemma hasCompactSupport_jets (L : C12CompactExtension J K) :
    HasCompactSupport (uncurry L.jets.time) ∧ HasCompactSupport (uncurry L.jets.space) ∧
      HasCompactSupport (uncurry L.jets.hessian) :=
  L.jets.hasCompactSupport_jets L.hasCompactSupport_value

lemma bounded_jets (L : C12CompactExtension J K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t x, |L.value t x| ≤ B ∧ |L.jets.time t x| ≤ B ∧
      ‖L.jets.space t x‖ ≤ B ∧ ‖L.jets.hessian t x‖ ≤ B :=
  L.jets.bounded_jets_of_hasCompactSupport L.hasCompactSupport_value

section Coordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {U K : Set (ℝ × (ι → ℝ))} {G : ℝ → (ι → ℝ) → ℝ} {J : C12JetsOn U G}

lemma bounded_partials_real (L : C12CompactExtension J K) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ i t x, |L.jets.partial i t x| ≤ B) ∧
      (∀ i j t x, |L.jets.secondPartial i j t x| ≤ B) :=
  L.jets.bounded_partials_of_hasCompactSupport L.hasCompactSupport_value

/-- Nonnegative coordinate caps in the exact bounded Itô convention. -/
lemma bounded_partials (L : C12CompactExtension J K) :
    ∃ C₁ C₂ : ℝ≥0, (∀ t x i, ‖L.jets.partial i t x‖ ≤ (C₁ : ℝ)) ∧
      (∀ t x i j, ‖L.jets.secondPartial i j t x‖ ≤ (C₂ : ℝ)) := by
  obtain ⟨B,hB,h₁,h₂⟩ := L.bounded_partials_real
  exact ⟨⟨B,hB⟩,⟨B,hB⟩,fun t x i => h₁ i t x,fun t x i j => h₂ i j t x⟩

end Coordinates
end C12CompactExtension
end InterlacingDiffusions.Analysis
