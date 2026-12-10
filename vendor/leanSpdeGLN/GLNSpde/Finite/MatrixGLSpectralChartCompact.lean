module

public import GLNSpde.Finite.MatrixGLSpectralChartCutoff

/-! Genuine globally smooth compact cutoffs agreeing with a smooth local
function near an entire compact subset of its smooth locus. This is the
localization adapter for increasing compact simple spectral strata. -/

@[expose] public section

open Filter Set Function
open scoped BigOperators Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

/-- A finite-dimensional smooth compact bump can equal one near a whole
compact subset of a prescribed open set. The construction takes a finite
subcover of the already checked point bumps and combines their plateaus. -/
theorem spectralChart_exists_compact_bump {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K S : Set E) (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ S ∧
      ∀ z ∈ K, χ =ᶠ[𝓝 z] (fun _ => 1) := by
  classical
  choose χ hχ hχc hχs hχone using
    (fun x : K => spectralChart_exists_bump (hS.mem_nhds (hKS x.property)))
  choose U hUsub hUopen hUmem using
    (fun x : K => mem_nhds_iff.mp (hχone x))
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hUmem ⟨y,hy⟩⟩
  obtain ⟨t,htcover⟩ := hK.elim_finite_subcover U hUopen hcover
  let g : E → ℝ := fun y => 1 - ∏ x ∈ t, (1-χ x y)
  have hUnion : IsCompact (⋃ x ∈ t, tsupport (χ x)) :=
    t.isCompact_biUnion fun x _ => (hχc x).isCompact
  have hsupp : support g ⊆ ⋃ x ∈ t, tsupport (χ x) := by
    intro y hy
    by_contra hn
    have hz (x : K) (hx : x ∈ t) : χ x y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hn (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,hh⟩⟩))
    apply hy
    have hprod : (∏ x ∈ t, (1-χ x y)) = 1 :=
      Finset.prod_eq_one fun x hx => by rw [hz x hx]; simp
    simp only [g,hprod,sub_self]
  have htsupp : tsupport g ⊆ ⋃ x ∈ t, tsupport (χ x) :=
    closure_minimal hsupp hUnion.isClosed
  refine ⟨g,?_,?_,?_,?_⟩
  · apply contDiff_const.sub
    apply contDiff_prod
    intro x _
    exact contDiff_const.sub (hχ x)
  · exact hUnion.of_isClosed_subset isClosed_closure htsupp
  · exact htsupp.trans (iUnion_subset fun x => iUnion_subset fun _ => hχs x)
  · intro z hz
    obtain ⟨x,hxt,hzx⟩ := mem_iUnion₂.mp (htcover hz)
    have hnear : ∀ᶠ y in 𝓝 z, y ∈ U x := (hUopen x).mem_nhds hzx
    exact hnear.mono fun y hy => by
      have hxy : χ x y = 1 := hUsub x hy
      have hprod : (∏ a ∈ t, (1-χ a y)) = 0 := Finset.prod_eq_zero hxt (by rw [hxy]; simp)
      simp only [g,hprod,sub_zero]

/-- An arbitrary smooth real local function has a globally smooth compact
extension agreeing near every point of a given compact subset of its open
smooth locus. -/
theorem spectralChart_exists_contDiff_compact_extension {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (K S : Set E) (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S)
    (hf : ∀ w ∈ S, ContDiffAt ℝ ∞ f w) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ S ∧
      ∀ z ∈ K, g =ᶠ[𝓝 z] f := by
  obtain ⟨χ,hχ,hχc,hχs,hχone⟩ := spectralChart_exists_compact_bump K S hK hS hKS
  let g := χ*f
  refine ⟨g,?_,hχc.mul_right,(tsupport_mul_subset_left).trans hχs,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro w
    by_cases hw : w ∈ tsupport χ
    · exact hχ.contDiffAt.mul (hf w (hχs hw))
    · have hzero : χ =ᶠ[𝓝 w] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hw
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      exact hzero.mono fun y hy => by simp [g,hy]
  · intro z hz
    exact (hχone z hz).mono fun y hy => by simp [g,hy]

/-- The actual sorted spectral coordinate has a globally smooth compact
extension on every compact subset of the genuine simple-spectrum locus. -/
theorem spectralChartEigenvalue_exists_compact_extension {n : ℕ}
    (K : Set (Draft.MatrixDriver n → ℝ)) (hK : IsCompact K)
    (hs : ∀ z ∈ K, Function.Injective (fun j => spectralChartEigenvalue j z)) (i : Fin n) :
    ∃ g : (Draft.MatrixDriver n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ {z | Function.Injective (fun j => spectralChartEigenvalue j z)} ∧
        ∀ z ∈ K, g =ᶠ[𝓝 z] spectralChartEigenvalue i :=
  spectralChart_exists_contDiff_compact_extension (spectralChartEigenvalue i) K _ hK
    (isOpen_spectralChartSimpleSet n) hs
    (fun z hz => contDiffAt_spectralChartEigenvalue_of_simple z i hz)

end GLNSpde
