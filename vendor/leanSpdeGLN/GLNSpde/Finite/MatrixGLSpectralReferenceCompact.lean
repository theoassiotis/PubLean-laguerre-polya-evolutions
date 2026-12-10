module

public import GLNSpde.Finite.MatrixGLSpectralReferenceExit

/-! Uniform compact spectral bounds for the global strict reference, with
all ranks and the zero horizon retained. These are the deterministic bounds
needed to exhaust the actual matrix compact exit clocks in probability. -/

@[expose] public section
open Filter Set MeasureTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal Topology
namespace GLNSpde
open Draft

/-- Pure spectral interior bounds controlling the actual Gram compact clock. -/
def matrixSpectralReferenceDomain (n m : ℕ) : Set (Fin n → ℝ) :=
  {z | (∑ i, z i) < (m:ℝ)+1 ∧ (∀ i, spectralChartFloor m < z i) ∧
    ∀ i j, i ≠ j → spectralChartFloor m < |z i-z j|}

/-- Every compact set of positive simple rows is uniformly inside all
sufficiently large reference domains. No ordering convention is required. -/
theorem matrixSpectralReferenceDomain_eventually_contains_compact {n : ℕ}
    (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (hp : ∀ z ∈ K, ∀ i, 0 < z i) (hs : ∀ z ∈ K, Function.Injective z) :
    ∀ᶠ m in atTop, K ⊆ matrixSpectralReferenceDomain n m := by
  have hf : Tendsto spectralChartFloor atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsumc : Continuous (fun z : Fin n → ℝ => ∑ i, z i) := continuous_finsetSum _ fun i _ => continuous_apply i
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hsumc.continuousOn
  have hsum : ∀ᶠ m : ℕ in atTop, ∀ z ∈ K, (∑ i, z i) < (m:ℝ)+1 := by
    apply eventually_atTop.mpr
    refine ⟨⌈A⌉₊,fun m hm z hz => ?_⟩
    have hcast : (⌈A⌉₊:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    have hbound : (∑ i, z i) ≤ A := (le_abs_self _).trans (hA z hz)
    have hceil := Nat.le_ceil A
    linarith
  have hpos : ∀ᶠ m in atTop, ∀ i, ∀ z ∈ K, spectralChartFloor m < z i := by
    apply Filter.eventually_all.mpr
    intro i
    obtain ⟨δ,hδ,hδbound⟩ := hK.exists_forall_le' (continuous_apply i).continuousOn (fun z hz => hp z hz i)
    exact (hf.eventually (eventually_lt_nhds hδ)).mono fun m hm z hz => hm.trans_le (hδbound z hz)
  have hgap : ∀ᶠ m in atTop, ∀ i j, i ≠ j → ∀ z ∈ K, spectralChartFloor m < |z i-z j| := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · obtain ⟨δ,hδ,hδbound⟩ := hK.exists_forall_le'
        (((continuous_apply i).sub (continuous_apply j)).abs).continuousOn
        (fun z hz => abs_pos.mpr (sub_ne_zero.mpr (fun he => hij (hs z hz he))))
      exact (hf.eventually (eventually_lt_nhds hδ)).mono fun m hm _ z hz => hm.trans_le (hδbound z hz)
  filter_upwards [hsum,hpos,hgap] with m hm hp hg
  intro z hz
  exact ⟨hm z hz,fun i => hp i z hz,fun i j hij => hg i j hij z hz⟩

/-- Each global continuous strict reference satisfies the exact spectral
sum, positivity and gap bounds uniformly through any finite original horizon. -/
theorem matrixUnscaledReferenceRow_eventually_bounded {n : ℕ} (Y : Path (StrictY n)) (T : Time) :
    ∀ᶠ m in atTop, ∀ t ≤ T, matrixUnscaledReferenceRow Y t ∈ matrixSpectralReferenceDomain n m := by
  let K := matrixUnscaledReferenceRow Y '' Icc 0 T
  have hK : IsCompact K := isCompact_Icc.image (matrixUnscaledReferenceRow_continuous Y)
  have hh := matrixSpectralReferenceDomain_eventually_contains_compact K hK
    (by rintro z ⟨t,ht,rfl⟩; exact matrixUnscaledReferenceRow_pos Y t)
    (by rintro z ⟨t,ht,rfl⟩; exact (matrixUnscaledReferenceRow_strictAnti Y t).injective)
  exact hh.mono fun m hm t ht => hm ⟨t,⟨bot_le,ht⟩,rfl⟩

end GLNSpde
