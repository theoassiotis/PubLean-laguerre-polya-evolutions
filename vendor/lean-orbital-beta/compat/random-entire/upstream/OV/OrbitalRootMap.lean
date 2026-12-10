module

public import OV.OrbitalRoots
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section

open Filter Finset Polynomial Set
open scoped Topology

namespace OV.Orbital

/-- The roots multiset of a displayed real-root tuple includes every occurrence. -/
theorem rootPolynomial_roots {N : ℕ} (x : Tuple N) :
    (rootPolynomial x).roots = (Finset.univ : Finset (Fin N)).val.map x.x := by
  let s := (Finset.univ : Finset (Fin N)).val.map x.x
  have hp : (s.map (fun r => X - C r)).prod = rootPolynomial x := by
    simp only [s, Multiset.map_map, Function.comp_def, rootPolynomial]
    rfl
  rw [← hp]
  exact roots_multiset_prod_X_sub_C s

/-- A monic polynomial determines its decreasing root tuple uniquely, including multiplicities. -/
theorem rootPolynomial_injective (N : ℕ) : Function.Injective (@rootPolynomial N) := by
  intro x y he
  have hm := congrArg Polynomial.roots he
  rw [rootPolynomial_roots, rootPolynomial_roots, Fin.univ_val_map, Fin.univ_val_map] at hm
  have hp := Multiset.coe_eq_coe.mp hm
  have hl : List.ofFn x.x = List.ofFn y.x :=
    hp.eq_of_pairwise' (List.sortedGE_ofFn_iff.mpr x.ordered).pairwise
      (List.sortedGE_ofFn_iff.mpr y.ordered).pairwise
  exact Tuple.ext (List.ofFn_injective hl)

/-- The closed simplex of nonnegative normalised weights for a top row of size N+1. -/
abbrev Weights (N : ℕ) :=
  {d : Fin (N + 1) → ℝ // (∀ j, 0 ≤ d j) ∧ ∑ j, d j = 1}

/-- Canonical decreasing real-root tuple for the Dixon–Anderson polynomial. -/
noncomputable def interlacingRoots {N : ℕ} (y : Tuple (N + 1)) (d : Weights N) : Tuple N :=
  Classical.choose (exists_interlacing_roots y d.val d.property.1 d.property.2)

theorem interlacingRoots_spec {N : ℕ} (y : Tuple (N + 1)) (d : Weights N) :
    Interlaces (interlacingRoots y d) y ∧
      weightedDeletePolynomial y d.val = rootPolynomial (interlacingRoots y d) :=
  Classical.choose_spec (exists_interlacing_roots y d.val d.property.1 d.property.2)

/-- Existence and uniqueness for the entire closed simplex and weak Weyl chamber. -/
theorem existsUnique_interlacing_roots {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : ∑ i, d i = 1) :
    ∃! x : Tuple N, Interlaces x y ∧ weightedDeletePolynomial y d = rootPolynomial x := by
  obtain ⟨x, hx⟩ := exists_interlacing_roots y d hd hs
  exact ⟨x, hx, fun z hz => (rootPolynomial_injective N) (hz.2.symm.trans hx.2)⟩

/-- Explicit real-rootedness: the polynomial splits completely over the reals. -/
theorem weightedDeletePolynomial_splits {N : ℕ} (y : Tuple (N + 1))
    (d : Fin (N + 1) → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : ∑ i, d i = 1) :
    (weightedDeletePolynomial y d).Splits := by
  obtain ⟨x, _, he⟩ := exists_interlacing_roots y d hd hs
  rw [he, Polynomial.splits_iff_card_roots, rootPolynomial_roots, rootPolynomial_natDegree]
  simp

/-- The full roots multiset, rather than only its underlying set. -/
theorem interlacingRoots_roots {N : ℕ} (y : Tuple (N + 1)) (d : Weights N) :
    (weightedDeletePolynomial y d.val).roots =
      (Finset.univ : Finset (Fin N)).val.map (interlacingRoots y d).x := by
  rw [(interlacingRoots_spec y d).2, rootPolynomial_roots]

/-- Compactness of interlacing roots for convergent top rows. -/
theorem subsequence_root_representation {N : ℕ} {yn : ℕ → Tuple (N + 1)}
    {dn : ℕ → Fin (N + 1) → ℝ} {xn : ℕ → Tuple N} {y : Tuple (N + 1)} {d : Fin (N + 1) → ℝ}
    (hy : Tendsto yn atTop (𝓝 y)) (hd : Tendsto dn atTop (𝓝 d))
    (hr : ∀ n, Interlaces (xn n) (yn n) ∧ weightedDeletePolynomial (yn n) (dn n) = rootPolynomial (xn n)) :
    ∃ (x : Tuple N) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (xn ∘ φ) atTop (𝓝 x) ∧
      Interlaces x y ∧ weightedDeletePolynomial y d = rootPolynomial x := by
  let L := y.x (Fin.last N) - 1
  let U := y.x 0 + 1
  have hL : ∀ᶠ n in atTop, L ≤ (yn n).x (Fin.last N) :=
    ((Tuple.continuous_entry (Fin.last N)).continuousAt.tendsto.comp hy).eventually_const_le (by dsimp [L]; linarith)
  have hU : ∀ᶠ n in atTop, (yn n).x 0 ≤ U :=
    ((Tuple.continuous_entry 0).continuousAt.tendsto.comp hy).eventually_le_const (by dsimp [U]; linarith)
  have hbox : ∀ᶠ n in atTop, xn n ∈ {x : Tuple N | ∀ i, x.x i ∈ Icc L U} := by
    filter_upwards [hL, hU] with n hnL hnU i
    exact ⟨hnL.trans (((yn n).ordered (Fin.le_last i.succ)).trans ((hr n).1 i).2),
      ((hr n).1 i).1.trans (((yn n).ordered (Fin.zero_le i.castSucc)).trans hnU)⟩
  obtain ⟨x, _, φ, hφ, hx⟩ := (isCompact_tupleBox N L U).tendsto_subseq' hbox.frequently
  have hrep := limit_root_representation (hy.comp hφ.tendsto_atTop) (hd.comp hφ.tendsto_atTop)
    hx (fun n => hr (φ n))
  exact ⟨x, φ, hφ, hx, hrep⟩

/-- Joint continuity of the ordered root map, including collisions and zero weights. -/
theorem continuous_interlacingRoots (N : ℕ) :
    Continuous (fun p : Tuple (N + 1) × Weights N => interlacingRoots p.1 p.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro ps p hp
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  have hy := hp.fst_nhds.comp hns
  have hd := continuous_subtype_val.continuousAt.tendsto.comp (hp.snd_nhds.comp hns)
  obtain ⟨x, φ, hφ, hx, hrep⟩ := subsequence_root_representation hy hd
    (fun n => interlacingRoots_spec (ps (ns n)).1 (ps (ns n)).2)
  have he : x = interlacingRoots p.1 p.2 := (rootPolynomial_injective N)
    (hrep.2.symm.trans (interlacingRoots_spec p.1 p.2).2)
  exact ⟨φ, by simpa only [he, Function.comp_def] using hx⟩

theorem measurable_interlacingRoots (N : ℕ) :
    Measurable (fun p : Tuple (N + 1) × Weights N => interlacingRoots p.1 p.2) :=
  (continuous_interlacingRoots N).measurable

end OV.Orbital
