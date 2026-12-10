module

public import LaguerreEvolution.Internal.JacobiEndpointReflectedTestRate
import Mathlib.Tactic

/-! Deterministic endpoint-cluster classification for ordered cube states.
The dimension transport is explicit, so the result applies to fixed `r+k`
occupation estimates without redefining any stochastic process. -/

public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

lemma monotone_nonnegative_zero_prefix (n : ℕ) (z : Fin n → ℝ)
    (hz : Monotone z) (hn : ∀ i, 0 ≤ z i) :
    ∃ r : ℕ, r ≤ n ∧ (∀ i : Fin n, z i = 0 ↔ i.val < r) ∧
      (∀ i : Fin n, r ≤ i.val → 0 < z i) := by
  classical
  by_cases hp : ∃ i : Fin n, 0 < z i
  · let s := Finset.univ.filter (fun i : Fin n => 0 < z i)
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := hp
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := s.min' hs
    have hi₀ : 0 < z i₀ := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    have hmin (i : Fin n) (hi : 0 < z i) : i₀ ≤ i :=
      Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    refine ⟨i₀.val, i₀.isLt.le, ?_, ?_⟩
    · intro i
      constructor
      · intro hi
        by_contra! hle
        have hpos := hi₀.trans_le (hz (show i₀ ≤ i from hle))
        rw [hi] at hpos
        exact lt_irrefl _ hpos
      · intro hi
        have hnonpos : z i ≤ 0 := by
          by_contra! hpos
          exact (not_le_of_gt (show i < i₀ from hi)) (hmin i hpos)
        exact le_antisymm hnonpos (hn i)
    · intro i hi
      exact hi₀.trans_le (hz (show i₀ ≤ i from hi))
  · refine ⟨n, le_rfl, ?_, ?_⟩
    · intro i
      constructor
      · intro _
        exact i.isLt
      · intro _
        exact le_antisymm (le_of_not_gt (fun hi => hp ⟨i, hi⟩)) (hn i)
    · intro i hi
      exact (not_le_of_gt i.isLt hi).elim

lemma repeated_zero_prefix_size_ge_two (n r : ℕ) (z : Fin n → ℝ)
    (hprefix : ∀ i : Fin n, z i = 0 ↔ i.val < r)
    (hzero : ∃ i j : Fin n, i ≠ j ∧ z i = 0 ∧ z j = 0) : 2 ≤ r := by
  obtain ⟨i, j, hij, hi, hj⟩ := hzero
  have hi' := (hprefix i).mp hi
  have hj' := (hprefix j).mp hj
  have hvals : i.val ≠ j.val := fun h => hij (Fin.ext h)
  omega

lemma monotone_repeated_zero_cluster (n : ℕ) (z : Fin n → ℝ)
    (hz : Monotone z) (hn : ∀ i, 0 ≤ z i)
    (hzero : ∃ i j : Fin n, i ≠ j ∧ z i = 0 ∧ z j = 0) :
    ∃ (r k : ℕ) (h : r + k = n), 2 ≤ r ∧
      (∀ i : Fin r, z (Fin.cast h (Fin.castAdd k i)) = 0) ∧
      (∀ j : Fin k, 0 < z (Fin.cast h (Fin.natAdd r j))) := by
  obtain ⟨r, hrn, hp, hout⟩ := monotone_nonnegative_zero_prefix n z hz hn
  have hr := repeated_zero_prefix_size_ge_two n r z hp hzero
  refine ⟨r, n - r, Nat.add_sub_of_le hrn, hr, ?_, ?_⟩
  · intro i
    apply (hp _).mpr
    simpa only [Fin.val_cast, Fin.val_castAdd] using i.isLt
  · intro j
    apply hout
    simp only [Fin.val_cast, Fin.val_natAdd]
    omega

lemma monotone_repeated_zero_cluster_occupation_event (n : ℕ) (z : Fin n → ℝ)
    (hz : Monotone z) (hn : ∀ i, 0 ≤ z i)
    (hzero : ∃ i j : Fin n, i ≠ j ∧ z i = 0 ∧ z j = 0) :
    ∃ (r k : ℕ) (h : r + k = n), 2 ≤ r ∧
      endpointClusterSum r (fun i => z (Fin.cast h i)) = 0 ∧
        (∀ j : Fin k, 0 < z (Fin.cast h (Fin.natAdd r j))) := by
  obtain ⟨r, k, h, hr, hfirst, hext⟩ := monotone_repeated_zero_cluster n z hz hn hzero
  refine ⟨r, k, h, hr, ?_, hext⟩
  rw [endpointClusterSum_eq_first_cluster]
  unfold jacobiFirstClusterSum
  simp only [hfirst, Finset.sum_const_zero]

lemma monotone_repeated_one_reflected_cluster_occupation_event (n : ℕ) (z : Fin n → ℝ)
    (hz : Monotone z) (hzcube : z ∈ Icc (0 : Fin n → ℝ) 1)
    (hone : ∃ i j : Fin n, i ≠ j ∧ z i = 1 ∧ z j = 1) :
    ∃ (r k : ℕ) (h : r + k = n), 2 ≤ r ∧
      endpointClusterSum r (fun i => 1 - z (Fin.cast h i).rev) = 0 ∧
        (∀ j : Fin k, 0 < 1 - z (Fin.cast h (Fin.natAdd r j)).rev) := by
  have hmono : Monotone (jacobiEndpointReflection n z) := by
    intro i j hij
    have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    have hh := hz hrev
    change 1 - z i.rev ≤ 1 - z j.rev
    linarith only [hh]
  have hcube := jacobiEndpointReflection_cube n z hzcube
  have hzero : ∃ i j : Fin n, i ≠ j ∧ jacobiEndpointReflection n z i = 0 ∧ jacobiEndpointReflection n z j = 0 := by
    obtain ⟨i, j, hij, hi, hj⟩ := hone
    refine ⟨i.rev, j.rev, (fun he => hij (Fin.rev_injective he)), ?_, ?_⟩
    · simp only [jacobiEndpointReflection, Fin.rev_rev, hi, sub_self]
    · simp only [jacobiEndpointReflection, Fin.rev_rev, hj, sub_self]
  exact monotone_repeated_zero_cluster_occupation_event n (jacobiEndpointReflection n z) hmono hcube.1 hzero

lemma monotone_repeated_one_complement_rev_occupation_event (n : ℕ) (z : Fin n → ℝ)
    (hz : Monotone z) (hzcube : z ∈ Icc (0 : Fin n → ℝ) 1)
    (hone : ∃ i j : Fin n, i ≠ j ∧ z i = 1 ∧ z j = 1) :
    ∃ (r k : ℕ) (h : r + k = n), 2 ≤ r ∧
      endpointClusterSum r (jacobiCubeComplement (r + k) (fun i => z (Fin.cast h i)) ∘ Fin.revPerm) = 0 ∧
        (∀ j : Fin k,
          0 < (jacobiCubeComplement (r + k) (fun i => z (Fin.cast h i)) ∘ Fin.revPerm) (Fin.natAdd r j)) := by
  obtain ⟨r, k, h, hr, hS, hext⟩ := monotone_repeated_one_reflected_cluster_occupation_event n z hz hzcube hone
  have hf : (jacobiCubeComplement (r + k) (fun i => z (Fin.cast h i)) ∘ Fin.revPerm) =
      fun i => 1 - z (Fin.cast h i).rev := by
    funext i
    change 1 - z (Fin.cast h i.rev) = 1 - z (Fin.cast h i).rev
    rw [Fin.cast_rev]
  exact ⟨r, k, h, hr, by rw [hf]; exact hS, by rw [hf]; exact hext⟩

lemma monotone_noninjective_cube_collision_cases (n : ℕ) (z : Fin n → ℝ)
    (_hz : Monotone z) (hzcube : z ∈ Icc (0 : Fin n → ℝ) 1) (hnot : ¬ Function.Injective z) :
    (∃ i j : Fin n, i ≠ j ∧ z i = 0 ∧ z j = 0) ∨
      (∃ i j : Fin n, i ≠ j ∧ z i = 1 ∧ z j = 1) ∨
        (∃ i j : Fin n, i < j ∧ z i = z j ∧ 0 < z i ∧ z i < 1) := by
  classical
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hnot
  by_cases h0 : z i = 0
  · exact Or.inl ⟨i, j, hne, h0, heq.symm.trans h0⟩
  · by_cases h1 : z i = 1
    · exact Or.inr (Or.inl ⟨i, j, hne, h1, heq.symm.trans h1⟩)
    · have hi0 : 0 < z i := lt_of_le_of_ne (hzcube.1 i) (Ne.symm h0)
      have hi1 : z i < 1 := lt_of_le_of_ne (hzcube.2 i) h1
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact Or.inr (Or.inr ⟨i, j, hij, heq, hi0, hi1⟩)
      · exact Or.inr (Or.inr ⟨j, i, hji, heq.symm, by simpa only [← heq] using hi0, by simpa only [← heq] using hi1⟩)

lemma ordered_cube_injective_of_cluster_and_interior_exclusion (n : ℕ) (z : Fin n → ℝ)
    (hz : Monotone z) (hzcube : z ∈ Icc (0 : Fin n → ℝ) 1)
    (hzero : ∀ (r k : ℕ) (h : r + k = n), 2 ≤ r →
      ¬ (endpointClusterSum r (fun i => z (Fin.cast h i)) = 0 ∧
        ∀ j : Fin k, 0 < z (Fin.cast h (Fin.natAdd r j))))
    (hone : ∀ (r k : ℕ) (h : r + k = n), 2 ≤ r →
      ¬ (endpointClusterSum r (jacobiCubeComplement (r + k) (fun i => z (Fin.cast h i)) ∘ Fin.revPerm) = 0 ∧
        ∀ j : Fin k,
          0 < (jacobiCubeComplement (r + k) (fun i => z (Fin.cast h i)) ∘ Fin.revPerm) (Fin.natAdd r j)))
    (hinterior : ∀ i j : Fin n, i < j → 0 < z i → z i < 1 → z i ≠ z j) :
    Function.Injective z := by
  by_contra hnot
  rcases monotone_noninjective_cube_collision_cases n z hz hzcube hnot with h0 | h1 | hi
  · obtain ⟨r, k, h, hr, hS, hext⟩ := monotone_repeated_zero_cluster_occupation_event n z hz hzcube.1 h0
    exact hzero r k h hr ⟨hS, hext⟩
  · obtain ⟨r, k, h, hr, hS, hext⟩ := monotone_repeated_one_complement_rev_occupation_event n z hz hzcube h1
    exact hone r k h hr ⟨hS, hext⟩
  · obtain ⟨i, j, hij, heq, hi0, hi1⟩ := hi
    exact hinterior i j hij hi0 hi1 heq

end LaguerreGeneral.Internal
