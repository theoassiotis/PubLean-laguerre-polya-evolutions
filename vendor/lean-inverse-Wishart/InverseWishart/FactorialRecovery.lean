module

public import InverseWishart.SpectralRecovery

/-! Pathwise local convergence of the factorial tests in Proposition 4.2. -/

@[expose] public section

open scoped BigOperators Classical Topology
open Filter Function Set

namespace InverseWishart

open Draft

noncomputable def factorialLabelTerm {r : ℕ} (φ : (Fin r → Positive) → ℝ)
    (u : ℕ → ℝ) (e : Fin r ↪ ℕ) : ℝ :=
  if h : ∀ j, 0 < u (e j) then φ (fun j => ⟨u (e j), h j⟩) else 0

private def liftLabels (r k : ℕ) : (Fin r ↪ Fin k) ↪ (Fin r ↪ ℕ) where
  toFun e := e.trans Fin.valEmbedding
  inj' := by
    intro a b h
    apply Function.Embedding.ext
    intro i
    exact Fin.ext (congrArg (fun e : Fin r ↪ ℕ => e i) h)

private noncomputable def boundedLabels (r k : ℕ) : Finset (Fin r ↪ ℕ) :=
  Finset.univ.map (liftLabels r k)

private theorem mem_boundedLabels {r k : ℕ} (e : Fin r ↪ ℕ) :
    e ∈ boundedLabels r k ↔ ∀ j, e j < k := by
  constructor
  · intro h
    obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp h
    exact fun j => (f j).isLt
  · intro h
    let f : Fin r ↪ Fin k := ⟨fun j => ⟨e j, h j⟩,
      fun _ _ hh => e.injective (congrArg Fin.val hh)⟩
    exact Finset.mem_map.mpr ⟨f, Finset.mem_univ _, Function.Embedding.ext fun _ => rfl⟩

private theorem labelTerm_eq_zero_of_lt {r : ℕ} {φ : (Fin r → Positive) → ℝ} {d : ℝ}
    (hφ : ∀ (x : Fin r → Positive) i, (x i).val < d → φ x = 0)
    (u : ℕ → ℝ) (e : Fin r ↪ ℕ) {j : Fin r} (h : u (e j) < d) :
    factorialLabelTerm φ u e = 0 := by
  unfold factorialLabelTerm
  split
  · exact hφ _ j h
  · rfl

private theorem labelTerm_tendsto {r : ℕ} {φ : (Fin r → Positive) → ℝ}
    (hφ : Continuous φ) {d : ℝ} (hd : 0 < d)
    (hcut : ∀ (x : Fin r → Positive) i, (x i).val < d → φ x = 0)
    {u : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    (hrec : ∀ j, Tendsto (fun N => u N j) atTop (𝓝 (a j))) (e : Fin r ↪ ℕ) :
    Tendsto (fun N => factorialLabelTerm φ (u N) e) atTop (𝓝 (factorialLabelTerm φ a e)) := by
  by_cases ha : ∀ j, 0 < a (e j)
  · let y (N : ℕ) (j : Fin r) : Positive := ⟨max (u N (e j)) (a (e j) / 2),
      (half_pos (ha j)).trans_le (le_max_right ..)⟩
    let z (j : Fin r) : Positive := ⟨a (e j), ha j⟩
    have hy : Tendsto y atTop (𝓝 z) := by
      apply tendsto_pi_nhds.mpr
      intro j
      apply tendsto_subtype_rng.mpr
      change Tendsto (fun N => max (u N (e j)) (a (e j) / 2)) atTop (𝓝 (a (e j)))
      have h := (hrec (e j)).max (tendsto_const_nhds (x := a (e j) / 2))
      rwa [max_eq_left (by linarith [ha j] : a (e j) / 2 ≤ a (e j))] at h
    rw [factorialLabelTerm, dite_eq_left ha]
    apply ((hφ.continuousAt (x := z)).tendsto.comp hy).congr'
    have he : ∀ᶠ N in atTop, ∀ j, a (e j) / 2 < u N (e j) := by
      have h := (eventually_all_finite (Set.toFinite (univ : Set (Fin r)))).mpr
        (fun j _ => (tendsto_order.mp (hrec (e j))).1 (a (e j) / 2) (half_lt_self (ha j)))
      simpa only [mem_univ, forall_const] using h
    filter_upwards [he] with N hN
    have hu : ∀ j, 0 < u N (e j) := fun j => (half_pos (ha j)).trans (hN j)
    rw [factorialLabelTerm, dite_eq_left hu]
    change φ (y N) = φ _
    exact congrArg φ (funext fun j => Subtype.ext (max_eq_left (hN j).le))
  · obtain ⟨j, hj⟩ := not_forall.mp ha
    have hd' : a (e j) < d := (le_of_not_gt hj).trans_lt hd
    rw [labelTerm_eq_zero_of_lt hcut a e hd']
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
    filter_upwards [(tendsto_order.mp (hrec (e j))).2 d hd'] with N hN
    exact (labelTerm_eq_zero_of_lt hcut (u N) e hN).symm

private theorem exists_lower_support {r : ℕ} {φ : (Fin r → Positive) → ℝ}
    (hs : HasCompactSupport φ) :
    ∃ d : ℝ, 0 < d ∧ ∀ (x : Fin r → Positive) i, (x i).val < d → φ x = 0 := by
  let S : Set Positive := ⋃ i : Fin r, (fun x : Fin r → Positive => x i) '' tsupport φ
  have hS : IsCompact S := isCompact_iUnion fun i => hs.image (continuous_apply i)
  by_cases hnon : S.Nonempty
  · obtain ⟨x, _, hx⟩ := hS.exists_isMinOn hnon continuous_subtype_val.continuousOn
    refine ⟨x.val, x.property, fun y i hy => ?_⟩
    by_contra hh
    have hyS : y i ∈ S := mem_iUnion.mpr ⟨i, mem_image_of_mem _ (subset_tsupport _ hh)⟩
    exact (not_lt_of_ge (hx hyS)) hy
  · refine ⟨1, zero_lt_one, fun y i _ => ?_⟩
    by_contra hh
    exact hnon ⟨y i, mem_iUnion.mpr ⟨i, mem_image_of_mem _ (subset_tsupport _ hh)⟩⟩

/-- A compact test only uses finitely many label tuples of any admissible spectrum. -/
theorem factorialLabelTerm_finite {r : ℕ} {φ : (Fin r → Positive) → ℝ}
    (hφ : HasCompactSupport φ) (ω : Omega) :
    ∃ L : Finset (Fin r ↪ ℕ), ∀ e ∉ L, factorialLabelTerm φ (alphaPlus ω) e = 0 := by
  obtain ⟨d, hd, hcut⟩ := exists_lower_support hφ
  have hsq : Tendsto (fun i => (alphaPlus ω i)^2) atTop (𝓝 0) :=
    ω.property.2.2.2.2.1.tendsto_atTop_zero
  have ha : Tendsto (alphaPlus ω) atTop (𝓝 0) := by
    have ht := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsq
    rw [Real.sqrt_zero] at ht
    exact ht.congr fun i => Real.sqrt_sq (ω.property.2.2.1 i)
  obtain ⟨k, hk⟩ := ((tendsto_order.mp ha).2 d hd).exists
  refine ⟨boundedLabels r k, fun e he => ?_⟩
  obtain ⟨j, hj⟩ := not_forall.mp (fun h => he ((mem_boundedLabels e).mpr h))
  exact labelTerm_eq_zero_of_lt hcut _ e
    ((ω.property.1 (Nat.le_of_not_gt hj)).trans_lt hk)

private theorem finiteFactorialTest_eq_tsum {r N : ℕ} {φ : (Fin r → Positive) → ℝ}
    {x : Fin N → ℝ} {u : ℕ → ℝ} (hu : ∀ i : Fin N, u i.val = x i)
    (hu₀ : ∀ i, N ≤ i → u i = 0) :
    finiteFactorialTest φ x = ∑' e : Fin r ↪ ℕ, factorialLabelTerm φ u e := by
  rw [tsum_eq_sum (s := boundedLabels r N)]
  · unfold finiteFactorialTest boundedLabels
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro e _
    have he (j) : u ((liftLabels r N e) j) = x (e j) := hu (e j)
    unfold factorialLabelTerm
    simp only [he]
  · intro e he
    obtain ⟨j, hj⟩ := not_forall.mp (fun h => he ((mem_boundedLabels e).mpr h))
    have hn : N ≤ e j := Nat.le_of_not_gt hj
    have hz : ¬∀ i, 0 < u (e i) := fun h => (h j).ne' (hu₀ _ hn)
    rw [factorialLabelTerm, dite_eq_right hz]

/-- On a positive path the exact scaled factorial tests converge to those of the
recovered positive spectrum. Only finitely many labels meet the support. -/
theorem factorialTest_tendsto_of_recovery {A : InfiniteHermitian}
    (hA : A ∈ positiveInfiniteHermitian) {ω : Omega} (hω : Recovers A ω)
    {r : ℕ} {φ : (Fin r → Positive) → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun N => finiteFactorialTest φ (scaledCornerEigenvalues N A))
      atTop (𝓝 (factorialTest φ ω)) := by
  obtain ⟨d, hd, hcut⟩ := exists_lower_support hs
  let a := alphaPlus ω
  let u := fun N => alphaPlusAt N A
  have ha₀ : Tendsto a atTop (𝓝 0) := (summable_alphaPlus_of_positive_recovery hA hω).1.tendsto_atTop_zero
  obtain ⟨k, hk⟩ := ((tendsto_order.mp ha₀).2 d hd).exists
  let L := boundedLabels r k
  have hsum (v : ℕ → ℝ) (hv : Antitone v) (hvk : v k < d) :
      (∑' e : Fin r ↪ ℕ, factorialLabelTerm φ v e) = ∑ e ∈ L, factorialLabelTerm φ v e := by
    apply tsum_eq_sum
    intro e he
    obtain ⟨j, hj⟩ := not_forall.mp (fun h => he ((mem_boundedLabels e).mpr h))
    exact labelTerm_eq_zero_of_lt hcut v e ((hv (Nat.le_of_not_gt hj)).trans_lt hvk)
  have ht : Tendsto (fun N => ∑ e ∈ L, factorialLabelTerm φ (u N) e) atTop
      (𝓝 (∑ e ∈ L, factorialLabelTerm φ a e)) :=
    tendsto_finsetSum _ fun e _ => labelTerm_tendsto hφ hd hcut hω.1 e
  change Tendsto _ _ (𝓝 (∑' e : Fin r ↪ ℕ, factorialLabelTerm φ a e))
  rw [hsum a ω.property.1 hk]
  apply ht.congr'
  filter_upwards [(tendsto_order.mp (hω.1 k)).2 d hk] with N hN
  rw [← hsum (u N) (antitone_alphaPlusAt N A) hN]
  symm
  exact finiteFactorialTest_eq_tsum (alphaPlusAt_eq_scaledCorner_of_positive hA)
    (fun i hi => by
      change alphaPlusAt N A i = 0
      rw [alphaPlusAt, dite_eq_right (not_lt_of_ge hi)])

end InverseWishart
