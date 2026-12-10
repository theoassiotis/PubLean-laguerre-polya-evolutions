module

public import LaguerreEvolution.Internal.EndpointOccupationTestBounds
import Mathlib.Tactic

/-! Symmetric globally C² endpoint occupation tests, obtained by summing
nonnegative cluster tests over all coordinate permutations. -/

@[expose] public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def endpointOccupationExternal (r k : ℕ) (δ : ℝ)
    (z : Fin (r + k) → ℝ) : ℝ :=
  ∏ j : Fin k, endpointOccupationPhi δ (z (Fin.natAdd r j))

noncomputable def endpointOccupationExternalErase (r k : ℕ) (δ : ℝ)
    (j : Fin k) (z : Fin (r + k) → ℝ) : ℝ :=
  ∏ l ∈ Finset.univ.erase j, endpointOccupationPhi δ (z (Fin.natAdd r l))

noncomputable def endpointOccupationProductTest (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r + k) → ℝ) : ℝ :=
  endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternal r k δ z

noncomputable def endpointSymmetricOccupationTest (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r + k) → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (r + k)), endpointOccupationProductTest r k ε δ (z ∘ σ)

lemma endpointOccupationExternal_contDiff (r k : ℕ) (δ : ℝ) :
    ContDiff ℝ 2 (endpointOccupationExternal r k δ) := by
  unfold endpointOccupationExternal
  exact contDiff_prod (fun j _ => (endpointOccupationPhi_contDiff δ).comp
    (contDiff_apply ℝ (fun _ : Fin (r + k) => ℝ) (Fin.natAdd r j)))

lemma endpointOccupationExternalErase_contDiff (r k : ℕ) (δ : ℝ) (j : Fin k) :
    ContDiff ℝ 2 (endpointOccupationExternalErase r k δ j) := by
  unfold endpointOccupationExternalErase
  exact contDiff_prod (fun l _ => (endpointOccupationPhi_contDiff δ).comp
    (contDiff_apply ℝ (fun _ : Fin (r + k) => ℝ) (Fin.natAdd r l)))

lemma endpointOccupationProductTest_contDiff (r k : ℕ) (ε δ : ℝ) :
    ContDiff ℝ 2 (endpointOccupationProductTest r k ε δ) :=
  ((endpointOccupationProfile_contDiff ε δ).comp (endpointClusterSum_contDiff (r + k) r)).mul
    (endpointOccupationExternal_contDiff r k δ)

lemma endpointSymmetricOccupationTest_contDiff (r k : ℕ) (ε δ : ℝ) :
    ContDiff ℝ 2 (endpointSymmetricOccupationTest r k ε δ) := by
  unfold endpointSymmetricOccupationTest
  exact ContDiff.sum (fun σ _ => (endpointOccupationProductTest_contDiff r k ε δ).comp
    (contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ : Fin (r + k) => ℝ) (σ i))))

lemma endpointSymmetricOccupationTest_perm (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r + k) → ℝ) (τ : Equiv.Perm (Fin (r + k))) :
    endpointSymmetricOccupationTest r k ε δ (z ∘ τ) =
      endpointSymmetricOccupationTest r k ε δ z := by
  unfold endpointSymmetricOccupationTest
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => by rfl)

lemma endpointOccupationExternal_bounds (r k : ℕ) (δ : ℝ) (z : Fin (r + k) → ℝ) :
    0 ≤ endpointOccupationExternal r k δ z ∧ endpointOccupationExternal r k δ z ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun j _ => (endpointOccupationPhi_bounds δ _).1)
  · exact Finset.prod_le_one₀ (fun j _ => (endpointOccupationPhi_bounds δ _).1)
      (fun j _ => (endpointOccupationPhi_bounds δ _).2)

lemma endpointOccupationProductTest_bounds (r k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ) (z : Fin (r + k) → ℝ) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ endpointOccupationProductTest r k ε δ z ∧ endpointOccupationProductTest r k ε δ z ≤ ε := by
  obtain ⟨hψ0, hψε⟩ := endpointOccupationPsi_bounds ε hε _ (endpointClusterSum_nonneg r z hz)
  obtain ⟨hχ0, hχ1⟩ := endpointOccupationChi_bounds δ (endpointClusterSum r z)
  obtain ⟨hE0, hE1⟩ := endpointOccupationExternal_bounds r k δ z
  constructor
  · exact mul_nonneg (mul_nonneg hψ0 hχ0) hE0
  · exact (mul_le_of_le_one_right (mul_nonneg hψ0 hχ0) hE1).trans
      ((mul_le_of_le_one_right hψ0 hχ1).trans hψε)

lemma endpointSymmetricOccupationTest_bounds (r k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ) (z : Fin (r + k) → ℝ) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ endpointSymmetricOccupationTest r k ε δ z ∧
      endpointSymmetricOccupationTest r k ε δ z ≤
        (Fintype.card (Equiv.Perm (Fin (r + k))) : ℝ) * ε := by
  constructor
  · exact Finset.sum_nonneg (fun σ _ =>
      (endpointOccupationProductTest_bounds r k ε hε δ (z ∘ σ) (fun i => hz (σ i))).1)
  · simpa only [endpointSymmetricOccupationTest, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin (r + k))))) (fun σ _ =>
        (endpointOccupationProductTest_bounds r k ε hε δ (z ∘ σ) (fun i => hz (σ i))).2)

lemma endpointOccupationProductTest_region (r k : ℕ) (ε δ : ℝ) (hδ : 0 < δ)
    (z : Fin (r + k) → ℝ) (h : endpointOccupationProductTest r k ε δ z ≠ 0) :
    endpointClusterSum r z < δ / 2 ∧ ∀ j : Fin k, δ < z (Fin.natAdd r j) := by
  constructor
  · by_contra! hn
    apply h
    simp only [endpointOccupationProductTest, endpointOccupationProfile,
      endpointOccupationChi_zero δ hδ _ hn, mul_zero, zero_mul]
  · intro j
    by_contra! hn
    apply h
    unfold endpointOccupationProductTest endpointOccupationExternal
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (endpointOccupationPhi_zero δ hδ _ hn), mul_zero]

lemma endpointOccupationExternal_eq_factor (r k : ℕ) (δ : ℝ) (j : Fin k)
    (z : Fin (r + k) → ℝ) :
    endpointOccupationExternal r k δ z = endpointOccupationPhi δ (z (Fin.natAdd r j)) *
      endpointOccupationExternalErase r k δ j z := by
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

/-- Coordinate-line derivatives coincide with actual Fréchet coordinate derivatives. -/
lemma endpoint_vectorPartial_line (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (z : Fin n → ℝ) (i : Fin n) (hf : DifferentiableAt ℝ f z) :
    vectorPartial f i z = deriv (fun t : ℝ => f (Function.update z i t)) (z i) :=
  (partialExpr_eq_fderiv_single n f z hf i).symm

lemma endpoint_vectorSecondPartial_line (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (z : Fin n → ℝ) (i : Fin n) :
    vectorSecondPartial f i i z =
      iteratedDeriv 2 (fun t : ℝ => f (Function.update z i t)) (z i) := by
  have hline (t : ℝ) : deriv (fun u : ℝ => f (Function.update z i u)) t =
      vectorPartial f i (Function.update z i t) := by
    simpa only [Function.update_idem, Function.update_self] using
      (endpoint_vectorPartial_line n f (Function.update z i t) i
        ((hf.differentiable (by norm_num)).differentiableAt)).symm
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [funext hline, vectorSecondPartial_eq_iterated n f hf]
  have hd : ContDiff ℝ 1 (vectorPartial f i) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact endpoint_vectorPartial_line n (vectorPartial f i) z i
    ((hd.differentiable (by norm_num)).differentiableAt)

lemma endpointClusterSum_update (n r : ℕ) (z : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    endpointClusterSum r (Function.update z i t) =
      if i.val < r then endpointClusterSum r z - z i + t else endpointClusterSum r z := by
  classical
  by_cases hi : i.val < r
  · rw [ite_eq_left hi]
    have hm : i ∈ Finset.univ.filter (fun j : Fin n => j.val < r) := by simp [hi]
    unfold endpointClusterSum
    rw [Finset.sum_update_of_mem hm]
    have hh := Finset.sum_update_of_mem hm z (z i)
    rw [Function.update_eq_self] at hh
    linarith only [hh]
  · rw [ite_eq_right hi]
    exact Finset.sum_update_of_notMem (by simp [hi]) z t

lemma endpointOccupationExternal_update_cluster (r k : ℕ) (δ : ℝ)
    (z : Fin (r + k) → ℝ) (i : Fin r) (t : ℝ) :
    endpointOccupationExternal r k δ (Function.update z (Fin.castAdd k i) t) =
      endpointOccupationExternal r k δ z := by
  apply Finset.prod_congr rfl
  intro j _
  have hn : Fin.natAdd r j ≠ Fin.castAdd k i := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  rw [Function.update_of_ne hn]

lemma endpointOccupationExternalErase_update_external (r k : ℕ) (δ : ℝ)
    (z : Fin (r + k) → ℝ) (j : Fin k) (t : ℝ) :
    endpointOccupationExternalErase r k δ j (Function.update z (Fin.natAdd r j) t) =
      endpointOccupationExternalErase r k δ j z := by
  apply Finset.prod_congr rfl
  intro l hl
  have hn : Fin.natAdd r l ≠ Fin.natAdd r j :=
    (Fin.natAdd_inj r).not.mpr (Finset.mem_erase.mp hl).1
  rw [Function.update_of_ne hn]

lemma endpointOccupationProductTest_update_cluster (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r + k) → ℝ) (i : Fin r) (t : ℝ) :
    endpointOccupationProductTest r k ε δ (Function.update z (Fin.castAdd k i) t) =
      endpointOccupationProfile ε δ (endpointClusterSum r z - z (Fin.castAdd k i) + t) *
        endpointOccupationExternal r k δ z := by
  unfold endpointOccupationProductTest
  rw [endpointClusterSum_update, endpointOccupationExternal_update_cluster]
  simp only [Fin.val_castAdd, i.isLt, ite_true]

lemma endpointOccupationProductTest_update_external (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r + k) → ℝ) (j : Fin k) (t : ℝ) :
    endpointOccupationProductTest r k ε δ (Function.update z (Fin.natAdd r j) t) =
      endpointOccupationPhi δ t *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) *
          endpointOccupationExternalErase r k δ j z) := by
  unfold endpointOccupationProductTest
  rw [endpointClusterSum_update, endpointOccupationExternal_eq_factor r k δ j,
    Function.update_self, endpointOccupationExternalErase_update_external]
  have hn : ¬(Fin.natAdd r j).val < r := by simp only [Fin.val_natAdd]; omega
  rw [ite_eq_right hn]
  ring

lemma endpoint_scalar_translate_jets (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (s a C : ℝ) :
    deriv (fun t : ℝ => g (s - a + t) * C) a = deriv g s * C ∧
      iteratedDeriv 2 (fun t : ℝ => g (s - a + t) * C) a = iteratedDeriv 2 g s * C := by
  have hi (t : ℝ) : HasDerivAt (fun u : ℝ => s - a + u) 1 t := by
    simpa only [Pi.add_def, id_eq, zero_add] using (hasDerivAt_const t (s - a)).add (hasDerivAt_id t)
  have hd (t : ℝ) :=
    ((((hg.differentiable (by norm_num)) (s - a + t)).hasDerivAt).comp t (hi t)).mul_const C
  have hde : deriv (fun t : ℝ => g (s - a + t) * C) =
      fun t => deriv g (s - a + t) * C := by
    funext t
    simpa only [Function.comp_def, mul_one] using (hd t).deriv
  constructor
  · simpa only [Function.comp_def, sub_add_cancel, mul_one] using (hd a).deriv
  · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hde]
    have hg' : HasDerivAt (deriv g) (iteratedDeriv 2 g s) s := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact (hg.differentiable_deriv_two s).hasDerivAt
    have hh : HasDerivAt (deriv g) (iteratedDeriv 2 g s) (s - a + a) := by
      simpa only [sub_add_cancel] using hg'
    simpa only [Function.comp_def, mul_one] using ((hh.comp a (hi a)).mul_const C).deriv

lemma endpointOccupationProductTest_cluster_jets (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r + k) → ℝ) (i : Fin r) :
    vectorPartial (endpointOccupationProductTest r k ε δ) (Fin.castAdd k i) z =
      deriv (endpointOccupationProfile ε δ) (endpointClusterSum r z) *
        endpointOccupationExternal r k δ z ∧
    vectorSecondPartial (endpointOccupationProductTest r k ε δ) (Fin.castAdd k i) (Fin.castAdd k i) z =
      iteratedDeriv 2 (endpointOccupationProfile ε δ) (endpointClusterSum r z) *
        endpointOccupationExternal r k δ z := by
  have hf := endpointOccupationProductTest_contDiff r k ε δ
  rw [endpoint_vectorPartial_line _ _ z _ ((hf.differentiable (by norm_num)).differentiableAt),
    endpoint_vectorSecondPartial_line _ _ hf]
  simp_rw [endpointOccupationProductTest_update_cluster]
  exact endpoint_scalar_translate_jets _ (endpointOccupationProfile_contDiff ε δ) _ _ _

lemma endpointOccupationProductTest_external_jets (r k : ℕ) (ε δ : ℝ)
    (z : Fin (r + k) → ℝ) (j : Fin k) :
    vectorPartial (endpointOccupationProductTest r k ε δ) (Fin.natAdd r j) z =
      deriv (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) *
          endpointOccupationExternalErase r k δ j z) ∧
    vectorSecondPartial (endpointOccupationProductTest r k ε δ) (Fin.natAdd r j) (Fin.natAdd r j) z =
      iteratedDeriv 2 (endpointOccupationPhi δ) (z (Fin.natAdd r j)) *
        (endpointOccupationProfile ε δ (endpointClusterSum r z) *
          endpointOccupationExternalErase r k δ j z) := by
  have hf := endpointOccupationProductTest_contDiff r k ε δ
  rw [endpoint_vectorPartial_line _ _ z _ ((hf.differentiable (by norm_num)).differentiableAt),
    endpoint_vectorSecondPartial_line _ _ hf]
  simp_rw [endpointOccupationProductTest_update_external]
  simpa only [sub_self, zero_add] using
    endpoint_scalar_translate_jets (endpointOccupationPhi δ) (endpointOccupationPhi_contDiff δ)
      (z (Fin.natAdd r j)) (z (Fin.natAdd r j))
      (endpointOccupationProfile ε δ (endpointClusterSum r z) * endpointOccupationExternalErase r k δ j z)

end LaguerreGeneral.Internal
