module

public import LaguerrePolyaEvolutions.ReciprocalItoAlgebra
public import LaguerrePolyaEvolutions.PositiveDualGenerator
public import LaguerrePolyaEvolutions.SignedDual
public import LaguerrePolyaEvolutions.SignedCharacteristic
public import LaguerrePolyaEvolutions.StateCompactness

/-! The finite product rule and pairwise interactions in Proposition 3.3,
including the coefficient identities used in (46)–(47). -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ProbabilityTheory Topology

namespace LaguerrePolyaEvolutions

open GLNSpde GLNSpde.Draft

/-- The first coordinate derivative of the separated product at `v`. -/
noncomputable def productFirst {n : ℕ} (h : ℝ → ℂ) (v : Fin n → ℝ) (i : Fin n) : ℂ :=
  deriv h (v i) * ∏ k ∈ Finset.univ.erase i, h (v k)

/-- The diagonal second derivative of the separated product at `v`. -/
noncomputable def productSecond {n : ℕ} (h : ℝ → ℂ) (v : Fin n → ℝ) (i : Fin n) : ℂ :=
  deriv (deriv h) (v i) * ∏ k ∈ Finset.univ.erase i, h (v k)

private theorem product_update {n : ℕ} (h : ℝ → ℂ) (v : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    (∏ k, h (Function.update v i x k)) = h x * ∏ k ∈ Finset.univ.erase i, h (v k) := by
  conv_lhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem deriv_product_update {n : ℕ} (h : ℝ → ℂ) (v : Fin n → ℝ) (i : Fin n) :
    deriv (fun x => ∏ k, h (Function.update v i x k)) (v i) = productFirst h v i := by
  simp_rw [product_update]
  exact deriv_mul_const_field _

theorem deriv₂_product_update {n : ℕ} (h : ℝ → ℂ) (v : Fin n → ℝ) (i : Fin n) :
    deriv (deriv (fun x => ∏ k, h (Function.update v i x k))) (v i) = productSecond h v i := by
  simp_rw [product_update, deriv_mul_const_field']
  rfl

theorem productFirst_sub {n : ℕ} (h : ℝ → ℂ) (v : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    productFirst h v i - productFirst h v j =
      (deriv h (v i) * h (v j) - h (v i) * deriv h (v j)) *
        ∏ k ∈ (Finset.univ.erase i).erase j, h (v k) := by
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hcomm : ((Finset.univ : Finset (Fin n)).erase j).erase i = (Finset.univ.erase i).erase j := by
    ext k
    simp [and_comm]
  unfold productFirst
  rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hi, hcomm]
  ring

/-- Upper-triangular covariance pairs `i < j`. -/
def increasingPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

/-- The interaction of a pair of distinct real arguments, analytically continued in the
scalar derivative factor. At equal arguments this algebraic expression is defined as zero. -/
noncomputable def interactionWeight {n : ℕ} (c : ℂ) (v : Fin n → ℝ) (i j : Fin n) : ℂ :=
  c * ((v i * v j / (v i - v j) : ℝ) : ℂ)

private theorem interactionWeight_swap {n : ℕ} (c : ℂ) (v : Fin n → ℝ) (i j : Fin n) :
    interactionWeight c v j i = -interactionWeight c v i j := by
  unfold interactionWeight
  rw [mul_comm (v j), ← neg_sub (v i), div_neg, Complex.ofReal_neg, mul_neg]

private theorem sum_erase_interaction {n : ℕ} (c : ℂ) (v : Fin n → ℝ) (d : Fin n → ℂ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, interactionWeight c v i j * d i) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, interactionWeight c v p.1 p.2 * d p.1 := by
  classical
  let T : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  have hT : T = Finset.univ.filter (fun p => p.1 ≠ p.2) := by ext; simp [T]
  rw [show (Finset.univ : Finset (Fin n)).offDiag = T from rfl, hT, Finset.sum_filter,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (Finset.univ : Finset (Fin n)).erase i = Finset.univ.filter (fun j => j ≠ i) by
    ext j; simp, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

/-- Pair the ordered interactions into the exact covariance terms of (32) and (36). -/
theorem sum_increasingPairs_interaction {n : ℕ} (c : ℂ) (v : Fin n → ℝ) (d : Fin n → ℂ) :
    (∑ p ∈ increasingPairs n, interactionWeight c v p.1 p.2 * (d p.1 - d p.2)) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, interactionWeight c v i j * d i := by
  classical
  let T : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  let U := increasingPairs n
  let L : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  let f (p : Fin n × Fin n) := interactionWeight c v p.1 p.2 * d p.1
  have h₁ : T.filter (fun p => p.1 < p.2) = U := by
    ext p
    simp only [T, U, increasingPairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
      true_and]
    exact ⟨And.right, fun h => ⟨ne_of_lt h, h⟩⟩
  have h₂ : T.filter (fun p => ¬p.1 < p.2) = L := by
    ext p
    simp only [T, L, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h.2) h.1.symm, fun h => ⟨ne_of_gt h, not_lt_of_gt h⟩⟩
  have hsplit : ∑ p ∈ T, f p = (∑ p ∈ U, f p) + (∑ p ∈ L, f p) := by
    rw [← h₁, ← h₂, Finset.sum_filter_add_sum_filter_not]
  have hswap : (∑ p ∈ U, f p.swap) = ∑ p ∈ L, f p := by
    apply Finset.sum_nbij' Prod.swap Prod.swap <;> simp [U, L, increasingPairs]
  rw [sum_erase_interaction, hsplit, ← hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  dsimp [f]
  rw [interactionWeight_swap c v p.1 p.2]
  ring

/-- The pair contribution obtained by applying the product rule to (45). -/
noncomputable def productCovariation {n : ℕ} (c : ℂ) (h : ℝ → ℂ)
    (v : Fin n → ℝ) : ℂ :=
  ∑ p ∈ increasingPairs n, interactionWeight c v p.1 p.2 *
    (deriv h (v p.1) * h (v p.2) - h (v p.1) * deriv h (v p.2)) *
      ∏ k ∈ (Finset.univ.erase p.1).erase p.2, h (v k)

theorem productCovariation_eq_interactions {n : ℕ} (c : ℂ) (h : ℝ → ℂ) (v : Fin n → ℝ) :
    productCovariation c h v = ∑ i, ∑ j ∈ Finset.univ.erase i,
      interactionWeight c v i j * productFirst h v i := by
  rw [← sum_increasingPairs_interaction]
  unfold productCovariation
  apply Finset.sum_congr rfl
  intro p hp
  rw [productFirst_sub h v (ne_of_lt ((Finset.mem_filter.mp hp).2)), mul_assoc]

/-- Combining the one-coordinate Itô terms and pairwise covariations gives the complete
finite-generator action on a separated product, with the additive potential. -/
theorem product_drift_eq_generator {n : ℕ} (c : ℂ) (h : ℝ → ℂ) (v : Fin n → ℝ)
    (d b V : Fin n → ℂ) :
    (∑ i, (d i * deriv (deriv h) (v i) + b i * deriv h (v i) + V i * h (v i)) *
      ∏ k ∈ Finset.univ.erase i, h (v k)) + productCovariation c h v =
    (∑ i, (d i * productSecond h v i +
      (b i + ∑ j ∈ Finset.univ.erase i, interactionWeight c v i j) * productFirst h v i)) +
      (∑ i, V i) * ∏ i, h (v i) := by
  rw [productCovariation_eq_interactions, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hp := Finset.mul_prod_erase Finset.univ (fun k => h (v k)) (Finset.mem_univ i)
  rw [← hp, ← Finset.sum_mul]
  unfold productFirst productSecond
  ring

/-- The signed coefficients of the generator and the two terms of the potential in (46). -/
theorem signed_product_drift_eq_generator {n : ℕ} (a b : ℝ) (g : E) (u : Fin n → ℝ) :
    (∑ i, ((u i : ℂ) ^ 2 * deriv (deriv (signedProbe g)) (u i) +
      (-2 : ℂ) * (a : ℂ) * (u i : ℂ) * deriv (signedProbe g) (u i) +
      (2 * Complex.I * (b : ℂ) * (u i : ℂ) - (u i : ℂ) ^ 2) * signedProbe g (u i)) *
      ∏ k ∈ Finset.univ.erase i, signedProbe g (u k)) + productCovariation 2 (signedProbe g) u =
    signedDualGenerator a u (productFirst (signedProbe g) u) (productSecond (signedProbe g) u) +
      signedDualPotential b u * signedProductProbe g u := by
  let h := signedProbe g
  let V (i : Fin n) : ℂ := 2 * Complex.I * (b : ℂ) * (u i : ℂ) - (u i : ℂ) ^ 2
  have hV : (∑ i, V i) = signedDualPotential b u := by
    rw [signedDualPotential_eq_sum]
  have hb (i : Fin n) : (-2 : ℂ) * (a : ℂ) * (u i : ℂ) +
      ∑ j ∈ Finset.univ.erase i, interactionWeight 2 u i j = (signedDualDrift a u i : ℂ) := by
    unfold signedDualDrift interactionWeight
    push_cast
    rw [Finset.mul_sum]
  have he := product_drift_eq_generator 2 h u (fun i => (u i : ℂ) ^ 2)
    (fun i => (-2 : ℂ) * (a : ℂ) * (u i : ℂ)) V
  simp_rw [hV, hb] at he
  simp only [signedDualGenerator, signedProductProbe, Complex.ofReal_pow]
  exact he

/-- The positive coefficients in (46), for either value of `κ`. -/
theorem positive_product_drift_eq_generator {n : ℕ} (θ : ℝ) (κ : PositiveBranch)
    (g : EPlus) (s : Fin n → ℝ) :
    let h : ℝ → ℂ := fun x => (positiveProbe g x : ℂ);
    (∑ i, ((s i : ℂ) ^ 2 / 2 * deriv (deriv h) (s i) +
      (θ : ℂ) / 2 * (s i : ℂ) * deriv h (s i) +
      (-κ.kappa / 2 * (s i : ℂ)) * h (s i)) * ∏ k ∈ Finset.univ.erase i, h (s k)) +
      productCovariation 1 h s =
    positiveDualFeynmanKacOperator θ κ.kappa.re s (positiveProductProbe g s : ℂ)
      (productFirst h s) (productSecond h s) := by
  let h : ℝ → ℂ := fun x => (positiveProbe g x : ℂ)
  let V (i : Fin n) : ℂ := -κ.kappa / 2 * (s i : ℂ)
  have hk : (κ.kappa.re : ℂ) = κ.kappa := by cases κ <;> simp [PositiveBranch.kappa]
  have hV : (∑ i, V i) = (positiveDualPotential κ.kappa.re s : ℂ) := by
    rw [positiveDualPotential_eq_sum]
    push_cast
    simp only [hk, V]
  have hb (i : Fin n) : (θ : ℂ) / 2 * (s i : ℂ) +
      ∑ j ∈ Finset.univ.erase i, interactionWeight 1 s i j = (glFiniteDrift θ s i : ℂ) := by
    rw [positiveDual_drift_eq]
    simp only [interactionWeight, one_mul]
    push_cast
    rfl
  have he := product_drift_eq_generator 1 h s (fun i => (s i : ℂ) ^ 2 / 2)
    (fun i => (θ : ℂ) / 2 * (s i : ℂ)) V
  simp_rw [hV, hb] at he
  dsimp only
  simpa only [positiveDualFeynmanKacOperator, positiveDualGenerator, positiveProductProbe,
    Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] using he

theorem norm_deriv_signedProbe_le_sqrt (g : E) (u : ℝ) :
    ‖deriv (signedProbe g) u‖ ≤ Real.sqrt (signedSize g) := by
  obtain ⟨ν, hν, hm, _, hsecond, _, hbound⟩ := signedProbe_derivative_bounds g
  let _ : IsProbabilityMeasure ν := hν
  have hvar := ProbabilityTheory.variance_nonneg (fun x : ℝ => ‖x‖) ν
  rw [ProbabilityTheory.variance_eq_sub (show MemLp (fun x : ℝ => ‖x‖) 2 ν from hm.norm)] at hvar
  simp only [Pi.pow_apply, hsecond] at hvar
  have hs : (∫ x, ‖x‖ ∂ν) ≤ Real.sqrt (signedSize g) := by
    apply (Real.le_sqrt (integral_nonneg fun x => norm_nonneg x) (signedSize_nonneg g)).2
    exact sub_nonneg.mp hvar
  refine (show ‖deriv (signedProbe g) u‖ ≤ ∫ x, ‖x‖ ∂ν from ?_).trans hs
  simpa [iteratedDeriv_succ] using hbound 1 (by decide) u

theorem norm_deriv₂_signedProbe_le (g : E) (u : ℝ) :
    ‖deriv (deriv (signedProbe g)) u‖ ≤ signedSize g := by
  obtain ⟨ν, _, _, _, hsecond, _, hbound⟩ := signedProbe_derivative_bounds g
  rw [show signedSize g = (∫ x, ‖x‖ ^ 2 ∂ν) from hsecond.symm]
  simpa only [show (2 : ℕ) = 0 + 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero] using
    hbound 2 le_rfl u

theorem norm_productFirst_signed_le {n : ℕ} (g : E) (u : Fin n → ℝ) (i : Fin n) :
    ‖productFirst (signedProbe g) u i‖ ≤ Real.sqrt (signedSize g) := by
  rw [productFirst, norm_mul, norm_prod]
  exact (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => norm_signedProbe_le_one g (u k))
      (norm_nonneg _)).trans (by simpa using norm_deriv_signedProbe_le_sqrt g (u i))

theorem norm_productSecond_signed_le {n : ℕ} (g : E) (u : Fin n → ℝ) (i : Fin n) :
    ‖productSecond (signedProbe g) u i‖ ≤ signedSize g := by
  rw [productSecond, norm_mul, norm_prod]
  exact (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => norm_signedProbe_le_one g (u k))
      (norm_nonneg _)).trans (by simpa using norm_deriv₂_signedProbe_le g (u i))

end LaguerrePolyaEvolutions
