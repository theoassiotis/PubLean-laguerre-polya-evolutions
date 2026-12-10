module

public import OV.Zeros

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

noncomputable def signedProduct (H : ℂ → ℂ) (a b : ℕ → ℝ) (z : ℂ) : ℂ :=
  H z * canonicalProduct a z * canonicalProduct (fun i => -b i) z

/-- The least positive zero determines the largest positive reciprocal root. -/
theorem first_pos_le_of_signedProduct_eq
    {H J : ℂ → ℂ} {a b c d : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (_hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (hco : Antitone c)
    (has : Summable (fun i => (a i) ^ 2)) (_hbs : Summable (fun i => (b i) ^ 2))
    (hcs : Summable (fun i => (c i) ^ 2)) (hds : Summable (fun i => (d i) ^ 2))
    (_hH : ∀ z, H z ≠ 0) (hJ : ∀ z, J z ≠ 0)
    (he : signedProduct H a b = signedProduct J c d) : a 0 ≤ c 0 := by
  rcases eq_or_lt_of_le (ha 0) with hzero | hpos
  · exact hzero ▸ hc 0
  have hne : a 0 ≠ 0 := ne_of_gt hpos
  let z : ℂ := ((a 0)⁻¹ : ℝ)
  have hroot : canonicalProduct a z = 0 :=
    (canonicalProduct_eq_zero_iff has z).mpr ⟨0, by
      dsimp [z]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one]⟩
  have hezero : signedProduct J c d z = 0 := by
    rw [← he]
    simp [signedProduct, hroot]
  have hdn : Summable (fun i => (-d i) ^ 2) := by simpa using hds
  have hz : (∃ i, z * (c i : ℂ) = 1) ∨ (∃ i, z * (-d i : ℂ) = 1) := by
    simpa only [signedProduct, mul_eq_zero, hJ z, false_or,
      canonicalProduct_eq_zero_iff hcs, canonicalProduct_eq_zero_iff hdn, Complex.ofReal_neg] using hezero
  rcases hz with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hi' : (a 0)⁻¹ * c i = 1 := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_mul, Complex.ofReal_one] using hi
    have hac : a 0 = c i := (inv_mul_eq_one₀ hne).mp hi'
    exact hac ▸ hco (Nat.zero_le i)
  · have hi' : (a 0)⁻¹ * (-d i) = 1 := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_neg] using hi
    have hn : (a 0)⁻¹ * (-d i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (ha 0)) (neg_nonpos.mpr (hd i))
    linarith

/-- Removing the first canonical factor, valid even at its zero. -/
theorem canonicalProduct_shift (a : ℕ → ℝ)
    (ha : Summable (fun i => (a i) ^ 2)) (k : ℕ) (z : ℂ) :
    canonicalProduct (fun i => a (i + k)) z = factor (z * (a k : ℂ)) *
      canonicalProduct (fun i => a (i + (k + 1))) z := by
  have hs : Summable (fun i => (a (i + (k + 1))) ^ 2) := (summable_nat_add_iff _).mpr ha
  have hm := (canonicalProduct_hasProdLocallyUniformlyOn hs).hasProd (Set.mem_univ z)
  have hm' : Multipliable (fun n => factor (z * (a ((n + 1) + k) : ℂ))) := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm.multipliable
  have he := tprod_eq_zero_mul' (f := fun i => factor (z * (a (i + k) : ℂ))) hm'
  simpa only [canonicalProduct, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he

/-- Uniqueness of ordered positive reciprocal-root coordinates, by repeated
cancellation. This retains multiplicity even when several consecutive coordinates agree. -/
theorem signedProduct_pos_injective {H J : ℂ → ℂ} {a b c d : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (hao : Antitone a) (hco : Antitone c)
    (has : Summable (fun i => (a i) ^ 2)) (hbs : Summable (fun i => (b i) ^ 2))
    (hcs : Summable (fun i => (c i) ^ 2)) (hds : Summable (fun i => (d i) ^ 2))
    (hHc : Continuous H) (hJc : Continuous J)
    (hH : ∀ z, H z ≠ 0) (hJ : ∀ z, J z ≠ 0)
    (he : signedProduct H a b = signedProduct J c d) : a = c := by
  have hnb : Summable (fun i => (-b i) ^ 2) := by simpa only [neg_sq] using hbs
  have hnd : Summable (fun i => (-d i) ^ 2) := by simpa only [neg_sq] using hds
  have hsa (k : ℕ) : Summable (fun i => (a (i + k)) ^ 2) := (summable_nat_add_iff k).mpr has
  have hsc (k : ℕ) : Summable (fun i => (c (i + k)) ^ 2) := (summable_nat_add_iff k).mpr hcs
  have hfirst (k : ℕ)
      (heq : signedProduct H (fun i => a (i + k)) b = signedProduct J (fun i => c (i + k)) d) :
      a k = c k := by
    have ha' : ∀ i, 0 ≤ a (i + k) := fun i => ha _
    have hc' : ∀ i, 0 ≤ c (i + k) := fun i => hc _
    have hao' : Antitone (fun i => a (i + k)) := fun i j hij => hao (Nat.add_le_add_right hij k)
    have hco' : Antitone (fun i => c (i + k)) := fun i j hij => hco (Nat.add_le_add_right hij k)
    have h₁ := first_pos_le_of_signedProduct_eq ha' hb hc' hd hco'
      (hsa k) hbs (hsc k) hds hH hJ heq
    have h₂ := first_pos_le_of_signedProduct_eq hc' hd ha' hb hao'
      (hsc k) hds (hsa k) hbs hJ hH heq.symm
    simpa only [Nat.zero_add] using le_antisymm h₁ h₂
  have htail (k : ℕ) :
      signedProduct H (fun i => a (i + k)) b = signedProduct J (fun i => c (i + k)) d := by
    induction k with
    | zero => simpa only [Nat.add_zero] using he
    | succ k ih =>
      have hsame := hfirst k ih
      have hfa : Continuous (signedProduct H (fun i => a (i + (k + 1))) b) :=
        (hHc.mul (canonicalProduct_entire (hsa (k + 1))).continuous).mul
          (canonicalProduct_entire hnb).continuous
      have hfc : Continuous (signedProduct J (fun i => c (i + (k + 1))) d) :=
        (hJc.mul (canonicalProduct_entire (hsc (k + 1))).continuous).mul
          (canonicalProduct_entire hnd).continuous
      apply Continuous.ext_on (dense_compl_singleton ((a k : ℂ)⁻¹)) hfa hfc
      intro z hz
      have hf : factor (z * (a k : ℂ)) ≠ 0 := by
        intro hf
        have hz' : z * (a k : ℂ) = 1 := (factor_eq_zero_iff _).mp hf
        exact hz (eq_inv_of_mul_eq_one_left hz')
      have hez := congrFun ih z
      unfold signedProduct at hez ⊢
      rw [canonicalProduct_shift a has k z, canonicalProduct_shift c hcs k z, ← hsame] at hez
      apply mul_left_cancel₀ hf
      calc
        _ = H z * (factor (z * (a k : ℂ)) * canonicalProduct (fun i => a (i + (k + 1))) z) *
            canonicalProduct (fun i => -b i) z := by ring
        _ = J z * (factor (z * (a k : ℂ)) * canonicalProduct (fun i => c (i + (k + 1))) z) *
            canonicalProduct (fun i => -d i) z := hez
        _ = _ := by ring
  exact funext fun k => hfirst k (htail k)

/-- Reflection interchanges the positive and negative reciprocal-root sequences. -/
theorem signedProduct_neg (H : ℂ → ℂ) (a b : ℕ → ℝ) (z : ℂ) :
    signedProduct H a b (-z) = signedProduct (fun z => H (-z)) b a z := by
  simp only [signedProduct, canonicalProduct, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
  ring

/-- Equality of the explicit functions determines both ordered coordinate sequences,
including repeated nonzero coordinates and all appended zeros. -/
theorem E_coordinates_injective {ω ν : Parameters} (he : E ω = E ν) :
    ω.pos = ν.pos ∧ ω.neg = ν.neg := by
  let H (z : ℂ) := Complex.exp (-(ω.gamma1 : ℂ) * z - (ω.gamma2 : ℂ) / 2 * z ^ 2)
  let J (z : ℂ) := Complex.exp (-(ν.gamma1 : ℂ) * z - (ν.gamma2 : ℂ) / 2 * z ^ 2)
  have hHc : Continuous H := by fun_prop
  have hJc : Continuous J := by fun_prop
  have hH (z : ℂ) : H z ≠ 0 := Complex.exp_ne_zero _
  have hJ (z : ℂ) : J z ≠ 0 := Complex.exp_ne_zero _
  have he' : signedProduct H ω.pos ω.neg = signedProduct J ν.pos ν.neg := he
  refine ⟨signedProduct_pos_injective ω.pos_nonneg ω.neg_nonneg ν.pos_nonneg ν.neg_nonneg
    ω.pos_ordered ν.pos_ordered ω.pos_sq_summable ω.neg_sq_summable ν.pos_sq_summable
      ν.neg_sq_summable hHc hJc hH hJ he', ?_⟩
  have her : signedProduct (fun z => H (-z)) ω.neg ω.pos =
      signedProduct (fun z => J (-z)) ν.neg ν.pos := by
    ext z
    rw [← signedProduct_neg, ← signedProduct_neg]
    exact congrFun he' (-z)
  exact signedProduct_pos_injective ω.neg_nonneg ω.pos_nonneg ν.neg_nonneg ν.pos_nonneg
    ω.neg_ordered ν.neg_ordered ω.neg_sq_summable ω.pos_sq_summable ν.neg_sq_summable
      ν.pos_sq_summable (hHc.comp continuous_neg) (hJc.comp continuous_neg)
      (fun z => hH (-z)) (fun z => hJ (-z)) her

end OV
