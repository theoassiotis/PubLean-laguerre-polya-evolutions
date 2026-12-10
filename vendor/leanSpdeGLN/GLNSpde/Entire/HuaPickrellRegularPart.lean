import GLNSpde.Entire.HuaPickrellLogDerivative
import GLNSpde.Entire.HuaPickrellSimpleResidue

/-! The regular part at a marked simple signed zero in (69)–(70). -/

noncomputable section
open Set

namespace GLNSpde
open Draft

private theorem signedGenusOne_factors_hasProd (a : ZeroIndex → ℝ)
    (ha : Summable (fun j => (a (.inr j))^2)) (hb : Summable (fun j => (a (.inl j))^2)) (z : ℂ) :
    HasProd (fun i => OV.factor (z * (a i : ℂ)))
      (OV.canonicalProduct (fun j => a (.inl j)) z * OV.canonicalProduct (fun j => a (.inr j)) z) :=
  ((OV.canonicalProduct_hasProdLocallyUniformlyOn hb).hasProd (mem_univ z)).sum
    ((OV.canonicalProduct_hasProdLocallyUniformlyOn ha).hasProd (mem_univ z))

private theorem signedGenusOne_factors_erase (a : ZeroIndex → ℝ) (i : ZeroIndex)
    (ha : Summable (fun j => (a (.inr j))^2)) (hb : Summable (fun j => (a (.inl j))^2))
    (b : ZeroIndex → ℝ) (h : ∀ j, b j = if j = i then 0 else a j)
    (hba : Summable (fun j => (b (.inr j))^2)) (hbb : Summable (fun j => (b (.inl j))^2)) (z : ℂ) :
    OV.canonicalProduct (fun j => a (.inr j)) z * OV.canonicalProduct (fun j => a (.inl j)) z =
      OV.factor (z * (a i : ℂ)) *
        (OV.canonicalProduct (fun j => b (.inr j)) z * OV.canonicalProduct (fun j => b (.inl j)) z) := by
  have hSingle := hasProd_ite_eq i (OV.factor (z * (a i : ℂ)))
  have ht := hSingle.mul (signedGenusOne_factors_hasProd b hba hbb z)
  have he : (fun j => (if j = i then OV.factor (z * (a i : ℂ)) else 1) *
      OV.factor (z * (b j : ℂ))) = fun j => OV.factor (z * (a j : ℂ)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [h, OV.factor]
    · simp [h, hj]
  have ht' : HasProd (fun j => OV.factor (z * (a j : ℂ))) _ := he ▸ ht
  have heq := (signedGenusOne_factors_hasProd a ha hb z).unique ht'
  simpa only [mul_comm (OV.canonicalProduct (fun j => a (.inl j)) z),
    mul_comm (OV.canonicalProduct (fun j => b (.inl j)) z)] using heq

set_option maxHeartbeats 700000 in
/-- The regular logarithmic derivative at a marked simple zero includes
the exact square-mass excess of the initial enhanced state. -/
theorem huaPickrell_regularLogDerivative_of_simpleParticle (f : LP (1/2)) (i : ZeroIndex)
    (hi : signedParticle (signedCanonicalHomeomorph.symm f) i ≠ 0)
    (hSimple : deriv f.val.val ((signedParticle (signedCanonicalHomeomorph.symm f) i : ℂ)⁻¹) ≠ 0) :
    let v := signedCanonicalHomeomorph.symm f
    let a := signedParticle v
    let u := (a i : ℂ)⁻¹
    logDeriv (dslope f.val.val u) u =
      ((a i - gammaHP f.val - (v.val.2.2.2 - sumSquares v.val) / a i -
        ∑' j, if j = i then 0 else (a j)^2 / (a i - a j) : ℝ) : ℂ) := by
  classical
  dsimp only
  let v := signedCanonicalHomeomorph.symm f
  let a := signedParticle v
  let b (j : ZeroIndex) := if j = i then 0 else a j
  let u := (a i : ℂ)⁻¹
  let γ := gammaHP f.val
  let e := v.val.2.2.2 - sumSquares v.val
  let g := pairedGenusOneProduct (γ - a i) e (fun j => b (.inr j)) (fun j => b (.inl j))
  let G (z : ℂ) := -(a i : ℂ) * g z
  have ha : Summable (fun j => (a (.inr j))^2) := signedState_pos_sq_summable v
  have hb : Summable (fun j => (a (.inl j))^2) := by
    simpa only [a, signedParticle, Sum.elim_inl, neg_sq] using signedState_neg_sq_summable v
  have hba : Summable (fun j => (b (.inr j))^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
      dsimp only [b]
      split <;> simp [sq_nonneg]) ha
  have hbb : Summable (fun j => (b (.inl j))^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
      dsimp only [b]
      split <;> simp [sq_nonneg]) hb
  have hF : (f.val.val : ℂ → ℂ) =
      pairedGenusOneProduct γ e (fun j => a (.inr j)) (fun j => a (.inl j)) := by
    have hc : signedCanonicalHomeomorph v = f := signedCanonicalHomeomorph.apply_symm_apply f
    have hγ : γ = v.val.2.2.1 := by
      unfold γ
      rw [← hc, gammaHP_signedCanonicalHomeomorph]
    funext z
    rw [← hc, signedCanonicalHomeomorph_apply, ← E_signedOVParameters, hγ]
    unfold OV.E pairedGenusOneProduct
    rw [signedOVParameters_gamma2]
    rfl
  have hNZ : (a i : ℂ) ≠ 0 := by exact_mod_cast hi
  have hFact : (f.val.val : ℂ → ℂ) = fun z => (z - u) • G z := by
    funext z
    rw [hF]
    have hp := signedGenusOne_factors_erase a i ha hb b (fun _ => rfl) hba hbb z
    have hE : Complex.exp (-(γ : ℂ) * z - (e : ℂ)/2*z^2) * Complex.exp (z*(a i : ℂ)) =
        Complex.exp (-((γ-a i : ℝ) : ℂ) * z - (e : ℂ)/2*z^2) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hlin : (z-u) * -(a i : ℂ) = 1-z*(a i : ℂ) := by
      unfold u
      rw [sub_mul, mul_neg, mul_neg, inv_mul_cancel₀ hNZ]
      ring
    simp only [pairedGenusOneProduct, G, g, smul_eq_mul]
    rw [mul_assoc, hp, OV.factor, ← mul_assoc (z-u), hlin]
    linear_combination ((1-z*(a i : ℂ)) *
      (OV.canonicalProduct (fun j => b (.inr j)) z * OV.canonicalProduct (fun j => b (.inl j)) z)) * hE
  have hG : Differentiable ℂ G :=
    (differentiable_pairedGenusOneProduct (γ-a i) e hba hbb).const_mul _
  have hDS : dslope f.val.val u = G := by
    funext z
    by_cases hz : z = u
    · subst z
      rw [dslope_same, hFact]
      simpa only [smul_eq_mul, id_eq, sub_self, one_mul, zero_mul, add_zero] using
        (((hasDerivAt_id u).sub_const u).fun_mul (hG u).hasDerivAt).deriv
    · rw [hFact, dslope_sub_smul_of_ne G hz]
  have hGne : g u ≠ 0 := by
    intro h
    apply hSimple
    change deriv f.val.val u = 0
    rw [← dslope_same, hDS]
    simp only [G, h, mul_zero]
  change logDeriv (dslope f.val.val u) u = _
  rw [hDS, show G = (fun z => -(a i : ℂ) * g z) from rfl,
    logDeriv_const_mul _ _ (neg_ne_zero.mpr hNZ), logDeriv_pairedGenusOneProduct _ _ hba hbb u hGne]
  let c (j : ZeroIndex) := -u * (b j : ℂ)^2 / (1-u*(b j : ℂ))
  have hc : (∑' j, c j) = (∑' j : ℕ, c (.inl j)) + ∑' j : ℕ, c (.inr j) :=
    Summable.tsum_sum (summable_genusOneLogTerm hbb u) (summable_genusOneLogTerm hba u)
  have hcval (j : ZeroIndex) : c j = -((if j = i then 0 else (a j)^2/(a i-a j) : ℝ) : ℂ) := by
    by_cases hj : j = i
    · simp [c, b, hj]
    · simp only [c, b, hj, ite_false]
      push_cast
      by_cases he : (a i : ℂ) = (a j : ℂ)
      · have hn : (a i : ℂ)⁻¹ * (a i : ℂ) = 1 := inv_mul_cancel₀ hNZ
        simp [u, ← he, hn]
      · have hd : 1-(a i : ℂ)⁻¹*(a j : ℂ) ≠ 0 := by
          intro hz
          apply he
          have hs := (sub_eq_zero.mp hz).symm
          have hq := congrArg (fun u : ℂ => (a i : ℂ)*u) hs
          simpa only [mul_one, ← mul_assoc, mul_inv_cancel₀ hNZ, one_mul] using hq.symm
        unfold u
        field_simp [hNZ, hd, sub_ne_zero.mpr he]
  change -((γ-a i : ℝ) : ℂ) - (e : ℂ)*u + (∑' j : ℕ, c (.inr j)) +
    (∑' j : ℕ, c (.inl j)) = ((a i - γ - e / a i - ∑' j, if j = i then 0 else
      (a j)^2/(a i-a j) : ℝ) : ℂ)
  rw [add_assoc, add_comm (∑' j : ℕ, c (.inr j)), ← hc]
  simp_rw [hcval, tsum_neg, ← Complex.ofReal_tsum]
  push_cast
  unfold u
  ring

end GLNSpde
