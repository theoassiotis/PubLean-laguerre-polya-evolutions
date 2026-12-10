module

public import GLNSpde.Draft.States
public import OV.Proposition56




@[expose] public section

open Set Filter TopologicalSpace
open scoped BigOperators Topology

namespace GLNSpde

open Draft

/-- The positive and negative square sums are individually finite. -/
theorem signedState_pos_sq_summable (v : Upsilon) : Summable (fun i => (v.1.1 i) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ => le_add_of_nonneg_right (sq_nonneg _)) v.2.2.2.1

theorem signedState_neg_sq_summable (v : Upsilon) : Summable (fun i => (v.1.2.1 i) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ => le_add_of_nonneg_left (sq_nonneg _)) v.2.2.2.1

theorem signed_sumSquares_eq (v : Upsilon) :
    sumSquares v.1 = (∑' i, (v.1.1 i) ^ 2) + ∑' i, (v.1.2.1 i) ^ 2 :=
  (signedState_pos_sq_summable v).tsum_add (signedState_neg_sq_summable v)

/-- The receiving enhanced signed data and OV parameters have exactly the
same trace and uncentered second moment; no Gaussian rescaling occurs. -/
noncomputable def signedOVParameters (v : Upsilon) : OV.Parameters where
  pos := v.1.1
  neg := v.1.2.1
  pos_nonneg := v.2.1.2
  neg_nonneg := v.2.2.1.2
  pos_ordered := v.2.1.1
  neg_ordered := v.2.2.1.1
  gamma1 := v.1.2.2.1
  delta := v.1.2.2.2
  pos_sq_summable := signedState_pos_sq_summable v
  neg_sq_summable := signedState_neg_sq_summable v
  square_sum_le := by rw [← signed_sumSquares_eq]; exact v.2.2.2.2

 
noncomputable def signedStateOfOVParameters (p : OV.Parameters) : Upsilon :=
  ⟨(p.pos, p.neg, p.gamma1, p.delta),
    ⟨p.pos_ordered, p.pos_nonneg⟩, ⟨p.neg_ordered, p.neg_nonneg⟩,
    p.pos_sq_summable.add p.neg_sq_summable,
    by simpa only [sumSquares, p.pos_sq_summable.tsum_add p.neg_sq_summable] using p.square_sum_le⟩

noncomputable def signedOVHomeomorph : Upsilon ≃ₜ OV.Parameters where
  toFun := signedOVParameters
  invFun := signedStateOfOVParameters
  left_inv _ := rfl
  right_inv p := by cases p; rfl
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_pi OV.Parameters.continuous_pos).prodMk
      ((continuous_pi OV.Parameters.continuous_neg).prodMk
        (OV.Parameters.continuous_gamma1.prodMk OV.Parameters.continuous_delta))

theorem signedOVParameters_gamma2 (v : Upsilon) :
    (signedOVParameters v).gamma2 = v.1.2.2.2 - sumSquares v.1 := by
  rw [signed_sumSquares_eq]
  unfold OV.Parameters.gamma2 signedOVParameters
  ring

theorem E_signedOVParameters (v : Upsilon) (z : ℂ) :
    OV.E (signedOVParameters v) z = signedProduct (1 / 2) v z := by
  rw [OV.E, signedOVParameters_gamma2]
  unfold signedProduct OV.canonicalProduct OV.factor canonicalFactor
  change Complex.exp (-(v.1.2.2.1 : ℂ) * z - ↑(v.1.2.2.2 - sumSquares v.1) / 2 * z ^ 2) * _ * _ = _
  congr 3
  push_cast
  ring

/-- The receiving signed LP carrier is the checked OV LP carrier with an
explicit entire-function subtype; both topologies are inherited. -/
noncomputable def signedLPInOV (f : LP (1 / 2)) : OV.LaguerrePolya :=
  ⟨f.1.1, by
    obtain ⟨v, hv⟩ := f.2
    refine ⟨signedOVParameters v, ?_⟩
    ext z
    exact (E_signedOVParameters v z).trans (hv z).symm⟩

noncomputable def signedLPOfOV (f : OV.LaguerrePolya) : LP (1 / 2) :=
  ⟨⟨f.1, OV.LaguerrePolya.entire f⟩, by
    obtain ⟨p, hp⟩ := f.2
    refine ⟨signedStateOfOVParameters p, ?_⟩
    intro z
    have he := E_signedOVParameters (signedStateOfOVParameters p) z
    have h : signedOVParameters (signedStateOfOVParameters p) = p := signedOVHomeomorph.right_inv p
    rw [h] at he
    exact (congrArg (fun g : C(ℂ, ℂ) => g z) hp).symm.trans he⟩

noncomputable def signedLPHomeomorphOV : LP (1 / 2) ≃ₜ OV.LaguerrePolya where
  toFun := signedLPInOV
  invFun := signedLPOfOV
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _



noncomputable def signedCanonicalHomeomorph : Upsilon ≃ₜ LP (1 / 2) :=
  (signedOVHomeomorph.trans OV.parameterHomeomorphLP).trans signedLPHomeomorphOV.symm

theorem signedCanonicalHomeomorph_apply (v : Upsilon) (z : ℂ) :
    (signedCanonicalHomeomorph v).1.1 z = signedProduct (1 / 2) v z :=
  E_signedOVParameters v z



theorem signedCanonicalHomeomorph_jet (v : Upsilon) :
    OV.Jet (signedCanonicalHomeomorph v).1.1 1 (-(v.1.2.2.1 : ℂ))
      ((v.1.2.2.1 : ℂ) ^ 2 - (v.1.2.2.2 : ℂ)) :=
  OV.E_jet (signedOVParameters v)

end GLNSpde
