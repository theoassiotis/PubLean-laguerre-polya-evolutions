import GLNSpde.Draft.Conditional
import GLNSpde.Entire.SignedCanonical
import OV.Zeros

/-! The canonical signed ranks give the pathwise reciprocal-zero graph
in Proposition 1.8 on the event in Assumption 1.7. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GLNSpde
open Draft

def eraseCanonicalCoefficient (a : ℕ → ℝ) (i : ℕ) : ℕ → ℝ :=
  fun j => if j = i then 0 else a j

private theorem summable_sq_eraseCanonicalCoefficient {a : ℕ → ℝ}
    (ha : Summable (fun j => (a j)^2)) (i : ℕ) :
    Summable (fun j => (eraseCanonicalCoefficient a i j)^2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
    by_cases hj : j = i <;> simp [eraseCanonicalCoefficient, hj, sq_nonneg]) ha

theorem canonicalProduct_eq_mul_erase (a : ℕ → ℝ)
    (ha : Summable (fun j => (a j)^2)) (i : ℕ) (z : ℂ) :
    OV.canonicalProduct a z = OV.factor (z * (a i : ℂ)) *
      OV.canonicalProduct (eraseCanonicalCoefficient a i) z := by
  let f (j : ℕ) := OV.factor (z * (a j : ℂ))
  let g (j : ℕ) := OV.factor (z * (eraseCanonicalCoefficient a i j : ℂ))
  have hg : Multipliable g :=
    ((OV.canonicalProduct_hasProdLocallyUniformlyOn
      (summable_sq_eraseCanonicalCoefficient ha i)).hasProd (mem_univ z)).multipliable
  have he (j : ℕ) : g j = if j = i then 1 else f j := by
    by_cases hj : j = i <;> simp [g, f, eraseCanonicalCoefficient, hj]
  have hUpdate : Function.update f i 1 = g := by
    funext j
    rw [he, Function.update_apply]
  change (∏' j, f j) = f i * ∏' j, g j
  rw [Multipliable.tprod_eq_mul_tprod_ite' i (hUpdate.symm ▸ hg)]
  simp_rw [← he]

private theorem canonicalProduct_double_zero {a : ℕ → ℝ}
    (ha : Summable (fun j => (a j)^2)) {i j : ℕ} (hij : i ≠ j)
    {z : ℂ} (hi : z * (a i : ℂ) = 1) (hj : z * (a j : ℂ) = 1) :
    OV.canonicalProduct a z = 0 ∧ deriv (OV.canonicalProduct a) z = 0 := by
  let b := eraseCanonicalCoefficient a i
  let c := eraseCanonicalCoefficient b j
  have hb := summable_sq_eraseCanonicalCoefficient ha i
  have hc := summable_sq_eraseCanonicalCoefficient hb j
  have hb_j : b j = a j := by simp [b, eraseCanonicalCoefficient, hij.symm]
  have hE : OV.canonicalProduct a = fun w =>
      OV.factor (w * (a i : ℂ)) * (OV.factor (w * (a j : ℂ)) * OV.canonicalProduct c w) := by
    funext w
    rw [canonicalProduct_eq_mul_erase a ha i, show eraseCanonicalCoefficient a i = b from rfl,
      canonicalProduct_eq_mul_erase b hb j, hb_j]
  have hI : DifferentiableAt ℂ (fun w => OV.factor (w * (a i : ℂ))) z :=
    (OV.factor_entire.comp (differentiable_id.mul_const _)) z
  have hJ : DifferentiableAt ℂ (fun w => OV.factor (w * (a j : ℂ))) z :=
    (OV.factor_entire.comp (differentiable_id.mul_const _)) z
  have hC : DifferentiableAt ℂ (OV.canonicalProduct c) z := OV.canonicalProduct_entire hc z
  have hZi := (OV.factor_eq_zero_iff _).mpr hi
  have hZj := (OV.factor_eq_zero_iff _).mpr hj
  refine ⟨by rw [hE]; simp [hZi], ?_⟩
  rw [hE]
  change deriv ((fun w => OV.factor (w * (a i : ℂ))) *
      ((fun w => OV.factor (w * (a j : ℂ))) * OV.canonicalProduct c)) z = 0
  rw [(hI.hasDerivAt.mul (hJ.hasDerivAt.mul hC.hasDerivAt)).deriv]
  simp [hZi, hZj]

private theorem ovE_zero_and_deriv_of_product_double_zero (w : OV.Parameters) (z : ℂ)
    (h : (OV.canonicalProduct w.pos z = 0 ∧ deriv (OV.canonicalProduct w.pos) z = 0) ∨
      (OV.canonicalProduct (fun i => -w.neg i) z = 0 ∧
        deriv (OV.canonicalProduct (fun i => -w.neg i)) z = 0)) :
    OV.E w z = 0 ∧ deriv (OV.E w) z = 0 := by
  let H (r : ℂ) := Complex.exp (-(w.gamma1 : ℂ) * r - (w.gamma2 : ℂ) / 2 * r^2)
  have hH : DifferentiableAt ℂ H z := by dsimp only [H]; fun_prop
  have hp := OV.canonicalProduct_entire w.pos_sq_summable z
  have hn := OV.canonicalProduct_entire
    (show Summable (fun i => (-w.neg i)^2) from by simpa using w.neg_sq_summable) z
  change H z * OV.canonicalProduct w.pos z * OV.canonicalProduct (fun i => -w.neg i) z = 0 ∧
    deriv (H * OV.canonicalProduct w.pos * OV.canonicalProduct (fun i => -w.neg i)) z = 0
  rw [((hH.hasDerivAt.mul hp.hasDerivAt).mul hn.hasDerivAt).deriv]
  rcases h with h | h <;> simp [h.1, h.2]

private theorem posCoeff_mem_range_iff (w : OV.Parameters) {x : ℝ} (hx : 0 < x) :
    x ∈ range w.pos ↔ OV.E w ((x⁻¹ : ℝ) : ℂ) = 0 := by
  rw [OV.E_eq_zero_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact Or.inl ⟨i, by rw [← Complex.ofReal_mul, inv_mul_cancel₀ hx.ne', Complex.ofReal_one]⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · have he : x⁻¹ * w.pos i = 1 := by exact_mod_cast hi
      exact ⟨i, ((inv_mul_eq_one₀ hx.ne').mp he).symm⟩
    · have he : x⁻¹ * w.neg i = -1 := by exact_mod_cast hi
      have hn := mul_nonneg (inv_nonneg.mpr hx.le) (w.neg_nonneg i)
      linarith

private theorem negCoeff_mem_range_iff (w : OV.Parameters) {x : ℝ} (hx : 0 < x) :
    x ∈ range w.neg ↔ OV.E w ((-x⁻¹ : ℝ) : ℂ) = 0 := by
  rw [OV.E_eq_zero_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact Or.inr ⟨i, by
      rw [← Complex.ofReal_mul, neg_mul, inv_mul_cancel₀ hx.ne', Complex.ofReal_neg,
        Complex.ofReal_one]⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · have he : -x⁻¹ * w.pos i = 1 := by exact_mod_cast hi
      have hn := mul_nonneg (inv_nonneg.mpr hx.le) (w.pos_nonneg i)
      rw [neg_mul] at he
      linarith
    · have he : -x⁻¹ * w.neg i = -1 := by exact_mod_cast hi
      rw [neg_mul, neg_inj] at he
      exact ⟨i, ((inv_mul_eq_one₀ hx.ne').mp he).symm⟩

private theorem orderedCoefficients_eq_of_positive_range {a b : ℕ → ℝ}
    (ha : Antitone a)
    (haI : ∀ i j, a i = a j → 0 < a i → i = j)
    (hb : StrictAnti b) (hb₀ : ∀ i, 0 < b i)
    (hRange : ∀ x, 0 < x → (x ∈ range a ↔ x ∈ range b)) :
    a = b := by
  have hpos (n : ℕ) : 0 < a n := by
    by_contra! hn
    have hEx (i : ℕ) : ∃ j, a j = b i := (hRange (b i) (hb₀ i)).mpr (mem_range_self i)
    choose j hj using hEx
    have hjI : Function.Injective j := fun i k h => hb.injective (by rw [← hj i, ← hj k, h])
    apply Set.infinite_range_of_injective hjI
    apply (Set.finite_Iio n).subset
    rintro _ ⟨i, rfl⟩
    change j i < n
    by_contra! h
    have hle := (ha h).trans hn
    rw [hj i] at hle
    exact (hb₀ i).not_ge hle
  have haS : StrictAnti a := fun i j hij =>
    lt_of_le_of_ne (ha hij.le) (fun he => hij.ne (haI i j he.symm (hpos i)))
  have he : range a = range b := by
    ext x
    by_cases hx : 0 < x
    · exact hRange x hx
    · constructor
      · rintro ⟨i, rfl⟩
        exact (hx (hpos i)).elim
      · rintro ⟨i, rfl⟩
        exact (hx (hb₀ i)).elim
  have ha' : StrictMono (fun i => -(a i)) := fun _ _ h => neg_lt_neg (haS h)
  have hb' : StrictMono (fun i => -(b i)) := fun _ _ h => neg_lt_neg (hb h)
  have he' : range (fun i => -(a i)) = range (fun i => -(b i)) := by
    change range ((fun x : ℝ => -x) ∘ a) = range ((fun x : ℝ => -x) ∘ b)
    rw [range_comp, range_comp, he]
  exact funext fun i => neg_inj.mp (congrFun ((ha'.range_inj_of_wellFoundedLT hb').mp he') i)

private theorem eval_eq_ovE (f : LP (1/2)) :
    (f.1.1 : ℂ → ℂ) = OV.E (signedOVParameters (signedCanonicalHomeomorph.symm f)) := by
  funext z
  let v := signedCanonicalHomeomorph.symm f
  have hf : signedCanonicalHomeomorph v = f := signedCanonicalHomeomorph.apply_symm_apply f
  exact (congrArg (fun q : LP (1/2) => q.1.1 z) hf).symm.trans
    ((signedCanonicalHomeomorph_apply v z).trans (E_signedOVParameters v z).symm)

/-- A complete simple signed zero labelling determines the exact
canonical signed particle ranks, in the label convention of Proposition 1.8. -/
theorem signedParticle_eq_inv_labelsSignedZeros {f : LP (1/2)} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f.1 roots) (i : ZeroIndex) :
    signedParticle (signedCanonicalHomeomorph.symm f) i = (roots i)⁻¹ := by
  rcases h with ⟨hNAnti, hN, hPMono, hP, hZ, hSimple⟩
  let w := signedOVParameters (signedCanonicalHomeomorph.symm f)
  have he : (f.1.1 : ℂ → ℂ) = OV.E w := eval_eq_ovE f
  have hderivNe (z : ℂ) (hz : OV.E w z = 0) : deriv (OV.E w) z ≠ 0 := by
    obtain ⟨j, rfl⟩ := (hZ z).mp (by rw [he]; exact hz)
    simpa only [← he] using hSimple j
  have hPosI (i j : ℕ) (hij : w.pos i = w.pos j) (hi : 0 < w.pos i) : i = j := by
    by_contra hn
    let z : ℂ := (((w.pos i)⁻¹ : ℝ) : ℂ)
    have hz : z * (w.pos i : ℂ) = 1 := by
      dsimp only [z]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hi.ne', Complex.ofReal_one]
    have hzj : z * (w.pos j : ℂ) = 1 := by rwa [← hij]
    obtain ⟨hZ, hd⟩ := ovE_zero_and_deriv_of_product_double_zero w z
      (Or.inl (canonicalProduct_double_zero w.pos_sq_summable hn hz hzj))
    exact hderivNe z hZ hd
  have hNegI (i j : ℕ) (hij : w.neg i = w.neg j) (hi : 0 < w.neg i) : i = j := by
    by_contra hn
    let z : ℂ := ((-(w.neg i)⁻¹ : ℝ) : ℂ)
    have hz : z * ((-w.neg i : ℝ) : ℂ) = 1 := by
      dsimp only [z]
      rw [← Complex.ofReal_mul, neg_mul_neg, inv_mul_cancel₀ hi.ne', Complex.ofReal_one]
    have hzj : z * ((-w.neg j : ℝ) : ℂ) = 1 := by rwa [← hij]
    have hsq : Summable (fun k => (-w.neg k)^2) := by simpa using w.neg_sq_summable
    obtain ⟨hZ, hd⟩ := ovE_zero_and_deriv_of_product_double_zero w z
      (Or.inr (canonicalProduct_double_zero hsq hn hz hzj))
    exact hderivNe z hZ hd
  let rpos (i : ℕ) := (roots (.inr i))⁻¹
  let rneg (i : ℕ) := (-roots (.inl i))⁻¹
  have hPos : w.pos = rpos := by
    apply orderedCoefficients_eq_of_positive_range w.pos_ordered hPosI
      (fun i j hij => (inv_lt_inv₀ (hP j) (hP i)).2 (hPMono hij))
      (fun i => inv_pos.mpr (hP i))
    intro x hx
    rw [posCoeff_mem_range_iff w hx, ← he, hZ]
    constructor
    · rintro ⟨j, hj⟩
      have hj' : x⁻¹ = roots j := Complex.ofReal_injective hj
      cases j with
      | inl j =>
        have hp := inv_pos.mpr hx
        linarith [hN j]
      | inr j => exact ⟨j, by simp [← hj']⟩
    · rintro ⟨j, hj⟩
      exact ⟨.inr j, by simp [← hj]⟩
  have hNeg : w.neg = rneg := by
    apply orderedCoefficients_eq_of_positive_range w.neg_ordered hNegI
      (fun i j hij => (inv_lt_inv₀ (neg_pos.mpr (hN j)) (neg_pos.mpr (hN i))).2
        (neg_lt_neg (hNAnti hij)))
      (fun i => inv_pos.mpr (neg_pos.mpr (hN i)))
    intro x hx
    rw [negCoeff_mem_range_iff w hx, ← he, hZ]
    constructor
    · rintro ⟨j, hj⟩
      have hj' : -x⁻¹ = roots j := Complex.ofReal_injective hj
      cases j with
      | inl j =>
        have he : -roots (.inl j) = x⁻¹ := by rw [← hj', neg_neg]
        exact ⟨j, by simp [he]⟩
      | inr j =>
        have hp := inv_pos.mpr hx
        linarith [hP j]
    · rintro ⟨j, hj⟩
      exact ⟨.inl j, by simp [← hj]⟩
  cases i with
  | inl i =>
    change -w.neg i = (roots (.inl i))⁻¹
    rw [hNeg]
    simp [rneg]
  | inr i => exact congrFun hPos i

theorem continuous_signedParticle : Continuous (fun v : Upsilon => signedParticle v) := by
  apply continuous_pi
  intro i
  cases i with
  | inl i =>
    exact ((continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).neg
  | inr i =>
    exact (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)

/-- The continuous canonical graph path retains the entire path and reads
all the signed reciprocal-zero coordinates in the convention of Assumption 1.7. -/
def huaPickrellReciprocalGraphPath (p : Path (LP (1/2))) : Path (HpJointState (1/2)) :=
  (⟨fun f => (f, signedParticle (signedCanonicalHomeomorph.symm f)),
    continuous_id.prodMk (continuous_signedParticle.comp signedCanonicalHomeomorph.symm.continuous)⟩ :
      C(LP (1/2), HpJointState (1/2))).comp p

theorem continuous_huaPickrellReciprocalGraphPath : Continuous huaPickrellReciprocalGraphPath :=
  ContinuousMap.continuous_postcomp _

/-- The actual path pushforward has the graph in Proposition 1.8 on the
full-measure event of Assumption 1.7. -/
theorem huaPickrellReciprocalGraphLaw (μ : PathLaw (LP (1/2))) (h : assumption17 μ) :
    graphLaw (fun p q => ∃ roots, obeysAssumption17 p roots ∧
      ∀ t, (q t).1 = p t ∧ ∀ i, (q t).2 i = (roots t i)⁻¹) μ
      (μ.map huaPickrellReciprocalGraphPath) := by
  obtain ⟨roots, hroots⟩ := h
  refine ⟨huaPickrellReciprocalGraphPath,
    continuous_huaPickrellReciprocalGraphPath.measurable, ?_, rfl⟩
  filter_upwards [hroots] with p hp
  exact ⟨roots p, hp, fun t => ⟨rfl,
    fun i => signedParticle_eq_inv_labelsSignedZeros (hp.1 t) i⟩⟩

end GLNSpde
