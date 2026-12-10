import ISDE.Characteristic.LogDerivativeLimit
import ISDE.PathConvergence
import ISDE.WeakSolution

/-! The branch-independent logarithmic derivative of (110). The canonical
factors retain the square-summable part of the drift in (128), and the
linear exponential contributes the enhanced mass. -/

open Filter Finset Set Topology
open scoped Topology

namespace ISDE

private noncomputable def canonicalLogTerm (p : ℝ) (z : ℂ) : ℂ :=
  -z * (p : ℂ)^2 / (1 - z * (p : ℂ))

private theorem hasDerivAt_canonicalFactor (p : ℝ) (z : ℂ)
    (hn : z * (p : ℂ) ≠ 1) :
    HasDerivAt (fun w : ℂ => OV.factor (w * (p : ℂ)))
      (OV.factor (z * (p : ℂ)) * canonicalLogTerm p z) z := by
  have h := (hasDerivAt_id z).mul_const (p : ℂ)
  have hD := (h.const_sub 1).mul ((Complex.hasDerivAt_exp _).comp z h)
  simp only [OV.factor, id_eq, one_mul, Function.comp_apply] at hD ⊢
  change HasDerivAt (fun w => (1 - w * (p : ℂ)) * Complex.exp (w * (p : ℂ))) _ z at hD
  convert hD using 1
  unfold canonicalLogTerm
  field_simp [sub_ne_zero.mpr (Ne.symm hn)]
  ring

private theorem hasDerivAt_canonicalPartialProduct (x : ℕ → ℝ) (z : ℂ)
    (hn : ∀ i, z * (x i : ℂ) ≠ 1) (n : ℕ) :
    HasDerivAt (fun w : ℂ => ∏ i ∈ range n, OV.factor (w * (x i : ℂ)))
      ((∏ i ∈ range n, OV.factor (z * (x i : ℂ))) *
        ∑ i ∈ range n, canonicalLogTerm (x i) z) z := by
  induction n with
  | zero => simpa using hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    simp_rw [prod_range_succ, sum_range_succ]
    convert ih.mul (hasDerivAt_canonicalFactor (x n) z (hn n)) using 1
    ring

private theorem summable_canonicalLogTerm (a : OmegaPlus) (z : ℂ) :
    Summable (fun i => canonicalLogTerm ((particles a).val i) z) := by
  let x := (particles a).val
  have hx := (summable_particles a).tendsto_cofinite_zero
  have hq : Tendsto (fun i => (1 - z * (x i : ℂ))⁻¹) cofinite (𝓝 1) := by
    have hcast : Tendsto (fun i => (x i : ℂ)) cofinite (𝓝 (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero, Function.comp_def, x] using
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hx
    have hden : Tendsto (fun i => 1 - z * (x i : ℂ)) cofinite (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hcast.const_mul z)
    simpa only [inv_one] using hden.inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)
  have hb : ∀ᶠ i in cofinite, ‖(1 - z * (x i : ℂ))⁻¹‖ < 2 :=
    ((continuous_norm.tendsto (1 : ℂ)).comp hq).eventually_lt_const (by simp)
  apply ((summable_particle_sq a).mul_left (‖z‖*2)).of_norm_bounded_eventually
  filter_upwards [hb] with i hi
  change ‖canonicalLogTerm (x i) z‖ ≤ (‖z‖*2) * x i ^ 2
  simp only [canonicalLogTerm, div_eq_mul_inv, norm_mul, norm_neg, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ (‖z‖ * x i ^ 2) * 2 := mul_le_mul_of_nonneg_left hi.le (by positivity)
    _ = _ := by ring

/-- The logarithmic derivative of the enhanced entire function off its zero
set, computed from the actual OV canonical products. -/
theorem positiveEntire_logDerivative (a : OmegaPlus) (z : ℂ)
    (hn : positiveEntire a z ≠ 0) :
    deriv (positiveEntire a) z / positiveEntire a z =
      -(gamma a : ℝ) + ∑' i, -z * ((particles a).val i : ℂ)^2 /
        (1 - z * ((particles a).val i : ℂ)) := by
  let x := (particles a).val
  let P (n : ℕ) (w : ℂ) := ∏ i ∈ range n, OV.factor (w * (x i : ℂ))
  let S (n : ℕ) := ∑ i ∈ range n, canonicalLogTerm (x i) z
  have hzero (i : ℕ) : z * (x i : ℂ) ≠ 1 := fun h => hn ((positiveEntire_eq_zero_iff a z).2 ⟨i,h⟩)
  have hP : TendstoLocallyUniformlyOn P (OV.canonicalProduct x) atTop univ :=
    OV.canonicalProduct_tendstoLocallyUniformlyOn (summable_particle_sq a)
  have hD : TendstoLocallyUniformlyOn (fun n => deriv (P n))
      (deriv (OV.canonicalProduct x)) atTop univ :=
    hP.deriv (.of_forall fun n => (show Differentiable ℂ (P n) by
      intro w
      apply DifferentiableAt.fun_finsetProd
      intro i _
      exact (OV.factor_entire.comp ((differentiable_id).mul_const (x i : ℂ))).differentiableAt).differentiableOn)
      isOpen_univ
  have hS : Tendsto S atTop (𝓝 (∑' i, canonicalLogTerm (x i) z)) :=
    (summable_canonicalLogTerm a z).hasSum.tendsto_sum_nat
  have hMul := (hP.tendsto_at (mem_univ z)).mul hS
  have hre (n : ℕ) : deriv (P n) z = P n z * S n :=
    (hasDerivAt_canonicalPartialProduct x z hzero n).deriv
  have he := tendsto_nhds_unique (hD.tendsto_at (mem_univ z))
    (hMul.congr fun n => (hre n).symm)
  let c : ℂ := -(gamma a : ℝ)
  have hE : HasDerivAt (positiveEntire a)
      (Complex.exp (c*z) * OV.canonicalProduct x z *
        (c + ∑' i, canonicalLogTerm (x i) z)) z := by
    have hExp := (Complex.hasDerivAt_exp (c*z)).comp z ((hasDerivAt_id z).const_mul c)
    have hProd : HasDerivAt (OV.canonicalProduct x) (deriv (OV.canonicalProduct x) z) z :=
      ((OV.canonicalProduct_entire (summable_particle_sq a)) z).hasDerivAt
    change HasDerivAt (fun w => Complex.exp (c*w)) _ z at hExp
    change HasDerivAt (fun w => Complex.exp (c*w) * OV.canonicalProduct x w) _ z
    have h := hExp.mul hProd
    change HasDerivAt (fun w => Complex.exp (c*w) * OV.canonicalProduct x w) _ z at h
    convert h using 1
    rw [he]
    ring
  rw [hE.deriv]
  change (positiveEntire a z * (c + ∑' i, canonicalLogTerm (x i) z)) / positiveEntire a z = _
  rw [mul_div_cancel_left₀ _ hn]
  rfl

/-- In an enhanced state, the particle interaction is absolutely summable
at every index with a strictly positive particle. -/
theorem summable_interaction_of_positive (a : OmegaPlus) (i : ℕ)
    (hi : 0 < (particles a).val i) : Summable (interaction (particles a).val i) := by
  let x := (particles a).val
  have hx := (summable_particles a).tendsto_cofinite_zero
  have hd : Tendsto (fun j => x i - x j) cofinite (𝓝 (x i)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hx
  have hq : Tendsto (fun j => x i / (x i - x j)) cofinite (𝓝 1) := by
    have hc : Tendsto (fun _ : ℕ => x i) cofinite (𝓝 (x i)) := tendsto_const_nhds
    have hne : x i ≠ 0 := hi.ne'
    have he := hc.div hd hne
    rw [div_self hne] at he
    exact he
  have hb : ∀ᶠ j in cofinite, ‖x i / (x i - x j)‖ < 2 :=
    ((continuous_norm.tendsto (1 : ℝ)).comp hq).eventually_lt_const (by simp)
  apply ((summable_particles a).mul_left 2).of_norm_bounded_eventually
  filter_upwards [hb] with j hj
  change ‖interaction x i j‖ ≤ 2 * x j
  by_cases hji : j = i
  · simpa [interaction, hji] using mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) ((particles a).property.2 j)
  · rw [interaction, ite_eq_right hji, mul_div_right_comm, norm_mul,
      Real.norm_of_nonneg ((particles a).property.2 j)]
    exact mul_le_mul_of_nonneg_right hj.le ((particles a).property.2 j)

/-- Evaluation at the reciprocal of the omitted particle gives the
interaction in (128) with the initial excess mass kept explicitly. -/
theorem neg_half_omittedSquare_logDerivative_of_isolated (a : OmegaPlus) (i : ℕ)
    (hpos : 0 < (particles a).val i)
    (hsep : ∀ j ≠ i, (particles a).val j ≠ (particles a).val i) :
    let f (z : ℂ) := positiveEntire (omitParticle i a) z ^ 2
    let z := ((particles a).val i : ℂ)⁻¹;
    -(1/2:ℂ) * (deriv f z / f z) =
      (((gamma a : ℝ) - mass (particles a) + (∑' j, interaction (particles a).val i j) : ℝ) : ℂ) := by
  dsimp only
  let x := (particles a).val
  let u := x i
  let g := positiveEntire (omitParticle i a)
  let z : ℂ := (u : ℂ)⁻¹
  let f (w : ℂ) := g w ^ 2
  have hu : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hg : g z ≠ 0 := positiveEntire_omitParticle_ne_zero_of_isolated a i hpos hsep
  have hd : HasDerivAt g (deriv g z) z := ((differentiable_positiveEntire _) z).hasDerivAt
  have hSq := (hd.pow 2).deriv
  change deriv f z = _ at hSq
  change -(1/2:ℂ) * (deriv f z / f z) = _
  have hRatio : -(1/2:ℂ) * (deriv f z / f z) = -(deriv g z / g z) := by
    rw [hSq]
    change -(1/2:ℂ) * ((2:ℂ) * g z ^ (2-1) * deriv g z / g z ^ 2) = _
    norm_num only [Nat.reduceSub, pow_one]
    field_simp [hg]
  rw [hRatio, positiveEntire_logDerivative _ _ hg, gamma_omitParticle]
  let C (r : ℝ) : ℂ := canonicalLogTerm r z
  have hCi : C u = 0 := by simp [C, canonicalLogTerm, z, inv_mul_cancel₀ hu]
  let m (j : ℕ) := if j = i then 0 else x j
  have hCj (j : ℕ) : C (x j) = ((m j - interaction x i j : ℝ) : ℂ) := by
    by_cases hji : j = i
    · subst j
      simpa [interaction, m] using hCi
    · have hSub : (u : ℂ) - (x j : ℂ) ≠ 0 :=
        sub_ne_zero.mpr fun h => hsep j hji (Complex.ofReal_inj.mp h).symm
      simp only [interaction, m, ite_eq_right hji]
      push_cast
      change -z * (x j : ℂ)^2 / (1 - z * (x j : ℂ)) =
        (x j : ℂ) - (u : ℂ) * (x j : ℂ) / ((u : ℂ) - (x j : ℂ))
      have he : 1 - z * (x j : ℂ) = z * ((u : ℂ)-(x j : ℂ)) := by
        rw [mul_sub, show z * (u : ℂ) = 1 from inv_mul_cancel₀ hu]
      rw [he]
      have hz : z ≠ 0 := inv_ne_zero hu
      field_simp [hz, hSub]
      ring
  have hm : Summable m := (summable_particles a).of_nonneg_of_le
    (fun j => by change 0 ≤ if j = i then 0 else x j
                 split_ifs <;> first | rfl | exact (particles a).property.2 j)
    (fun j => by change (if j = i then 0 else x j) ≤ x j
                 split_ifs <;> first | rfl | exact (particles a).property.2 j)
  have hI : Summable (interaction x i) := summable_interaction_of_positive a i hpos
  have hMass : (∑' j, m j) = mass (particles a) - u := by
    have he := (summable_particles a).tsum_eq_add_tsum_ite i
    change mass (particles a) = u + ∑' j, m j at he
    linarith
  change -(-((gamma a : ℝ) - u : ℝ) + ∑' j, C ((particles (omitParticle i a)).val j)) = _
  rw [tsum_omitParticle_coordinates i a C hCi]
  rw [show (∑' j, C ((particles a).val j)) = ∑' j, ((m j - interaction x i j : ℝ) : ℂ) from tsum_congr hCj]
  rw [← Complex.ofReal_tsum, hm.tsum_sub hI, hMass]
  push_cast
  ring

/-- The omitted-particle identity for a strict enhanced state. -/
theorem neg_half_omittedSquare_logDerivative (a : OmegaPlus) (ha : IsStrict (particles a)) (i : ℕ) :
    let f (z : ℂ) := positiveEntire (omitParticle i a) z ^ 2
    let z := ((particles a).val i : ℂ)⁻¹;
    -(1/2:ℂ) * (deriv f z / f z) =
      (((gamma a : ℝ) - mass (particles a) + (∑' j, interaction (particles a).val i j) : ℝ) : ℂ) :=
  neg_half_omittedSquare_logDerivative_of_isolated a i (ha.2 i)
    (fun _ hji he => hji (ha.1.injective he))

/-- A strictly ordered row retains an isolated marked positive particle after padding. -/
theorem isolatedParticle_embedScaled {N : ℕ} (x : WFin N) (i : Fin N)
    (hS : StrictAnti x.val) (hpos : 0 < x.val i) :
    0 < (particles (embedScaled x)).val i.val ∧
      ∀ j ≠ i.val, (particles (embedScaled x)).val j ≠ (particles (embedScaled x)).val i.val := by
  have hi : pad x i.val = x.val i := dite_eq_left i.isLt
  change 0 < pad x i.val ∧ ∀ j ≠ i.val, pad x j ≠ pad x i.val
  rw [hi]
  refine ⟨hpos, fun j hji => ?_⟩
  by_cases hj : j < N
  · rw [pad, dite_eq_left hj]
    exact fun h => hji (congrArg Fin.val (hS.injective h))
  · simpa only [pad, dite_eq_right hj] using hpos.ne

/-- Zero padding preserves each finite row's interaction sum. -/
theorem tsum_interaction_pad_eq_sum {N : ℕ} (x : WFin N) (i : Fin N) :
    (∑' j, interaction (pad x) i.val j) = ∑ j, interaction x.val i j := by
  rw [tsum_eq_sum (s := range N), ← Fin.sum_univ_eq_sum_range]
  · apply sum_congr rfl
    intro j _
    simp only [interaction, pad, dite_eq_left j.isLt, dite_eq_left i.isLt, Fin.ext_iff]
  · intro j hj
    have hJ : ¬ j < N := fun hl => hj (mem_range.mpr hl)
    simp [interaction, pad, hJ]

/-- The same logarithmic derivative at an embedded finite row has no excess
mass and gives the finite interaction exactly. -/
theorem neg_half_finiteOmittedSquare_logDerivative {N : ℕ} (x : WFin (N+1)) (i : Fin (N+1))
    (hS : StrictAnti x.val) (hpos : 0 < x.val i) :
    let z := (x.val i : ℂ)⁻¹;
    -(1/2:ℂ) * (deriv (omittedCharacteristicSquare i x) z / omittedCharacteristicSquare i x z) =
      ((∑ j, interaction x.val i j : ℝ) : ℂ) := by
  dsimp only
  have hi : pad x i.val = x.val i := dite_eq_left i.isLt
  obtain ⟨hPos,hSep⟩ := isolatedParticle_embedScaled x i hS hpos
  have h := neg_half_omittedSquare_logDerivative_of_isolated (embedScaled x) i.val hPos hSep
  have hPoly : (fun z => positiveEntire (omitParticle i.val (embedScaled x)) z ^ 2) =
      omittedCharacteristicSquare i x := by
    rw [← embedScaled_omitFiniteParticle, positiveEntire_embedScaled]
    exact funext fun z => (omittedCharacteristicSquare_eq i x z).symm
  have hMass : mass (particles (embedScaled x)) = (gamma (embedScaled x) : ℝ) :=
    massIsExact_embedScaled x
  dsimp only at h
  have hEval (z : ℂ) : positiveEntire (omitParticle i.val (embedScaled x)) z ^ 2 =
      omittedCharacteristicSquare i x z := congrFun hPoly z
  rw [hPoly, hEval, hMass, sub_self, zero_add] at h
  change -(1/2:ℂ) * (deriv (omittedCharacteristicSquare i x) ((pad x i.val : ℂ)⁻¹) /
    omittedCharacteristicSquare i x ((pad x i.val : ℂ)⁻¹)) = ((∑' j, interaction (pad x) i.val j : ℝ) : ℂ) at h
  rwa [hi, tsum_interaction_pad_eq_sum] at h

/-- The finite interaction converges pointwise to the enhanced drift term of
(128) along convergent rows once the limiting particles are strict. -/
theorem tendsto_finiteInteraction_to_enhanced {N : ℕ → ℕ} {i : ℕ}
    (x : (n : ℕ) → WFin (N n+1)) (hi : ∀ n, i < N n+1) (a : OmegaPlus)
    (hx : Tendsto (fun n => embedScaled (x n)) atTop (𝓝 a)) (ha : IsStrict (particles a))
    (hStrict : ∀ᶠ n in atTop, StrictAnti (x n).val) :
    Tendsto (fun n => ∑ j, interaction (x n).val (⟨i,hi n⟩ : Fin (N n+1)) j)
      atTop (𝓝 ((gamma a : ℝ) - mass (particles a) + ∑' j, interaction (particles a).val i j)) := by
  have hCoord := (((continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)).tendsto a).comp hx
  have hPos : ∀ᶠ n in atTop, 0 < (x n).val ⟨i,hi n⟩ := by
    filter_upwards [hCoord.eventually_const_lt (ha.2 i)] with n hn
    change 0 < pad (x n) i at hn
    simpa only [pad, dite_eq_left (hi n)] using hn
  have h := (tendsto_omittedCharacteristic_logDerivative x hi a hx ha).const_mul (-(1/2:ℂ))
  rw [neg_half_omittedSquare_logDerivative a ha i] at h
  have he : (fun n => -(1/2:ℂ) * (deriv (omittedCharacteristicSquare ⟨i,hi n⟩ (x n))
      (((x n).val ⟨i,hi n⟩ : ℂ)⁻¹) / omittedCharacteristicSquare ⟨i,hi n⟩ (x n)
      (((x n).val ⟨i,hi n⟩ : ℂ)⁻¹))) =ᶠ[atTop]
      (fun n => ((∑ j, interaction (x n).val ⟨i,hi n⟩ j : ℝ) : ℂ)) := by
    filter_upwards [hStrict,hPos] with n hs hp
    exact neg_half_finiteOmittedSquare_logDerivative (x n) ⟨i,hi n⟩ hs hp
  have hReal := (Complex.continuous_re.tendsto _).comp (h.congr' he)
  simpa only [Function.comp_def, Complex.ofReal_re] using hReal

end ISDE
