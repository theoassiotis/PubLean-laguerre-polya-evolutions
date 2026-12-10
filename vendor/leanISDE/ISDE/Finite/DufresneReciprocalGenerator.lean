import ISDE.Finite.DufresneWishartFlux
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import CauchyMoments.CauchyEigenvalueEnsemble

/-! The reciprocal-coordinate generator in Rider–Valkó, arXiv:1409.1954v1,
Proposition 13. The coefficients use the physical half-speed clock of (108). -/

open Filter Finset
open scoped ContDiff Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

/-- Inversion acts coordinatewise before any choice of ordering. -/
noncomputable def reciprocalRow (p : Fin N → ℝ) : Fin N → ℝ := fun i => (p i)⁻¹

/-- Half of the isotropic complex inverse-eigenvalue drift in (45). -/
noncomputable def reciprocalPhysicalDrift (η : ℝ) (p : Fin N → ℝ) (i : Fin N) : ℝ :=
  -(p i)^2 / 2 + (η / 2 + 1) * p i +
    ∑ j ∈ univ.erase i, (p i)^2 / (p i - p j)

/-- The scalar interaction under coordinate inversion. -/
theorem interaction_reciprocalRow (p : Fin N → ℝ) (hp : ∀ i, p i ≠ 0)
    (i j : Fin N) (hij : j ≠ i) :
    interaction (reciprocalRow p) i j = -(p i - p j)⁻¹ := by
  rw [interaction, ite_eq_right hij]
  dsimp [reciprocalRow]
  by_cases he : p i = p j
  · simp [he]
  · field_simp [hp i, hp j, sub_ne_zero.mpr he]
    ring

/-- Itô's reciprocal correction and the original physical drift give
exactly the inverse-eigenvalue drift in the physical clock. -/
theorem reciprocalPhysicalDrift_eq (η : ℝ) (p : Fin N → ℝ)
    (hp : ∀ i, p i ≠ 0) (i : Fin N) :
    reciprocalPhysicalDrift η p i = p i - (p i)^2 *
      unscaledInteractingDrift η (reciprocalRow p) i := by
  have hsum : (∑ j, interaction (reciprocalRow p) i j) =
      - ∑ j ∈ univ.erase i, (p i - p j)⁻¹ := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [interaction, ite_true, add_zero]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    exact interaction_reciprocalRow p hp i j (ne_of_mem_erase hj)
  rw [unscaledInteractingDrift, hsum, reciprocalPhysicalDrift]
  dsimp [reciprocalRow]
  simp only [div_eq_mul_inv, ← mul_sum]
  field_simp [hp i]
  ring

private noncomputable def reciprocalDerivative (p : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i => (-(p i ^ 2)⁻¹) • ContinuousLinearMap.proj i

private theorem hasFDerivAt_reciprocalRow {p : Fin N → ℝ} (hp : ∀ i, p i ≠ 0) :
    HasFDerivAt reciprocalRow (reciprocalDerivative p) p := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact (hasDerivAt_inv (hp i)).comp_hasFDerivAt p (hasFDerivAt_apply (𝕜 := ℝ) i p)

private theorem reciprocalDerivative_single (p : Fin N → ℝ) (i : Fin N) :
    reciprocalDerivative p (Pi.single i 1) = (-(p i ^ 2)⁻¹) • Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [reciprocalDerivative, h]

/-- The first coordinate chain rule used by the inverse-eigenvalue generator. -/
theorem vectorPartial_comp_reciprocalRow {u : (Fin N → ℝ) → ℝ} {p : Fin N → ℝ}
    (hu : DifferentiableAt ℝ u (reciprocalRow p)) (hp : ∀ i, p i ≠ 0) (i : Fin N) :
    vectorPartial (u ∘ reciprocalRow) i p =
      -(p i ^ 2)⁻¹ * vectorPartial u i (reciprocalRow p) := by
  rw [vectorPartial, (hu.hasFDerivAt.comp p (hasFDerivAt_reciprocalRow hp)).fderiv,
    ContinuousLinearMap.comp_apply, reciprocalDerivative_single]
  simp [vectorPartial]

private theorem contDiffAt_reciprocalRow {p : Fin N → ℝ} (hp : ∀ i, p i ≠ 0)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n reciprocalRow p := by
  apply contDiffAt_pi.mpr
  intro i
  exact (contDiffAt_apply ℝ (fun _ : Fin N => ℝ) i p).inv (hp i)

private theorem vectorSecondPartial_eq_iterated_at {f : (Fin N → ℝ) → ℝ}
    {p : Fin N → ℝ} (hf : ContDiffAt ℝ 2 f p) (i j : Fin N) :
    vectorSecondPartial f i j p = vectorPartial (vectorPartial f j) i p := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j 1) p)).fderiv
  unfold vectorPartial vectorSecondPartial
  rw [h]
  simp

/-- The diagonal second derivative under coordinate inversion. -/
theorem vectorSecondPartial_comp_reciprocalRow {u : (Fin N → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) {p : Fin N → ℝ} (hp : ∀ i, p i ≠ 0) (i : Fin N) :
    vectorSecondPartial (u ∘ reciprocalRow) i i p =
      (p i ^ 4)⁻¹ * vectorSecondPartial u i i (reciprocalRow p) +
        2 * (p i ^ 3)⁻¹ * vectorPartial u i (reciprocalRow p) := by
  have hr : ContDiffAt ℝ 2 reciprocalRow p := contDiffAt_reciprocalRow hp
  rw [vectorSecondPartial_eq_iterated_at (hu.contDiffAt.comp p hr)]
  let g (y : Fin N → ℝ) := -(y i ^ 2)⁻¹ * vectorPartial u i (reciprocalRow y)
  have hEq : vectorPartial (u ∘ reciprocalRow) i =ᶠ[𝓝 p] g := by
    have hne : ∀ᶠ y in 𝓝 p, ∀ j, y j ≠ 0 := by
      have hOpen : IsOpen {y : Fin N → ℝ | ∀ j, y j ≠ 0} := by
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (continuous_apply j) continuous_const
      exact hOpen.mem_nhds hp
    filter_upwards [hne] with y hy
    exact vectorPartial_comp_reciprocalRow ((hu.differentiable (by norm_num)).differentiableAt) hy i
  change fderiv ℝ (vectorPartial (u ∘ reciprocalRow) i) p (Pi.single i 1) = _
  rw [hEq.fderiv_eq]
  have hc : HasFDerivAt (fun y : Fin N → ℝ => -(y i ^ 2)⁻¹)
      ((2 / (p i)^3) • (ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ)) p := by
    have h₁ := ((hasFDerivAt_apply (𝕜 := ℝ) i p).pow 2)
    have h₂ := ((hasDerivAt_inv (pow_ne_zero 2 (hp i))).comp_hasFDerivAt p h₁).neg
    have hcoef :
        (-(-((p i ^ 2) ^ 2)⁻¹ • (2 • p i ^ (2 - 1)) •
          (ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ))) =
        (2 / p i ^ 3) • ContinuousLinearMap.proj i := by
      ext v
      simp only [neg_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      field_simp [hp i]
      ring
    rw [hcoef] at h₂
    exact h₂
  have hdu : ContDiff ℝ 1 (vectorPartial u i) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hg := hc.mul (((hdu.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp p
    (hasFDerivAt_reciprocalRow hp))
  change HasFDerivAt g _ p at hg
  rw [hg.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, Pi.single_eq_same,
    smul_eq_mul, reciprocalDerivative_single, map_smul]
  change _ = _
  rw [← vectorPartial, ← vectorSecondPartial_eq_iterated N u hu]
  dsimp [g]
  field_simp

/-- The inverse eigenvalue generator in the physical half-speed clock. -/
noncomputable def reciprocalPhysicalGenerator (η : ℝ) (f : (Fin N → ℝ) → ℝ)
    (p : Fin N → ℝ) : ℝ :=
  ∑ i, ((p i)^2 / 2 * vectorSecondPartial f i i p +
    reciprocalPhysicalDrift η p i * vectorPartial f i p)

/-- Coordinate inversion transports the inverse-eigenvalue generator to
exactly the physical generator in (79). -/
theorem reciprocalPhysicalGenerator_comp_reciprocalRow (η : ℝ)
    {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (p : Fin N → ℝ)
    (hp : ∀ i, p i ≠ 0) :
    reciprocalPhysicalGenerator η (u ∘ reciprocalRow) p =
      unscaledInteractingGenerator η u (reciprocalRow p) := by
  unfold reciprocalPhysicalGenerator unscaledInteractingGenerator
  apply sum_congr rfl
  intro i _
  rw [vectorSecondPartial_comp_reciprocalRow hu hp,
    vectorPartial_comp_reciprocalRow ((hu.differentiable (by norm_num)).differentiableAt) hp,
    reciprocalPhysicalDrift_eq η p hp,
    ← endpoint_vectorPartial_line N u (reciprocalRow p) i
      ((hu.differentiable (by norm_num)).differentiableAt),
    ← endpoint_vectorSecondPartial_line N u hu]
  dsimp [reciprocalRow]
  field_simp [hp i]
  ring

/-- The reciprocal expression agrees with the checked symmetric generator
on the positive distinct-coordinate locus, with no chamber-order convention. -/
theorem reciprocalPhysicalGenerator_eq_symmetricGeneratorExtension (η : ℝ)
    {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (p : Fin N → ℝ) (hp : ∀ i, p i ≠ 0) (hDistinct : Function.Injective p) :
    reciprocalPhysicalGenerator η (u ∘ reciprocalRow) p =
      symmetricGeneratorExtension η u (reciprocalRow p) := by
  rw [reciprocalPhysicalGenerator_comp_reciprocalRow η hu p hp,
    symmetricGeneratorExtension_eq_unscaledInteractingGenerator η u hu huS]
  intro i j hij
  exact hDistinct (inv_injective hij)

/-- Rider–Valkó's drift (45) at β=2 is twice the physical reciprocal drift,
with μ=(η+N)/2. -/
theorem riderValko_complex_drift_eq_twice (η : ℝ) (p : Fin N → ℝ)
    (hDistinct : Function.Injective p) (i : Fin N) :
    -(p i)^2 + (η + (N : ℝ) + 1) * p i +
      p i * ∑ j ∈ univ.erase i, (p i + p j) / (p i - p j) =
        2 * reciprocalPhysicalDrift η p i := by
  have hterm (j : Fin N) (hj : j ∈ univ.erase i) :
      (p i + p j) / (p i - p j) = 2 * p i / (p i - p j) - 1 := by
    field_simp [sub_ne_zero.mpr (hDistinct.ne (ne_of_mem_erase hj).symm)]
    ring
  have hs : (∑ j ∈ univ.erase i, (p i + p j) / (p i - p j)) =
      ∑ j ∈ univ.erase i, (2 * p i / (p i - p j) - 1) :=
    sum_congr rfl hterm
  rw [hs, sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin]
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hc : ((N-1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  simp only [nsmul_eq_mul, mul_one, hc, reciprocalPhysicalDrift]
  simp only [div_eq_mul_inv, ← mul_sum]
  ring

private theorem squared_descendingVandermonde_eq (p : Fin N → ℝ) :
    Approximation.descendingVandermonde p ^ 2 = CauchyMoments.eigenvalueVandermonde p ^ 2 := by
  rw [Approximation.descendingVandermonde_eq_product, CauchyMoments.eigenvalueVandermonde]
  rw [← prod_pow, ← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← prod_pow, ← prod_pow]
  apply prod_congr rfl
  intro j _
  ring

private theorem hasDerivAt_wishartBodyFactor (η t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s ^ η * Real.exp (-s))
      ((η / t - 1) * (t ^ η * Real.exp (-t))) t := by
  have h := (Real.hasDerivAt_rpow_const (p := η) (Or.inl ht.ne')).mul
    ((hasDerivAt_id t).neg.exp)
  simp only [Pi.neg_apply, id_eq] at h
  convert h using 1
  rw [Real.rpow_sub_one ht.ne']
  field_simp
  ring

private theorem hasDerivAt_wishartBody_coordinate (η : ℝ) (p : Fin N → ℝ)
    (hp : ∀ j, 0 < p j) (i : Fin N) :
    HasDerivAt (fun t => ∏ j, (Function.update p i t j) ^ η * Real.exp (-(Function.update p i t j)))
      ((η / p i - 1) * ∏ j, (p j)^η * Real.exp (-(p j))) (p i) := by
  let a (j : Fin N) := (p j)^η * Real.exp (-(p j))
  let d (j : Fin N) := if j = i then (η / p i - 1) * a i else 0
  have h (j : Fin N) (_ : j ∈ univ) :
      HasDerivAt (fun t => (Function.update p i t j)^η * Real.exp (-(Function.update p i t j)))
        (d j) (p i) := by
    by_cases hji : j = i
    · subst j
      simpa [d, a] using hasDerivAt_wishartBodyFactor η (p i) (hp i)
    · simpa [d, hji, Function.update_of_ne hji] using hasDerivAt_const (p i) (a j)
  have hProd := HasDerivAt.fun_finsetProd h
  simp only [Function.update_eq_self] at hProd
  convert hProd using 1
  rw [sum_eq_single i]
  · simp only [d, ite_true, a, smul_eq_mul]
    have he := congrArg (fun z : ℝ => (η / p i - 1) * z)
      (Finset.prod_erase_mul univ (fun j => (p j)^η * Real.exp (-(p j))) (mem_univ i)).symm
    simpa only [mul_assoc, mul_comm, mul_left_comm] using he
  · intro j _ hji
    simp [d, hji]
  · intro hi
    exact (hi (mem_univ i)).elim

/-- The admissible negative-drift range in Corollary 10 is exactly the
source parameter range of Proposition 3.14. -/
theorem riderValko_admissibility_iff (η : ℝ) (N : ℕ) :
    ((N : ℝ) - 1 < 2 * ((η + (N : ℝ)) / 2)) ↔ -1 < η := by
  constructor <;> intro h <;> linarith

/-- The full β=2 operator of (45) is twice the physical reciprocal
operator, with μ=(η+N)/2. -/
theorem riderValko_complex_generator_eq_twice (η : ℝ) (f : (Fin N → ℝ) → ℝ)
    (p : Fin N → ℝ) (hDistinct : Function.Injective p) :
    (∑ i, ((p i)^2 * vectorSecondPartial f i i p +
      (-(p i)^2 + (2 * ((η + (N : ℝ)) / 2) + 1) * p i +
        p i * ∑ j ∈ univ.erase i, (p i + p j) / (p i - p j)) * vectorPartial f i p)) =
      2 * reciprocalPhysicalGenerator η f p := by
  have hparam : 2 * ((η + (N : ℝ)) / 2) = η + (N : ℝ) := by ring
  simp_rw [hparam, riderValko_complex_drift_eq_twice η p hDistinct]
  unfold reciprocalPhysicalGenerator
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- The coordinate divergence coefficient for the complex Wishart
weight in the physical half-speed clock. -/
theorem deriv_wishartWeight_diffusion (η : ℝ) (p : Fin N → ℝ)
    (hp : ∀ i, 0 < p i) (hDistinct : Function.Injective p) (i : Fin N) :
    deriv (fun t =>
      (t^2 / 2) * ((∏ j, (Function.update p i t j)^η * Real.exp (-(Function.update p i t j))) *
        CauchyMoments.eigenvalueVandermonde (Function.update p i t)^2)) (p i) =
      reciprocalPhysicalDrift η p i *
        ((∏ j, (p j)^η * Real.exp (-(p j))) * CauchyMoments.eigenvalueVandermonde p ^ 2) := by
  let B (q : Fin N → ℝ) := ∏ j, (q j)^η * Real.exp (-(q j))
  let D := Approximation.descendingVandermonde (K := N)
  have hD : HasDerivAt (fun t => D (Function.update p i t))
      (D p * ∑ j ∈ univ.erase i, (p i - p j)⁻¹) (p i) := by
    have hc := (Approximation.contDiff_descendingVandermonde.comp (contDiff_update_coordinate p i))
    rw [← deriv_descendingVandermonde_coordinate p hDistinct i]
    exact ((hc.differentiable (by norm_num)) (p i)).hasDerivAt
  have hB := hasDerivAt_wishartBody_coordinate η p hp i
  have hA := ((hasDerivAt_id (p i)).pow 2).div_const 2
  have h := (hA.mul (hB.mul (hD.pow 2))).deriv
  simp only [Function.update_eq_self, Pi.mul_apply, Pi.pow_apply, id_eq] at h
  simp only [← squared_descendingVandermonde_eq]
  change deriv (fun t => t^2/2 * (B (Function.update p i t) * D (Function.update p i t)^2)) (p i) = _ at h
  change deriv (fun t => t^2/2 * (B (Function.update p i t) * D (Function.update p i t)^2)) (p i) =
    reciprocalPhysicalDrift η p i * (B p * D p ^ 2)
  rw [h]
  simp only [reciprocalPhysicalDrift, div_eq_mul_inv, ← mul_sum]
  dsimp [B, D]
  field_simp [ (hp i).ne']
  ring

private theorem hasDerivAt_wishartWeight_coordinate (η : ℝ) (p : Fin N → ℝ)
    (hp : ∀ j, 0 < p j) (hDistinct : Function.Injective p) (i : Fin N) :
    HasDerivAt (fun t => dufresneWishartWeight η (Function.update p i t))
      (dufresneWishartWeight η p * (η / p i - 1 +
        2 * ∑ j ∈ univ.erase i, (p i - p j)⁻¹)) (p i) := by
  let D := Approximation.descendingVandermonde (K := N)
  have hD : HasDerivAt (fun t => D (Function.update p i t))
      (D p * ∑ j ∈ univ.erase i, (p i - p j)⁻¹) (p i) := by
    have hc := (Approximation.contDiff_descendingVandermonde.comp (contDiff_update_coordinate p i))
    rw [← deriv_descendingVandermonde_coordinate p hDistinct i]
    exact ((hc.differentiable (by norm_num)) (p i)).hasDerivAt
  have h := (hasDerivAt_wishartBody_coordinate η p hp i).mul (hD.pow 2)
  simp only [Function.update_eq_self] at h
  simp only [dufresneWishartWeight, ← squared_descendingVandermonde_eq]
  convert h using 1
  simp only [D, Pi.pow_apply, Function.update_eq_self]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The flux derivative, with all singular terms isolated in the gap sum. -/
theorem vectorPartial_dufresneWishartFlux {u : (Fin N → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (η : ℝ) (p : Fin N → ℝ)
    (hp : ∀ i, 0 < p i) (hDistinct : Function.Injective p) (i : Fin N) :
    vectorPartial (dufresneWishartFlux η u i) i p =
      dufresneWishartWeight η p *
        (((p i)⁻¹)^2 / 2 * vectorSecondPartial u i i (reciprocalRow p) +
          (1 / 2 - (η / 2) * (p i)⁻¹) * vectorPartial u i (reciprocalRow p)) -
        (∑ j ∈ univ.erase i, dufresneWishartWeight η p / (p i - p j)) *
          vectorPartial u i (reciprocalRow p) := by
  have hp' : ∀ j, p j ≠ 0 := fun j => (hp j).ne'
  have hdu : ContDiff ℝ 1 (vectorPartial u i) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hComp := ((hdu.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp p
    (hasFDerivAt_reciprocalRow hp')
  have hC := hComp.comp_hasDerivAt_of_eq (p i) (hasDerivAt_update p i (p i))
    (by simp)
  have hV : HasDerivAt (fun t => vectorPartial u i (reciprocalRow (Function.update p i t)))
      (-(p i ^ 2)⁻¹ * vectorSecondPartial u i i (reciprocalRow p)) (p i) := by
    have hE : fderiv ℝ (vectorPartial u i) (reciprocalRow p) (Pi.single i 1) =
        vectorSecondPartial u i i (reciprocalRow p) :=
      (vectorSecondPartial_eq_iterated N u hu i i (reciprocalRow p)).symm
    convert hC using 1 <;> try rfl
    simp only [ContinuousLinearMap.comp_apply, reciprocalDerivative_single, map_smul, smul_eq_mul, hE]
  have h := (((hasDerivAt_wishartWeight_coordinate η p hp hDistinct i).const_mul (-(1 / 2 : ℝ))).mul hV).deriv
  simp only [Function.update_eq_self] at h
  rw [endpoint_vectorPartial_line N _ p i
    (differentiableAt_dufresneWishartFlux hu η i hp)]
  change deriv (fun t => -(1/2:ℝ) * dufresneWishartWeight η (Function.update p i t) *
    vectorPartial u i (reciprocalRow (Function.update p i t))) (p i) = _
  change deriv (fun t => -(1/2:ℝ) * dufresneWishartWeight η (Function.update p i t) *
    vectorPartial u i (reciprocalRow (Function.update p i t))) (p i) = _ at h
  rw [h]
  simp only [div_eq_mul_inv, ← mul_sum]
  field_simp [hp' i]
  ring

/-- Summing the coordinate flux derivatives gives the physical symmetric
operator multiplied by the inverse-coordinate Wishart weight. -/
theorem sum_vectorPartial_dufresneWishartFlux {u : (Fin N → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (η : ℝ) (p : Fin N → ℝ) (hp : ∀ i, 0 < p i) (hDistinct : Function.Injective p) :
    (∑ i, vectorPartial (dufresneWishartFlux η u i) i p) =
      dufresneWishartWeight η p * symmetricGeneratorExtension η u (reciprocalRow p) := by
  rw [← reciprocalPhysicalGenerator_eq_symmetricGeneratorExtension η hu huS p
    (fun i => (hp i).ne') hDistinct]
  unfold reciprocalPhysicalGenerator
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [vectorPartial_dufresneWishartFlux hu η p hp hDistinct i,
    vectorPartial_comp_reciprocalRow ((hu.differentiable (by norm_num)).differentiableAt)
      (fun j => (hp j).ne'), vectorSecondPartial_comp_reciprocalRow hu (fun j => (hp j).ne'),
    reciprocalPhysicalDrift]
  simp only [div_eq_mul_inv, ← mul_sum]
  field_simp [(hp i).ne']
  ring

end ISDE.Finite
