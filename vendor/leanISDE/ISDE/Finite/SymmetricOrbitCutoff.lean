import ISDE.Finite.SymmetricC2GraphMollification
import ISDE.Finite.SymmetricOrbitRadialCutoff

/-! The smooth symmetric cutoff in graph norm for the finite positive
generator of Proposition 3.7. -/

open Filter Function Finset MeasureTheory Set Topology
open scoped ContDiff Topology ZeroAtInfty

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

private theorem ae_injective_row : ∀ᵐ z : Fin N → ℝ ∂volume, Function.Injective z := by
  rw [volume_pi]
  exact InterlacingDiffusions.ae_injective_tuple volume N

/-- The closed-chamber generator product identity, including at ties. -/
theorem symmetricGeneratorExtension_mul (η : ℝ)
    {u v : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (hvS : ∀ (σ : Equiv.Perm (Fin N)) z, v (z ∘ σ) = v z) (z : Fin N → ℝ) :
    symmetricGeneratorExtension η (fun z => u z * v z) z =
      u z * symmetricGeneratorExtension η v z +
        v z * symmetricGeneratorExtension η u z +
        ∑ i, (z i * vectorPartial u i z) * (z i * vectorPartial v i z) := by
  have huvS (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) :
      u (y ∘ σ) * v (y ∘ σ) = u y * v y := by rw [huS, hvS]
  have h₁ := continuous_symmetricGeneratorExtension η _ (hu.mul hv)
  have h₂ : Continuous (fun z => u z * symmetricGeneratorExtension η v z +
        v z * symmetricGeneratorExtension η u z +
        ∑ i, (z i * vectorPartial u i z) * (z i * vectorPartial v i z)) :=
    ((hu.continuous.mul (continuous_symmetricGeneratorExtension η v hv)).add
      (hv.continuous.mul (continuous_symmetricGeneratorExtension η u hu))).add
      (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).mul (vectorPartial_continuous u hu i)).mul
          ((continuous_apply i).mul (vectorPartial_continuous v hv i)))
  apply congrFun (Measure.eq_of_ae_eq (μ := volume) ?_ h₁ h₂) z
  filter_upwards [ae_injective_row (N := N)] with x hx
  rw [symmetricGeneratorExtension_eq_unscaledInteractingGenerator η _ (hu.mul hv) huvS x hx,
    symmetricGeneratorExtension_eq_unscaledInteractingGenerator η v hv hvS x hx,
    symmetricGeneratorExtension_eq_unscaledInteractingGenerator η u hu huS x hx]
  simp only [unscaledInteractingGenerator, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let a := fun y : ℝ => u (Function.update x i y)
  let b := fun y : ℝ => v (Function.update x i y)
  have ha : ContDiff ℝ 2 a := hu.comp ((contDiff_update_coordinate x i).of_le (by simp))
  have hb : ContDiff ℝ 2 b := hv.comp ((contDiff_update_coordinate x i).of_le (by simp))
  have h11 := iteratedDeriv_fun_mul (n := 1) (x := x i)
    (ha.contDiffAt.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
    (hb.contDiffAt.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
  have h12 := iteratedDeriv_fun_mul (n := 2) (x := x i)
    (ha.contDiffAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ 2))
    (hb.contDiffAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ 2))
  rw [endpoint_vectorPartial_line N u x i (hu.differentiable (by simp) x),
    endpoint_vectorPartial_line N v x i (hv.differentiable (by simp) x)]
  change (x i)^2/2 * iteratedDeriv 2 (fun y => a y * b y) (x i) +
    unscaledInteractingDrift η x i * deriv (fun y => a y * b y) (x i) = _
  rw [← iteratedDeriv_one (f := fun y => a y * b y), h11, h12]
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, a, b]
  ring

private noncomputable def rowDilation (r : ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  r • ContinuousLinearMap.id ℝ (Fin N → ℝ)

private theorem rowDilation_apply (r : ℝ) (z : Fin N → ℝ) : rowDilation r z = r • z := rfl

private theorem vectorPartial_comp_rowDilation {u : (Fin N → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (r : ℝ) (i : Fin N) (z : Fin N → ℝ) :
    vectorPartial (u ∘ rowDilation r) i z = r * vectorPartial u i (r • z) := by
  have hd := (((hu.differentiable (by simp) (rowDilation r z)).hasFDerivAt).comp z
    (rowDilation r).hasFDerivAt).fderiv
  rw [vectorPartial, hd, ContinuousLinearMap.comp_apply, rowDilation_apply,
    rowDilation_apply, map_smul, smul_eq_mul, vectorPartial]

private theorem vectorSecondPartial_comp_rowDilation {u : (Fin N → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (r : ℝ) (i j : Fin N) (z : Fin N → ℝ) :
    vectorSecondPartial (u ∘ rowDilation r) i j z =
      r^2 * vectorSecondPartial u i j (r • z) := by
  rw [vectorSecondPartial, secondFDeriv_comp hu.contDiffAt (rowDilation r).contDiff.contDiffAt]
  have he : fderiv ℝ (fderiv ℝ (rowDilation r : (Fin N → ℝ) → (Fin N → ℝ))) z = 0 := by
    rw [show fderiv ℝ (rowDilation r : (Fin N → ℝ) → (Fin N → ℝ)) = fun _ => rowDilation r
      from funext fun _ => (rowDilation r).fderiv]
    exact (hasFDerivAt_const (rowDilation r : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) z).fderiv
  simp only [ContinuousLinearMap.fderiv, he, zero_apply, map_zero, add_zero, rowDilation_apply,
    map_smul, _root_.smul_apply, smul_eq_mul, vectorSecondPartial]
  ring

private theorem interaction_smul_row (r : ℝ) (hr : r ≠ 0) (z : Fin N → ℝ) (i j : Fin N) :
    interaction (r • z) i j = r * interaction z i j := by
  by_cases hij : j = i
  · simp [interaction, hij]
  simp only [interaction, ite_eq_right hij, Pi.smul_apply, smul_eq_mul]
  rw [← mul_sub]
  by_cases hΔ : z i - z j = 0
  · simp [hΔ]
  field_simp

private theorem drift_smul_row (η r : ℝ) (hr : r ≠ 0) (z : Fin N → ℝ) (i : Fin N) :
    unscaledInteractingDrift η (r • z) i =
      r * unscaledInteractingDrift η z i + (1 - r) / 2 := by
  simp only [unscaledInteractingDrift, Pi.smul_apply, smul_eq_mul,
    interaction_smul_row r hr, ← Finset.mul_sum]
  ring

/-- Nonzero dilation leaves the homogeneous terms invariant and turns the
constant immigration coefficient from one half into r over two. -/
theorem symmetricGeneratorExtension_comp_rowDilation (η : ℝ)
    {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (r : ℝ) (hr : r ≠ 0) (z : Fin N → ℝ) :
    symmetricGeneratorExtension η (fun y => u (r • y)) z =
      symmetricGeneratorExtension η u (r • z) +
        ((r - 1) / 2) * ∑ i, vectorPartial u i (r • z) := by
  change symmetricGeneratorExtension η (u ∘ rowDilation r) z = _
  have hrU : ContDiff ℝ 2 (u ∘ rowDilation r) := hu.comp (rowDilation r).contDiff
  have hrUS (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) :
      (u ∘ rowDilation r) (y ∘ σ) = (u ∘ rowDilation r) y := by
    change u ((r • y) ∘ σ) = u (r • y)
    exact huS σ _
  have h₁ := continuous_symmetricGeneratorExtension η _ hrU
  have h₂ : Continuous (fun z => symmetricGeneratorExtension η u (r • z) +
      ((r - 1) / 2) * ∑ i, vectorPartial u i (r • z)) :=
    ((continuous_symmetricGeneratorExtension η u hu).comp (continuous_const_smul r)).add
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (vectorPartial_continuous _ hu i).comp (continuous_const_smul r)))
  apply congrFun (Measure.eq_of_ae_eq (μ := volume) ?_ h₁ h₂) z
  filter_upwards [ae_injective_row (N := N)] with x hx
  have hxr : Function.Injective (r • x) := by
    intro i j h
    exact hx (mul_left_cancel₀ hr h)
  rw [symmetricGeneratorExtension_eq_unscaledInteractingGenerator η _ hrU hrUS x hx,
    symmetricGeneratorExtension_eq_unscaledInteractingGenerator η u hu huS _ hxr]
  unfold unscaledInteractingGenerator
  simp_rw [← endpoint_vectorPartial_line N _ _ _ ((hrU.differentiable (by simp)).differentiableAt),
    ← endpoint_vectorSecondPartial_line N _ hrU,
    ← endpoint_vectorPartial_line N _ _ _ ((hu.differentiable (by simp)).differentiableAt),
    ← endpoint_vectorSecondPartial_line N _ hu, vectorPartial_comp_rowDilation hu,
    vectorSecondPartial_comp_rowDilation hu, drift_smul_row η r hr, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring


private theorem hasCompactSupport_vectorPartial {f : (Fin N → ℝ) → ℝ}
    (hK : HasCompactSupport f) (i : Fin N) : HasCompactSupport (vectorPartial f i) := by
  apply hK.mono'
  intro x hx
  by_contra hn
  exact hx (by simp [vectorPartial, fderiv_of_notMem_tsupport ℝ hn])

private theorem exists_orbitRadialCutoff_uniform_bounds (η : ℝ) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ z : Fin N → ℝ,
      ‖symmetricGeneratorExtension η (orbitRadialCutoff r) z‖ ≤ B ∧
      ∀ i, ‖z i * vectorPartial (orbitRadialCutoff r) i z‖ ≤ B := by
  let χ : (Fin N → ℝ) → ℝ := orbitRadialCutoff 1
  have hχ : ContDiff ℝ 2 χ := (contDiff_orbitRadialCutoff 1).of_le (by simp)
  have hχK : HasCompactSupport χ := hasCompactSupport_orbitRadialCutoff one_ne_zero
  have hχS := orbitRadialCutoff_symmetric (N := N) 1
  obtain ⟨A,hA⟩ := (hasCompactSupport_symmetricGeneratorExtension η χ hχ hχS hχK).exists_bound_of_continuous
    (continuous_symmetricGeneratorExtension η χ hχ)
  choose D hD using fun i =>
    (hasCompactSupport_vectorPartial hχK i).exists_bound_of_continuous (vectorPartial_continuous χ hχ i)
  have hex (i : Fin N) : ∃ E : ℝ, ∀ x : Fin N → ℝ, ‖x i * vectorPartial χ i x‖ ≤ E := by
    have hk : HasCompactSupport (fun x : Fin N → ℝ => x i * vectorPartial χ i x) :=
      (hasCompactSupport_vectorPartial hχK i).mul_left
    exact hk.exists_bound_of_continuous ((continuous_apply i).mul (vectorPartial_continuous χ hχ i))
  choose E hE using hex
  let B := max A 0 + (∑ i, max (D i) 0) + ∑ i, max (E i) 0
  have hDpos : 0 ≤ ∑ i : Fin N, max (D i) 0 := sum_nonneg fun _ _ => le_max_right _ _
  have hEpos : 0 ≤ ∑ i : Fin N, max (E i) 0 := sum_nonneg fun _ _ => le_max_right _ _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,fun r hr hr₁ z => ?_⟩
  have hχr : orbitRadialCutoff r = χ ∘ rowDilation r := by
    funext x
    exact orbitRadialCutoff_eq_dilation r x
  constructor
  · rw [hχr]
    change ‖symmetricGeneratorExtension η (fun z => χ (r • z)) z‖ ≤ _
    rw [symmetricGeneratorExtension_comp_rowDilation η hχ hχS r hr.ne']
    have hcoeff : ‖(r - 1) / 2‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hsum : ‖∑ i, vectorPartial χ i (r • z)‖ ≤ ∑ i, max (D i) 0 :=
      (norm_sum_le _ _).trans (sum_le_sum fun i _ => (hD i _).trans (le_max_left _ _))
    calc
      _ ≤ ‖symmetricGeneratorExtension η χ (r • z)‖ +
          ‖(r - 1) / 2 * ∑ i, vectorPartial χ i (r • z)‖ := norm_add_le _ _
      _ ≤ max A 0 + ∑ i, max (D i) 0 := by
        rw [norm_mul]
        exact add_le_add ((hA _).trans (le_max_left _ _))
          ((mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans hsum)
      _ ≤ B := by dsimp [B]; exact le_add_of_nonneg_right hEpos
  · intro i
    rw [hχr, vectorPartial_comp_rowDilation hχ]
    have he : z i * (r * vectorPartial χ i (r • z)) = (r • z) i * vectorPartial χ i (r • z) := by
      change z i * (r * _) = (r * z i) * _
      ring
    rw [he]
    calc
      _ ≤ max (E i) 0 := (hE i _).trans (le_max_left _ _)
      _ ≤ ∑ i, max (E i) 0 := single_le_sum (fun _ _ => le_max_right _ _) (mem_univ _)
      _ ≤ B := by
        dsimp [B]
        exact le_add_of_nonneg_left (add_nonneg (le_max_right _ _) hDpos)

private theorem exists_orbit_cutoff_C2_approximation (η : ℝ)
    {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) y, u (y ∘ σ) = u y)
    (v g : C₀(WFin N, ℝ)) (hv : ∀ z, v z = u z.val)
    (hg : ∀ z, g z = symmetricGeneratorExtension η u z.val)
    (hD : ∀ i, Tendsto (fun z : WFin N => z.val i * vectorPartial u i z.val) (cocompact _) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : (Fin N → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
        (hfS : ∀ (σ : Equiv.Perm (Fin N)) y, f (y ∘ σ) = f y) (hfK : HasCompactSupport f),
      ‖finiteSymmetricTestC0 f hf.continuous hfK - v‖ < ε ∧
      ‖symmetricGeneratorC0 η f hf hfS hfK - g‖ < ε := by
  obtain ⟨B,hB,hbound⟩ := exists_orbitRadialCutoff_uniform_bounds η N
  let C := 1 + B + (N : ℝ) * B
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hB]
  let δ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδC : δ * C = ε / 2 := by dsimp [δ]; field_simp
  have hsmall {F : WFin N → ℝ} (hF : Tendsto F (cocompact _) (𝓝 0)) :
      ∀ᶠ x in cocompact (WFin N), ‖F x‖ < δ := by
    simpa only [Metric.mem_ball, dist_zero_right] using hF.eventually (Metric.ball_mem_nhds 0 hδ)
  have hT : ∀ᶠ z in cocompact (WFin N), ‖v z‖ < δ ∧ ‖g z‖ < δ ∧
      ∀ i, ‖z.val i * vectorPartial u i z.val‖ < δ :=
    (hsmall (zero_at_infty v)).and ((hsmall (zero_at_infty g)).and (eventually_all.mpr fun i => hsmall (hD i)))
  obtain ⟨K,hK,hKsub⟩ := mem_cocompact.mp hT
  let Q (z : WFin N) : ℝ := ∑ i, (z.val i)^2
  have hQ : Continuous Q := continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp continuous_subtype_val).pow 2)
  obtain ⟨A,hA⟩ := hK.bddAbove_image hQ.continuousOn
  let r := (max A 0 + 1)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [le_max_right A 0])
  let χ : (Fin N → ℝ) → ℝ := orbitRadialCutoff r
  have hχ : ContDiff ℝ 2 χ := (contDiff_orbitRadialCutoff r).of_le (by simp)
  have hχS (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ) : χ (z ∘ σ) = χ z :=
    orbitRadialCutoff_symmetric r σ z
  have hχK : HasCompactSupport χ := hasCompactSupport_orbitRadialCutoff hr.ne'
  let f (y : Fin N → ℝ) := χ y * u y
  have hf : ContDiff ℝ 2 f := hχ.mul hu
  have hfS (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) : f (y ∘ σ) = f y := by
    change χ (y ∘ σ) * u (y ∘ σ) = χ y * u y
    rw [hχS, huS]
  have hfK : HasCompactSupport f := hχK.mul_right
  let V := finiteSymmetricTestC0 f hf.continuous hfK
  let G := symmetricGeneratorC0 η f hf hfS hfK
  have hInner (z : WFin N) (hz : z ∈ K) : χ =ᶠ[𝓝 z.val] (fun _ => 1) := by
    apply orbitRadialCutoff_eventuallyEq_one
    have hA' : Q z ≤ max A 0 := (hA (mem_image_of_mem _ hz)).trans (le_max_left _ _)
    have hqz : 0 ≤ Q z := sum_nonneg fun _ _ => sq_nonneg _
    calc
      ∑ i, (r * z.val i)^2 = r^2 * Q z := by
        dsimp only [Q]
        rw [Finset.mul_sum]
        simp only [mul_pow]
      _ ≤ r * Q z := mul_le_mul_of_nonneg_right (by nlinarith) hqz
      _ ≤ r * max A 0 := mul_le_mul_of_nonneg_left hA' hr.le
      _ < 1 := by
        dsimp only [r]
        rw [inv_mul_eq_div]
        exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  have hLoc (z : WFin N) (hz : z ∈ K) : f =ᶠ[𝓝 z.val] u := by
    filter_upwards [hInner z hz] with y hy
    simp [f,hy]
  have hχbound (z : WFin N) : ‖χ z.val - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (orbitRadialCutoff_le_one r z.val))]
    linarith [orbitRadialCutoff_nonneg r z.val]
  have hVerr : ‖V - v‖ ≤ ε / 2 := by
    apply finiteChamberC0_norm_le_of_pointwise (ε/2) (by positivity)
    intro z
    change ‖f z.val - v z‖ ≤ ε/2
    rw [hv]
    by_cases hz : z ∈ K
    · rw [(hLoc z hz).eq_of_nhds, sub_self, norm_zero]
      positivity
    · have hv0 : ‖u z.val‖ ≤ δ := by
        rw [← hv]
        exact (hKsub (show z ∈ Kᶜ from hz)).1.le
      have hD := mul_le_mul (hχbound z) hv0 (norm_nonneg _) zero_le_one
      have hδ' : δ ≤ ε/2 := by
        rw [← hδC]
        nth_rw 1 [← mul_one δ]
        exact mul_le_mul_of_nonneg_left hC₁ hδ.le
      rw [show f z.val - u z.val = (χ z.val - 1) * u z.val from by dsimp [f]; ring, norm_mul]
      exact (hD.trans_eq (one_mul _)).trans hδ'
  have hGerr : ‖G - g‖ ≤ ε / 2 := by
    apply finiteChamberC0_norm_le_of_pointwise (ε/2) (by positivity)
    intro z
    change ‖symmetricGeneratorExtension η f z.val - g z‖ ≤ ε/2
    by_cases hz : z ∈ K
    · rw [hg, symmetricGeneratorExtension_congr_of_eventuallyEq η hf hu hfS huS (hLoc z hz),
        sub_self, norm_zero]
      positivity
    have ⟨hv0,hg0,hi0⟩ := hKsub (show z ∈ Kᶜ from hz)
    have ⟨hLχ, hDχ⟩ := hbound r hr hr₁ z.val
    have he : symmetricGeneratorExtension η f z.val - g z =
        (χ z.val - 1) * g z + v z * symmetricGeneratorExtension η χ z.val +
          ∑ i, (z.val i * vectorPartial χ i z.val) * (z.val i * vectorPartial u i z.val) := by
      rw [hv,hg, show f = fun x => χ x * u x from rfl,
        symmetricGeneratorExtension_mul η hχ hu hχS huS]
      ring
    rw [he]
    calc
      _ ≤ ‖(χ z.val - 1) * g z‖ + ‖v z * symmetricGeneratorExtension η χ z.val‖ +
          ‖∑ i, (z.val i * vectorPartial χ i z.val) * (z.val i * vectorPartial u i z.val)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 * δ + δ * B + ∑ _ : Fin N, B * δ := by
        apply add_le_add
        · rw [norm_mul,norm_mul]
          exact add_le_add (mul_le_mul (hχbound z) hg0.le (norm_nonneg _) zero_le_one)
            (mul_le_mul hv0.le hLχ (norm_nonneg _) hδ.le)
        · apply (norm_sum_le _ _).trans
          apply sum_le_sum
          intro i _
          rw [norm_mul]
          exact mul_le_mul (hDχ i) (hi0 i).le (norm_nonneg _) hB
      _ = ε/2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hδC]
        dsimp [C]
        ring
  exact ⟨f,hf,hfS,hfK,hVerr.trans_lt (half_lt_self hε),hGerr.trans_lt (half_lt_self hε)⟩



/-- An ambient symmetric C² representative of a finite generator graph
element is approximated by the compactly supported smooth symmetric core.
The weighted coordinate derivatives must vanish at infinity on the closed
chamber. The product and dilation formulas hold across ties. -/
theorem finiteSymmetricCoreTests_orbit_graph_approximation (η : ℝ)
    {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) y, u (y ∘ σ) = u y)
    (v g : C₀(WFin N, ℝ)) (hv : ∀ z, v z = u z.val)
    (hg : ∀ z, g z = symmetricGeneratorExtension η u z.val)
    (hD : ∀ i, Tendsto (fun z : WFin N => z.val i * vectorPartial u i z.val) (cocompact _) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ finiteSymmetricCoreTests N, ∃ b,
      HasGeneratorValue (isFeller_finiteMatrixEigenvalueSemigroup η N).operator a b ∧
        ‖a - v‖ < ε ∧ ‖b - g‖ < ε := by
  obtain ⟨f,hf,hfS,hfK,hV,hG⟩ :=
    exists_orbit_cutoff_C2_approximation η hu huS v g hv hg hD (half_pos hε)
  obtain ⟨F,hF,hFS,hFK,hVF,hGF⟩ :=
    exists_symmetricCore_graph_mollification_C2 η hf hfS hfK (half_pos hε)
  let V := finiteSymmetricTestC0 F hF.continuous hFK
  let G := symmetricGeneratorC0 η F (hF.of_le (by simp)) hFS hFK
  refine ⟨V,⟨F,hF,hFS,hFK,rfl⟩,G,
    finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric η hF hFS hFK, ?_, ?_⟩
  · calc
      ‖V-v‖ ≤ ‖V - finiteSymmetricTestC0 f hf.continuous hfK‖ +
          ‖finiteSymmetricTestC0 f hf.continuous hfK - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε/2 + ε/2 := add_lt_add hVF hV
      _ = ε := by ring
  · calc
      ‖G-g‖ ≤ ‖G - symmetricGeneratorC0 η f hf hfS hfK‖ +
          ‖symmetricGeneratorC0 η f hf hfS hfK - g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε/2 + ε/2 := add_lt_add hGF hG
      _ = ε := by ring

end ISDE.Finite
