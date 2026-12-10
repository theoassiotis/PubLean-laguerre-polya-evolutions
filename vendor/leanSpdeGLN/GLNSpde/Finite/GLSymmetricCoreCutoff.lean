import GLNSpde.Boundary.PositiveGLISDEMarkov
import GLNSpde.Finite.GLSymmetricCoreCutoffAlgebra

/-! The finite GL core test space is the pinned ISDE space of restrictions
of ambient symmetric smooth compactly supported tests, on the same
closed positive chamber. The GL generator is used for the graph norm. -/

noncomputable section
open Filter Function Set Finset MeasureTheory
open scoped ContDiff Topology ZeroAtInfty
open LaguerreGeneral.Internal
open ISDE ISDE.Finite

namespace GLNSpde
open Draft

variable {N n : ℕ}

/-- The GL differential generator of a compactly supported symmetric C²
test as a function in the closed chamber's C₀ space. -/
def glSymmetricGeneratorC0 (θ : ℝ) (f : (Fin N → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f)
    (hfS : ∀ (σ : Equiv.Perm (Fin N)) z, f (z ∘ σ) = f z)
    (hfK : HasCompactSupport f) : C₀(WPlus N, ℝ) :=
  glRestrictionC0 (glSymmetricGenerator θ f) (continuous_glSymmetricGenerator θ f hf)
    (hfK.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_glSymmetricGenerator_subset θ f hf (fun z σ => hfS σ z)))

/-- The actual finite GL Feller generator acts by the extended symmetric
differential expression on compactly supported C² tests. -/
theorem glFiniteISDESemigroup_hasGeneratorValue_symmetric_C2 (θ : ℝ)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfS : ∀ (σ : Equiv.Perm (Fin (n + 1))) z, f (z ∘ σ) = f z)
    (hfK : HasCompactSupport f) :
    HasGeneratorValue (glFiniteISDESemigroup_isFeller θ n).operator
      (finiteSymmetricTestC0 f hf.continuous hfK) (glSymmetricGeneratorC0 θ f hf hfS hfK) := by
  let q : C₀(WPlus (n + 1), ℝ) := finiteSymmetricTestC0 f hf.continuous hfK
  obtain ⟨F, G, hF, hG, hlim⟩ :=
    closedGLTransitionAction_symm_generator θ f hf hfK (fun z σ => hfS σ z)
  have hq : q = glRestrictionC0 f hf.continuous hfK := by
    ext z
    rfl
  have hOper (t : Draft.Time) : (glFiniteISDESemigroup_isFeller θ n).operator t q = F t := by
    ext z
    rw [IsFeller.operator_apply, hF t z, ← hq]
    change (∫ y, q.toBCF y ∂closedGLTransitionKernel θ t z) = _
    exact closedGLTransitionKernel_integral θ t q.toBCF z
  have hVal : G = glSymmetricGeneratorC0 θ f hf hfS hfK := by
    ext z
    exact hG z
  change Tendsto (fun t : Draft.Time =>
    (t : ℝ)⁻¹ • ((glFiniteISDESemigroup_isFeller θ n).operator t q - q))
    (𝓝[>] 0) (𝓝 (glSymmetricGeneratorC0 θ f hf hfS hfK))
  simp_rw [hOper]
  rwa [hq, ← hVal]

/-- The smooth symmetric test space lies in the actual GL generator domain. -/
theorem glFiniteSymmetricCoreTests_le_generatorDomain (θ : ℝ) (n : ℕ) :
    finiteSymmetricCoreTests (n + 1) ≤ generatorDomain (glFiniteISDESemigroup_isFeller θ n).operator := by
  rintro _ ⟨f, hf, hfS, hfK, rfl⟩
  exact mem_generatorDomain_iff.mpr ⟨_,
    glFiniteISDESemigroup_hasGeneratorValue_symmetric_C2 θ (hf.of_le (by simp)) hfS hfK⟩

/-- The actual finite GL generator maps the exact symmetric test space
into itself, including its values on repeated and zero coordinates. -/
theorem glFiniteSymmetricCoreTests_generator_invariant (θ : ℝ)
    {v g : C₀(WPlus (n + 1), ℝ)} (hv : v ∈ finiteSymmetricCoreTests (n + 1))
    (hg : HasGeneratorValue (glFiniteISDESemigroup_isFeller θ n).operator v g) :
    g ∈ finiteSymmetricCoreTests (n + 1) := by
  obtain ⟨f, hf, hfS, hfK, rfl⟩ := hv
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
  have heq := hg.unique (glFiniteISDESemigroup_hasGeneratorValue_symmetric_C2 θ hf₂ hfS hfK)
  refine ⟨glSymmetricGenerator θ f, contDiff_glSymmetricGenerator θ f hf, ?_, ?_, ?_⟩
  · exact glSymmetricGenerator_comp_perm θ hf₂ hfS
  · exact hfK.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_glSymmetricGenerator_subset θ f hf₂ (fun z σ => hfS σ z))
  · rw [heq]
    ext z
    rfl

private theorem glCoreCutoff_exists_C2_approximation (θ : ℝ)
    {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin N)) z, u (z ∘ σ) = u z)
    (v g : C₀(WPlus N, ℝ)) (hv : ∀ z, v z = u z.val)
    (hg : ∀ z, g z = glSymmetricGenerator θ u z.val)
    (hD : ∀ i, Tendsto (fun z : WPlus N => z.val i * vectorPartial u i z.val)
      (cocompact _) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : (Fin N → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
        (hfS : ∀ (σ : Equiv.Perm (Fin N)) z, f (z ∘ σ) = f z) (hfK : HasCompactSupport f),
      ‖glRestrictionC0 f hf.continuous hfK - v‖ < ε ∧
        ‖glSymmetricGeneratorC0 θ f hf hfS hfK - g‖ < ε := by
  obtain ⟨B, hB, hbound⟩ := exists_glSymmetricCore_radialCutoff_uniform_bounds θ N
  let C := 1 + B + (N : ℝ) * B
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hB]
  let δ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδC : δ * C = ε / 2 := by dsimp [δ]; field_simp
  have hδ' : δ ≤ ε / 2 := by rw [← hδC]; exact le_mul_of_one_le_right hδ.le hC₁
  have hsmall {F : WPlus N → ℝ} (hF : Tendsto F (cocompact _) (𝓝 0)) :
      ∀ᶠ x in cocompact (WPlus N), ‖F x‖ < δ := by
    simpa only [Metric.mem_ball, dist_zero_right] using hF.eventually (Metric.ball_mem_nhds 0 hδ)
  have hT : ∀ᶠ z in cocompact (WPlus N), ‖v z‖ < δ ∧ ‖g z‖ < δ ∧
      ∀ i, ‖z.val i * vectorPartial u i z.val‖ < δ :=
    (hsmall (zero_at_infty v)).and ((hsmall (zero_at_infty g)).and (eventually_all.mpr fun i => hsmall (hD i)))
  obtain ⟨K, hK, hKsub⟩ := mem_cocompact.mp hT
  obtain ⟨r, hr, hInner⟩ := exists_glSymmetricCore_radialCutoff_eq_one_on_compact
    (hK.image continuous_subtype_val)
  let χ : (Fin N → ℝ) → ℝ := orbitRadialCutoff r
  have hχ : ContDiff ℝ 2 χ := (contDiff_orbitRadialCutoff r).of_le (by simp)
  have hχS (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ) : χ (z ∘ σ) = χ z :=
    orbitRadialCutoff_symmetric r σ z
  have hχK : HasCompactSupport χ := hasCompactSupport_orbitRadialCutoff hr.ne'
  let f (z : Fin N → ℝ) := χ z * u z
  have hf : ContDiff ℝ 2 f := hχ.mul hu
  have hfS (σ : Equiv.Perm (Fin N)) (z : Fin N → ℝ) : f (z ∘ σ) = f z := by
    change χ (z ∘ σ) * u (z ∘ σ) = χ z * u z
    rw [hχS, huS]
  have hfK : HasCompactSupport f := hχK.mul_right
  let V := glRestrictionC0 f hf.continuous hfK
  let G := glSymmetricGeneratorC0 θ f hf hfS hfK
  have hLoc (z : WPlus N) (hz : z ∈ K) : f =ᶠ[𝓝 z.val] u := by
    have hNear : χ =ᶠ[𝓝 z.val] (fun _ => 1) :=
      hInner z.val (mem_image_of_mem _ hz)
    filter_upwards [hNear] with y hy
    simp [f, hy]
  have hχbound (z : WPlus N) : ‖χ z.val - 1‖ ≤ 1 := by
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
      rw [show f z.val - u z.val = (χ z.val - 1) * u z.val from by dsimp [f]; ring, norm_mul]
      exact ((mul_le_mul (hχbound z) hv0 (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)).trans hδ'
  have hGerr : ‖G - g‖ ≤ ε / 2 := by
    apply finiteChamberC0_norm_le_of_pointwise (ε/2) (by positivity)
    intro z
    change ‖glSymmetricGenerator θ f z.val - g z‖ ≤ ε/2
    by_cases hz : z ∈ K
    · rw [hg, glSymmetricGenerator_congr_of_eventuallyEq θ hf hu hfS huS (hLoc z hz),
        sub_self, norm_zero]
      positivity
    have ⟨hv0, hg0, hi0⟩ := hKsub (show z ∈ Kᶜ from hz)
    have ⟨hLχ, hDχ⟩ := hbound r hr.ne' z.val
    have he : glSymmetricGenerator θ f z.val - g z =
        (χ z.val - 1) * g z + v z * glSymmetricGenerator θ χ z.val +
          ∑ i, (z.val i * vectorPartial χ i z.val) * (z.val i * vectorPartial u i z.val) := by
      rw [hv, hg, show f = fun x => χ x * u x from rfl,
        glSymmetricGenerator_mul θ hχ hu hχS huS]
      ring
    rw [he]
    calc
      _ ≤ ‖(χ z.val - 1) * g z‖ + ‖v z * glSymmetricGenerator θ χ z.val‖ +
          ‖∑ i, (z.val i * vectorPartial χ i z.val) * (z.val i * vectorPartial u i z.val)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 * δ + δ * B + ∑ _ : Fin N, B * δ := by
        apply add_le_add
        · rw [norm_mul, norm_mul]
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
  exact ⟨f, hf, hfS, hfK, hVerr.trans_lt (half_lt_self hε), hGerr.trans_lt (half_lt_self hε)⟩

/-- A symmetric C² ambient orbit with decaying weighted derivatives can
be approximated in the actual finite GL generator graph by exact core tests. -/
theorem glFiniteSymmetricCoreTests_orbit_graph_approximation (θ : ℝ)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (huS : ∀ (σ : Equiv.Perm (Fin (n + 1))) z, u (z ∘ σ) = u z)
    (v g : C₀(WPlus (n + 1), ℝ)) (hv : ∀ z, v z = u z.val)
    (hg : ∀ z, g z = glSymmetricGenerator θ u z.val)
    (hD : ∀ i, Tendsto (fun z : WPlus (n + 1) => z.val i * vectorPartial u i z.val)
      (cocompact _) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : C₀(WPlus (n + 1), ℝ), a ∈ finiteSymmetricCoreTests (n + 1) ∧ ∃ b,
      HasGeneratorValue (glFiniteISDESemigroup_isFeller θ n).operator a b ∧
        ‖a - v‖ < ε ∧ ‖b - g‖ < ε := by
  obtain ⟨f, hf, hfS, hfK, hV, hG⟩ :=
    glCoreCutoff_exists_C2_approximation θ hu huS v g hv hg hD (half_pos hε)
  have hloc {q : ℕ → (Fin (n + 1) → ℝ) → ℝ} {a : (Fin (n+1) → ℝ) → ℝ}
      (h : TendstoUniformly q a atTop) :
      ∀ᶠ m in atTop, ∀ z, ‖q m z - a z‖ ≤ ε/2 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp h (ε/2) (half_pos hε)] with m hm z
    exact (by simpa only [dist_eq_norm, norm_sub_rev] using (hm z).le)
  obtain ⟨m, hmV, hmG⟩ :=
    ((hloc (tendstoUniformly_rowMollify f hf.continuous hfK)).and
      (hloc (tendstoUniformly_glSymmetricGenerator_rowMollify θ hf hfS hfK))).exists
  let F := rowMollify m f
  have hF : ContDiff ℝ ∞ F := contDiff_rowMollify m hf.continuous
  have hF₂ : ContDiff ℝ 2 F := hF.of_le (by simp)
  have hFS := rowMollify_perm m hf.continuous hfS
  have hFK := hasCompactSupport_rowMollify m hfK
  let V : C₀(WPlus (n + 1), ℝ) := finiteSymmetricTestC0 F hF.continuous hFK
  let V₀ := glRestrictionC0 f hf.continuous hfK
  let G := glSymmetricGeneratorC0 θ F hF₂ hFS hFK
  refine ⟨V, ⟨F, hF, hFS, hFK, rfl⟩, G,
    glFiniteISDESemigroup_hasGeneratorValue_symmetric_C2 θ hF₂ hFS hFK, ?_, ?_⟩
  · have hV' : ‖V - V₀‖ ≤ ε/2 :=
      finiteChamberC0_norm_le_of_pointwise (ε/2) (half_pos hε).le (fun z => hmV z.val)
    calc
      ‖V-v‖ ≤ ‖V - V₀‖ + ‖V₀ - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε/2 + ε/2 := add_lt_add_of_le_of_lt hV' hV
      _ = ε := by ring
  · have hG' : ‖G - glSymmetricGeneratorC0 θ f hf hfS hfK‖ ≤ ε/2 :=
      finiteChamberC0_norm_le_of_pointwise (ε/2) (half_pos hε).le (fun z => hmG z.val)
    calc
      ‖G-g‖ ≤ ‖G - glSymmetricGeneratorC0 θ f hf hfS hfK‖ +
          ‖glSymmetricGeneratorC0 θ f hf hfS hfK - g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε/2 + ε/2 := add_lt_add_of_le_of_lt hG' hG
      _ = ε := by ring

end GLNSpde
